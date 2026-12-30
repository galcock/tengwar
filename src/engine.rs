//! Runs a program: machine code when possible, the reference engine otherwise.
use crate::ast::{Diag, Sev};
use crate::interp::{Interp, Stop};
use crate::{classes, host, mem, resolve};
use std::rc::Rc;
use std::sync::atomic::Ordering::Relaxed;

pub const GIB: usize = 1 << 30;

#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Pick {
    Auto,
    Native,
    Interp,
}
#[derive(Clone)]
pub struct Opts {
    /// `None` reads the real standard input.
    pub stdin: Option<String>,
    pub argv: Vec<String>,
    pub read: bool,
    pub write: bool,
    pub env: bool,
    /// Seconds.
    pub timeout: Option<f64>,
    /// Bytes.
    pub memory: usize,
    pub steps: u64,
    /// Bytes of output.
    pub output: usize,
    pub capture: bool,
    pub engine: Pick,
}
impl Default for Opts {
    fn default() -> Opts {
        Opts {
            stdin: None,
            argv: vec!["main.tw".into()],
            read: false,
            write: false,
            env: false,
            timeout: None,
            memory: if cfg!(target_arch = "wasm32") { GIB } else { GIB.saturating_mul(4) },
            steps: u64::MAX,
            output: usize::MAX,
            capture: false,
            engine: Pick::Auto,
        }
    }
}
pub struct At {
    pub func: String,
    pub span: crate::ast::Span,
    pub locals: Vec<(String, String)>,
}
pub struct Fail {
    pub name: String,
    pub msg: String,
    /// Innermost call first.
    pub trace: Vec<At>,
    pub note: Option<&'static str>,
    /// Both sides of a failed `assert a == b`.
    pub sides: Option<(String, String)>,
}
#[derive(Default)]
pub struct Ran {
    pub exit: i32,
    /// Problems that kept the program from starting.
    pub diags: Vec<Diag>,
    pub fail: Option<Fail>,
    pub out: String,
    pub native: bool,
    /// Why it was not compiled: position and reason.
    pub slow: Option<(crate::ast::Span, String)>,
    pub ms: f64,
    pub log: Vec<String>,
}

pub fn setup(o: &Opts) {
    host::with(|h| {
        h.reset();
        h.argv = o.argv.clone();
        h.allow_read = o.read;
        h.allow_write = o.write;
        h.allow_env = o.env;
        h.capture = o.capture;
        h.out_limit = o.output;
        if let Some(s) = &o.stdin {
            h.set_stdin(s.clone());
        }
    });
}

/// Stops the program when its time is up, unless dropped first.
#[cfg(not(target_arch = "wasm32"))]
pub struct Timer(#[allow(dead_code)] std::sync::mpsc::Sender<()>);
#[cfg(not(target_arch = "wasm32"))]
impl Timer {
    pub fn new(secs: f64) -> Timer {
        let (s, r) = std::sync::mpsc::channel::<()>();
        std::thread::spawn(move || {
            use std::sync::mpsc::RecvTimeoutError::Timeout;
            let d = std::time::Duration::from_secs_f64(secs.clamp(0.001, 1e6));
            if let Err(Timeout) = r.recv_timeout(d) {
                mem::STOP.store(mem::TIME, Relaxed);
                // A single slow operation does not look at the flag.
                if let Err(Timeout) = r.recv_timeout(std::time::Duration::from_secs(2)) {
                    mem::last_words(mem::TIME);
                }
            }
        });
        Timer(s)
    }
}
#[cfg(target_arch = "wasm32")]
pub struct Timer;
#[cfg(target_arch = "wasm32")]
impl Timer {
    pub fn new(secs: f64) -> Timer {
        crate::wasm::deadline(secs);
        Timer
    }
}
#[cfg(target_arch = "wasm32")]
impl Drop for Timer {
    fn drop(&mut self) {
        crate::wasm::no_deadline()
    }
}

fn fail(name: &str, msg: String) -> Option<Fail> {
    Some(Fail { name: name.into(), msg, trace: vec![], note: None, sides: None })
}
fn stopped(o: &Opts) -> Option<Fail> {
    match mem::STOP.load(Relaxed) {
        mem::MEMORY => fail("MemoryError", format!("the program used more than {} MB", o.memory >> 20)),
        mem::TIME => fail("Timeout", format!("the program was still running after {} s", crate::json::float(o.timeout.unwrap_or(0.0)).trim_end_matches(".0"))),
        _ => fail("Timeout", format!("the program was still running after {} steps", o.steps)),
    }
}

pub fn run(src: &str, o: &Opts) -> Ran {
    let t0 = host::clock(false);
    let mut r = Ran::default();
    let (m, mut d) = resolve::build(src);
    let cs = classes::Classes::build(&m, &mut d);
    if d.iter().any(|d| d.sev == Sev::Error) {
        d.retain(|d| d.sev == Sev::Error);
        r.diags = d;
        r.exit = 2;
        return r;
    }
    let (m, cs) = (Rc::new(m), Rc::new(cs));
    setup(o);
    mem::STOP.store(0, Relaxed);
    let _timer = o.timeout.map(Timer::new);
    #[cfg(native)]
    if o.engine != Pick::Interp && native(o, &m, &cs, &mut r, t0) {
        r.ms = (host::clock(false) - t0) * 1e3;
        return r;
    }
    let mut i = Interp::new(m, cs);
    i.max_steps = o.steps;
    finish(&mut i, o, &mut r);
    r.ms = (host::clock(false) - t0) * 1e3;
    r
}

fn finish(i: &mut Interp, o: &Opts, r: &mut Ran) {
    let e = i.run_main();
    r.exit = 1;
    match e {
        Ok(()) => r.exit = 0,
        Err(Stop::Halt) => match crate::interp::halted() {
            Some(c) => r.exit = c,
            None => r.fail = stopped(o),
        },
        Err(Stop::Exc(e)) => {
            i.max_steps = u64::MAX;
            let (name, msg) = i.exc_text(&e.obj);
            let trace = e.trace.iter().map(|t| At {
                func: t.func.to_string(),
                span: t.span,
                locals: t.locals.iter().map(|(a, b)| (a.to_string(), b.clone())).collect(),
            });
            r.fail = Some(Fail { name, msg, trace: trace.collect(), note: None, sides: e.sides });
        }
    }
    host::with(|h| {
        h.flush();
        r.out += &h.take();
    });
}

/// True when the program is finished.
#[cfg(native)]
fn native(o: &Opts, m: &Rc<crate::ast::Module>, cs: &Rc<classes::Classes>, r: &mut Ran, t0: f64) -> bool {
    use crate::{check, gc, jit, rt};
    let c = check::check(m, cs);
    let t1 = host::clock(false);
    let Some(mut p) = c.prog else {
        r.slow = c.slow;
        return o.engine == Pick::Native && {
            r.exit = 98;
            true
        };
    };
    let _code = jit::compile(&mut p, o.memory, o.timeout.is_some());
    let t2 = host::clock(false);
    let end = jit::run();
    let t3 = host::clock(false);
    r.log.push(format!(
        "check {:.2} ms, compile {:.2} ms, run {:.2} ms, {} collections, {end:?}",
        (t1 - t0) * 1e3,
        (t2 - t1) * 1e3,
        (t3 - t2) * 1e3,
        gc::cx().collections
    ));
    r.native = true;
    let done = |r: &mut Ran| {
        host::with(|h| {
            h.flush();
            r.out = h.take();
        });
        true
    };
    r.exit = 1;
    match end {
        jit::Outcome::Done => r.exit = 0,
        jit::Outcome::Exit(c) => r.exit = c,
        jit::Outcome::OutOfMemory => {
            mem::STOP.store(mem::MEMORY, Relaxed);
            r.fail = stopped(o);
        }
        jit::Outcome::Halted => r.fail = stopped(o),
        jit::Outcome::Again => {
            if let Some(l) = unsafe { rt::WHY } {
                r.log.push(format!("gave up at {}:{}", l.file(), l.line()));
            }
            if o.engine == Pick::Native {
                r.exit = 99;
                return true;
            }
            r.native = false;
            #[allow(static_mut_refs)]
            let Some((name, msg)) = (unsafe { rt::RAISED.take() }) else {
                host::with(|h| h.rewind());
                return false;
            };
            // The program failed. Run it again in the reference engine to see where and with what
            // values, but do not make anyone wait long for that.
            let (keep, flushed) = host::with(|h| {
                let k = (h.out.clone(), h.flushed);
                h.rewind();
                h.capture = true;
                k
            });
            let mut i = Interp::new(m.clone(), cs.clone());
            let mut x = Ran::default();
            let timer = Timer::new((2.0 * (t3 - t2)).clamp(2.0, 5.0));
            finish(&mut i, o, &mut x);
            drop(timer);
            let cut = mem::STOP.load(Relaxed) != 0;
            host::with(|h| {
                h.capture = o.capture;
                if cut {
                    h.restore(keep, flushed);
                } else {
                    h.restore(std::mem::take(&mut x.out).into_bytes(), flushed);
                }
            });
            if cut {
                let note = Some("the program ran too long to replay for the line and values; try a smaller input");
                r.fail = Some(Fail { name, msg, trace: vec![], note, sides: None });
                r.log.push("the rerun for details took too long".into());
            } else {
                r.fail = x.fail;
                r.exit = x.exit;
            }
        }
    }
    done(r)
}
