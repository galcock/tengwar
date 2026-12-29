//! Everything that touches the outside world goes through here, so a run can be
//! capped, permissioned, and replayed exactly.
use std::cell::RefCell;
use std::io::{Read, Write};

#[derive(Clone, Debug)]
enum J {
    S(Result<String, String>),
    F(f64),
}

#[derive(Default)]
pub struct Host {
    pub out: Vec<u8>,
    /// Bytes already written to the real stdout.
    pub flushed: usize,
    /// Bytes to drop because an earlier attempt already wrote them.
    skip: usize,
    /// Keep output in memory instead of writing it.
    pub capture: bool,
    stdin: String,
    stdin_eof: bool,
    pos: usize,
    journal: Vec<J>,
    jpos: usize,
    pub allow_read: bool,
    pub allow_write: bool,
    pub allow_env: bool,
    pub argv: Vec<String>,
    pub out_limit: usize,
    writes: usize,
}

thread_local! { static H: RefCell<Host> = RefCell::new(Host { out_limit: usize::MAX, ..Default::default() }); }

pub fn with<T>(f: impl FnOnce(&mut Host) -> T) -> T {
    H.with(|h| f(&mut h.borrow_mut()))
}

impl Host {
    pub fn set_stdin(&mut self, s: String) {
        self.stdin = s;
        self.stdin_eof = true;
        self.pos = 0;
    }
    /// Forget all state from a previous program.
    pub fn reset(&mut self) {
        self.out.clear();
        self.flushed = 0;
        self.skip = 0;
        self.pos = 0;
        self.journal.clear();
        self.jpos = 0;
        self.writes = 0;
    }
    /// Start the program over: same inputs, and output already shown is not shown twice.
    pub fn rewind(&mut self) {
        self.out.clear();
        self.skip = self.flushed;
        self.pos = 0;
        self.jpos = 0;
        self.writes = 0;
    }
    pub fn print(&mut self, s: &str) -> bool {
        let mut b = s.as_bytes();
        if self.skip > 0 {
            let k = self.skip.min(b.len());
            self.skip -= k;
            b = &b[k..];
        }
        self.out.extend_from_slice(b);
        if self.out.len() + self.flushed > self.out_limit {
            return false;
        }
        if !self.capture && self.out.len() > 1 << 16 {
            self.flush();
        }
        true
    }
    pub fn flush(&mut self) {
        if self.capture {
            return;
        }
        let mut o = std::io::stdout().lock();
        let _ = o.write_all(&self.out);
        let _ = o.flush();
        self.flushed += self.out.len();
        self.out.clear();
    }
    pub fn take(&mut self) -> String {
        String::from_utf8_lossy(&std::mem::take(&mut self.out)).into_owned()
    }
    /// One line including its newline; empty at end of input.
    pub fn read_line(&mut self) -> String {
        self.flush();
        if !self.stdin[self.pos..].contains('\n') && !self.stdin_eof {
            let mut l = String::new();
            if std::io::stdin().read_line(&mut l).unwrap_or(0) == 0 {
                self.stdin_eof = true;
            }
            self.stdin.push_str(&l);
        }
        let r = &self.stdin[self.pos..];
        let n = r.find('\n').map_or(r.len(), |i| i + 1);
        let l = r[..n].to_string();
        self.pos += n;
        l
    }
    pub fn read_all(&mut self) -> String {
        if !self.stdin_eof {
            let mut b = vec![];
            let _ = std::io::stdin().read_to_end(&mut b);
            self.stdin.push_str(&String::from_utf8_lossy(&b));
            self.stdin_eof = true;
        }
        let r = self.stdin[self.pos..].to_string();
        self.pos = self.stdin.len();
        r
    }
    fn log(&mut self, f: impl FnOnce() -> J) -> J {
        if self.jpos < self.journal.len() {
            self.jpos += 1;
            return self.journal[self.jpos - 1].clone();
        }
        let v = f();
        self.journal.push(v.clone());
        self.jpos += 1;
        v
    }
    fn logs(&mut self, f: impl FnOnce() -> Result<String, String>) -> Result<String, String> {
        match self.log(|| J::S(f())) {
            J::S(s) => s,
            _ => Err("OSError:replay mismatch".into()),
        }
    }
    /// Errors come back as `ExceptionName:message`.
    pub fn read_file(&mut self, p: &str) -> Result<String, String> {
        if !self.allow_read {
            return Err(format!("PermissionError:reading '{p}' is blocked; run with --allow read"));
        }
        self.logs(|| std::fs::read_to_string(p).map_err(|e| os_err(&e, p)))
    }
    pub fn write_file(&mut self, p: &str, s: &str, append: bool) -> Result<(), String> {
        if !self.allow_write {
            return Err(format!("PermissionError:writing '{p}' is blocked; run with --allow write"));
        }
        self.logs(|| {
            let r = if append {
                std::fs::OpenOptions::new().append(true).create(true).open(p).and_then(|mut f| f.write_all(s.as_bytes()))
            } else {
                std::fs::write(p, s)
            };
            r.map(|_| String::new()).map_err(|e| os_err(&e, p))
        })
        .map(|_| ())
    }
    pub fn exists(&mut self, p: &str) -> Result<bool, String> {
        if !self.allow_read {
            return Err(format!("PermissionError:checking '{p}' is blocked; run with --allow read"));
        }
        self.logs(|| Ok(if std::path::Path::new(p).exists() { "1" } else { "" }.into())).map(|s| !s.is_empty())
    }
    pub fn env(&mut self, k: &str) -> Result<Option<String>, String> {
        if !self.allow_env {
            return Err("PermissionError:environment variables are blocked; run with --allow env".into());
        }
        let r = self.logs(|| std::env::var(k).map_err(|_| "unset".to_string()));
        Ok(r.ok())
    }
    pub fn now(&mut self, wall: bool) -> f64 {
        match self.log(|| J::F(clock(wall))) {
            J::F(f) => f,
            _ => 0.0,
        }
    }
}
fn os_err(e: &std::io::Error, p: &str) -> String {
    use std::io::ErrorKind::*;
    match e.kind() {
        NotFound => format!("FileNotFoundError:[Errno 2] No such file or directory: '{p}'"),
        PermissionDenied => format!("PermissionError:[Errno 13] Permission denied: '{p}'"),
        _ => format!("OSError:{e}: '{p}'"),
    }
}
#[cfg(not(target_arch = "wasm32"))]
pub fn clock(wall: bool) -> f64 {
    if wall {
        std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map_or(0.0, |d| d.as_secs_f64())
    } else {
        thread_local! { static T0: std::time::Instant = std::time::Instant::now(); }
        T0.with(|t| t.elapsed().as_secs_f64())
    }
}
#[cfg(target_arch = "wasm32")]
pub fn clock(_wall: bool) -> f64 {
    0.0
}
