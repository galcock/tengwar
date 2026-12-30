//! The `tengwar` command.
use crate::ast::Sev;
use crate::engine::{self, Opts, Pick};
use crate::report::{trim, Src};
use crate::{api, host, mem};

const HELP: &str = "\
Tengwar: the programming language for AI. Python syntax, checked before it runs, compiled to machine code.

  tengwar run FILE [ARGS]     run a program (`-` reads it from standard input, `-c CODE` takes it as text)
  tengwar check FILE          find type errors, run its examples and tests, try random inputs
  tengwar fix FILE            repair mistakes that have one obvious repair
  tengwar learn               the whole language on one page, for a model's prompt
  tengwar mcp                 serve run, check and fix to AI tools over MCP

  --allow read,write,env      let the program use files or environment variables (blocked otherwise)
  --timeout SECONDS           stop the program after this long
  --memory MB                 stop the program above this much memory (4096)
  --json                      print the result as JSON
";

struct Args {
    cmd: String,
    file: Option<String>,
    code: Option<String>,
    rest: Vec<String>,
    json: bool,
    verbose: bool,
    dry: bool,
    o: Opts,
}
fn args(a: Vec<String>) -> Result<Args, String> {
    let mut r = Args { cmd: String::new(), file: None, code: None, rest: vec![], json: false, verbose: false, dry: false, o: Opts::default() };
    let mut it = a.into_iter();
    while let Some(x) = it.next() {
        let (k, mut v) = match x.split_once('=') {
            Some((k, v)) if k.starts_with("--") => (k.to_string(), Some(v.to_string())),
            _ => (x.clone(), None),
        };
        let mut val = || v.take().or_else(|| it.next()).ok_or(format!("{k} needs a value"));
        let num = |s: String| s.parse::<f64>().ok().filter(|f| *f > 0.0).ok_or(format!("{s} is not a number above zero"));
        match &*k {
            "-h" | "--help" => r.cmd = "help".into(),
            "-V" | "--version" => r.cmd = "version".into(),
            "--json" => r.json = true,
            "--verbose" => r.verbose = true,
            "--dry-run" | "--diff" => r.dry = true,
            "--timeout" => r.o.timeout = Some(num(val()?)?),
            "--steps" => r.o.steps = num(val()?)? as u64,
            "--memory" => r.o.memory = (num(val()?)? * 1048576.0) as usize,
            "--allow" => {
                for p in val()?.split(',') {
                    match p {
                        "read" => r.o.read = true,
                        "write" => r.o.write = true,
                        "env" => r.o.env = true,
                        "all" => (r.o.read, r.o.write, r.o.env) = (true, true, true),
                        p => return Err(format!("unknown permission `{p}`; there are read, write, env and all")),
                    }
                }
            }
            "--engine" => {
                r.o.engine = match &*val()? {
                    "native" => Pick::Native,
                    "interp" => Pick::Interp,
                    _ => Pick::Auto,
                }
            }
            "-c" => {
                r.code = Some(val()?);
                if r.cmd.is_empty() {
                    r.cmd = "run".into();
                }
            }
            // Everything after this belongs to the program.
            "--" => r.rest.extend(it.by_ref()),
            x if x.starts_with("--") && (r.cmd != "run" || r.file.is_none() && r.code.is_none()) => return Err(format!("unknown option `{x}`")),
            _ if r.cmd.is_empty() && matches!(&*x, "run" | "check" | "test" | "fix" | "learn" | "mcp" | "help" | "version" | "worker") => r.cmd = x,
            _ if r.file.is_none() && r.code.is_none() => {
                if r.cmd.is_empty() {
                    if !x.contains('.') && x != "-" && !std::path::Path::new(&x).exists() {
                        return Err(format!("unknown command `{x}`"));
                    }
                    r.cmd = "run".into();
                }
                r.file = Some(x);
            }
            _ => r.rest.push(x),
        }
    }
    Ok(r)
}

/// Write a message and leave at once, without asking for memory.
fn last(out: bool, m: &[u8]) -> ! {
    #[cfg(unix)]
    unsafe {
        libc::write(if out { 1 } else { 2 }, m.as_ptr() as _, m.len());
        libc::_exit(1)
    }
    #[cfg(not(unix))]
    {
        use std::io::Write;
        let _ = if out { std::io::stdout().write_all(m) } else { std::io::stderr().write_all(m) };
        std::process::exit(1)
    }
}
/// The end of the line when time or memory ran out inside one operation.
fn plain(why: u8) -> ! {
    let m: &[u8] = if why == mem::TIME { b"Timeout: the program was still running\n" } else { b"MemoryError: the program used too much memory\n" };
    last(false, m)
}
pub fn last_json(why: u8) -> ! {
    let m: &[u8] = if why == mem::TIME {
        b"{\"ok\":false,\"exit_code\":1,\"stdout\":\"\",\"error\":{\"type\":\"Timeout\",\"message\":\"the program was still running\"}}\n"
    } else {
        b"{\"ok\":false,\"exit_code\":1,\"stdout\":\"\",\"error\":{\"type\":\"MemoryError\",\"message\":\"the program used too much memory\"}}\n"
    };
    last(true, m)
}

pub fn main(a: Vec<String>) -> i32 {
    let mut a = match args(a) {
        Ok(a) => a,
        Err(e) => {
            eprintln!("tengwar: {e}\nRun `tengwar help` for the commands.");
            return 2;
        }
    };
    match &*a.cmd {
        "" | "help" => {
            print!("{HELP}");
            return 0;
        }
        "learn" => {
            print!("{}", api::CARD);
            return 0;
        }
        "mcp" => return crate::mcp::serve(),
        "worker" => {
            mem::limit(engine::GIB, Some(last_json));
            let q = std::io::read_to_string(std::io::stdin()).unwrap_or_default();
            println!("{}", api::handle(&q));
            return 0;
        }
        "version" => {
            println!("tengwar {}", env!("CARGO_PKG_VERSION"));
            return 0;
        }
        _ => {}
    }
    let name = a.file.clone().unwrap_or("-".into());
    let src = match (&a.code, &*name) {
        (Some(c), _) => c.clone(),
        (None, "-") if a.file.is_some() => {
            let s = std::io::read_to_string(std::io::stdin()).unwrap_or_default();
            a.o.stdin = Some(String::new());
            s
        }
        (None, "-") => {
            eprintln!("tengwar: which file? For example: tengwar {} main.tw", a.cmd);
            return 2;
        }
        (None, f) => match std::fs::read(f) {
            Ok(b) => String::from_utf8_lossy(&b).into_owned(),
            Err(e) => {
                eprintln!("tengwar: cannot read {f}: {e}");
                return 2;
            }
        },
    };
    let s = Src { text: &src, name: if a.code.is_some() { "code" } else { &name } };
    match &*a.cmd {
        "run" => run(&s, &mut a),
        "check" | "test" => check(&s, &a),
        "fix" => fix(&s, &a),
        _ => 2,
    }
}

fn run(s: &Src, a: &mut Args) -> i32 {
    a.o.argv = std::iter::once(s.name.to_string()).chain(a.rest.drain(..)).collect();
    a.o.capture = a.json;
    mem::limit(a.o.memory, Some(if a.json { last_json } else { plain }));
    let r = engine::run(s.text, &a.o);
    if a.json {
        println!("{}", s.ran_js(&r));
        return r.exit;
    }
    host::with(|h| h.flush());
    let (v, more) = trim(&r.diags, 10);
    v.iter().for_each(|d| eprint!("{}", s.diag(d)));
    if more > 0 {
        eprintln!("and {more} more");
    }
    if r.diags.iter().any(|d| d.sev == Sev::Error && !d.fix.is_empty()) {
        eprintln!("`tengwar fix {}` applies the fixes shown.", s.name);
    }
    if let Some(f) = &r.fail {
        eprint!("{}", s.fail(f));
    }
    if a.verbose {
        r.log.iter().for_each(|l| eprintln!("[{l}]"));
        if let Some((sp, w)) = &r.slow {
            eprintln!("[line {}: not compiled, because {w}]", crate::ast::line_col(s.text, sp.s).0);
        }
    }
    r.exit
}

fn problems(s: &Src, d: &[crate::ast::Diag]) {
    let (v, more) = trim(d, 10);
    v.iter().for_each(|d| print!("{}", s.diag(d)));
    if more > 0 {
        println!("and {more} more");
    }
}
fn check(s: &Src, a: &Args) -> i32 {
    mem::limit(a.o.memory, Some(if a.json { last_json } else { plain }));
    let c = api::check(s.text, true, a.o.timeout.unwrap_or(20.0));
    if a.json {
        println!("{}", api::check_js(s, &c));
        return !c.ok() as i32;
    }
    problems(s, &c.diags);
    let n = |sev: Sev| c.diags.iter().filter(|d| d.sev == sev).count();
    let count = |n: usize, w: &str| format!("{n} {w}{}", if n == 1 { "" } else { "s" });
    let mut o = match (n(Sev::Error), n(Sev::Warning)) {
        (0, 0) => "ok".to_string(),
        (0, w) => format!("ok, with {}", count(w, "warning")),
        (e, 0) => count(e, "error"),
        (e, w) => format!("{}, {}", count(e, "error"), count(w, "warning")),
    };
    if let Some(p) = &c.proof {
        o += &format!("; {}", api::covered(p));
        p.skipped.iter().for_each(|s| println!("not tested: {s}"));
    }
    if a.verbose {
        for (_, sig, e) in &c.functions {
            let w = crate::effects::words(*e);
            println!("  {sig}{}", if w.is_empty() { String::new() } else { format!("   # {}", w.join(", ")) });
        }
        if let Some((sp, w)) = &c.slow {
            println!("line {}: not compiled, because {w}", crate::ast::line_col(s.text, sp.s).0);
        }
    }
    let need = crate::effects::allow(c.effects);
    if !need.is_empty() {
        println!("to run it: tengwar run {} --allow {}", s.name, need.join(","));
    }
    if n(Sev::Error) > 0 && c.diags.iter().any(|d| d.sev == Sev::Error && !d.fix.is_empty()) {
        println!("`tengwar fix {}` applies the fixes shown.", s.name);
    }
    println!("{o} ({:.0} ms)", c.ms.max(1.0));
    !c.ok() as i32
}
fn fix(s: &Src, a: &Args) -> i32 {
    let f = api::fix(s.text);
    let stdin = a.code.is_some() || s.name == "-";
    if !a.dry && !stdin && f.text != s.text {
        if let Err(e) = std::fs::write(s.name, &f.text) {
            eprintln!("tengwar: cannot write {}: {e}", s.name);
            return 2;
        }
    }
    if stdin {
        print!("{}", f.text);
        return !f.left.is_empty() as i32;
    }
    for (l, m, d) in &f.done {
        println!("{}:{l}: {m}: {d}", s.name);
    }
    let t = Src { text: &f.text, name: s.name };
    problems(&t, &f.left);
    println!("{} fixed{}, {} left", f.done.len(), if a.dry { " (not saved)" } else { "" }, f.left.len());
    !f.left.is_empty() as i32
}
