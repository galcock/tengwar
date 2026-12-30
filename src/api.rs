//! What tools can ask for: run, check and fix, as plain functions and as JSON.
use crate::ast::{Diag, Edit, Sev};
use crate::engine::{self, Opts};
use crate::js::{obj, Js};
use crate::prove::{self, Proof};
use crate::report::{trim, Src};
use crate::{check, classes, effects, host, mem, resolve};
use std::sync::atomic::Ordering::Relaxed;

/// The language on one page.
pub const CARD: &str = include_str!("card.md");

#[derive(Default)]
pub struct Checkup {
    pub diags: Vec<Diag>,
    pub proof: Option<Proof>,
    /// Name, inferred signature, effects.
    pub functions: Vec<(String, String, u16)>,
    pub effects: u16,
    /// Why it will run in the slower engine.
    pub slow: Option<(crate::ast::Span, String)>,
    pub ms: f64,
}
impl Checkup {
    pub fn ok(&self) -> bool {
        self.diags.iter().all(|d| d.sev != Sev::Error)
    }
}

pub fn check(src: &str, tests: bool, secs: f64) -> Checkup {
    let t0 = host::clock(false);
    let mut r = Checkup::default();
    let (m, mut d) = resolve::build(src);
    let cs = classes::Classes::build(&m, &mut d);
    if d.iter().any(|d| d.sev == Sev::Error) {
        r.diags = d;
        r.ms = (host::clock(false) - t0) * 1e3;
        return r;
    }
    let c = check::check(&m, &cs);
    d.extend(c.diags);
    d.extend(crate::sigs::check(&m, &cs, &d));
    d.sort_by_key(|x| x.span.s);
    r.diags = d;
    r.slow = c.slow;
    let (by, all) = effects::find(&m);
    r.effects = all;
    let mut last = String::new();
    for (n, s) in &c.sigs {
        if *n != last {
            r.functions.push((n.clone(), s.clone(), by.get(n).copied().unwrap_or(0)));
            last = n.clone();
        }
    }
    if tests && r.ok() {
        mem::STOP.store(0, Relaxed);
        let _t = engine::Timer::new(secs);
        let mut p = prove::prove(src, &c.sigs);
        if mem::STOP.load(Relaxed) != 0 {
            p.skipped.push(format!("the rest: testing stopped after {secs} s"));
        }
        r.diags.append(&mut p.diags);
        r.proof = Some(p);
    }
    r.ms = (host::clock(false) - t0) * 1e3;
    r
}

/// What the tests covered, in words.
pub fn covered(p: &Proof) -> String {
    let n = |n: usize, w: &str| format!("{n} {w}{}", if n == 1 { "" } else { "s" });
    let mut v = vec![];
    if p.examples > 0 {
        v.push(n(p.examples, "example"));
    }
    if p.tests > 0 {
        v.push(n(p.tests, "test"));
    }
    if p.functions > 0 {
        v.push(format!("{} on {} random inputs", n(p.functions, "function"), p.inputs));
    }
    if v.is_empty() {
        return "nothing to test: add `>>>` examples, `test_` functions or annotated parameters".into();
    }
    format!("tested {}", v.join(", "))
}

pub fn check_js(s: &Src, c: &Checkup) -> Js {
    let (v, more) = trim(&c.diags, 20);
    let mut o = obj([("ok", c.ok().into()), ("diagnostics", Js::A(v.iter().map(|d| s.diag_js(d)).collect()))]);
    if more > 0 {
        o.put("more_diagnostics", more.into());
    }
    if let Some(p) = &c.proof {
        o.put(
            "tested",
            obj([
                ("examples", p.examples.into()),
                ("tests", p.tests.into()),
                ("functions", p.functions.into()),
                ("random_inputs", p.inputs.into()),
                ("skipped", Js::A(p.skipped.iter().map(|s| s.clone().into()).collect())),
            ]),
        );
    }
    let words = |e: u16| Js::A(effects::words(e).into_iter().map(Js::from).collect());
    let f = c.functions.iter().map(|(_, s, e)| {
        let mut o = obj([("signature", s.clone().into())]);
        if *e != 0 {
            o.put("effects", words(*e));
        }
        o
    });
    o.put("functions", Js::A(f.collect()));
    o.put("needs", Js::A(effects::allow(c.effects).into_iter().map(Js::from).collect()));
    o.put("ms", Js::F((c.ms * 100.0).round() / 100.0));
    o
}

pub struct Fixed {
    pub text: String,
    /// Line, problem, and what was done about it.
    pub done: Vec<(usize, String, String)>,
    /// Errors that remain.
    pub left: Vec<Diag>,
}

/// Apply every fix there is until none is left.
pub fn fix(src: &str) -> Fixed {
    let mut f = Fixed { text: src.to_string(), done: vec![], left: vec![] };
    for _ in 0..12 {
        let (m, mut d) = resolve::build(&f.text);
        let cs = classes::Classes::build(&m, &mut d);
        if d.iter().all(|d| d.sev != Sev::Error) {
            d.extend(check::check(&m, &cs).diags);
        }
        d.sort_by_key(|d| d.span.s);
        f.left = d;
        let s = Src { text: &f.text, name: "" };
        let mut edits: Vec<Edit> = vec![];
        for d in f.left.iter().filter(|d| !d.fix.is_empty()) {
            let same = |a: &Edit, b: &Edit| a.span == b.span && a.text == b.text;
            if d.fix.iter().all(|e| edits.iter().any(|x| same(e, x))) {
                continue;
            }
            if d.fix.iter().any(|e| edits.iter().any(|x| e.span.s < x.span.e.max(x.span.s + 1) && x.span.s < e.span.e.max(e.span.s + 1))) {
                continue;
            }
            edits.extend(d.fix.iter().cloned());
            f.done.push((crate::ast::line_col(&f.text, d.span.s).0, d.msg.clone(), s.fix_text(d)));
        }
        if edits.is_empty() {
            break;
        }
        edits.sort_by_key(|e| std::cmp::Reverse(e.span.s));
        let mut t = f.text.clone();
        for e in &edits {
            t.replace_range(e.span.s as usize..e.span.e as usize, &e.text);
        }
        if t == f.text {
            break;
        }
        f.text = t;
    }
    f.left.retain(|d| d.sev == Sev::Error);
    f
}

/// One request: `{"op": "run" | "check" | "fix" | "learn", "code": ..., "stdin": ..., "timeout": ...}`.
pub fn handle(req: &str) -> String {
    let bad = |m: &str| obj([("ok", false.into()), ("error", obj([("type", "BadRequest".into()), ("message", m.into())]))]).to_string();
    let q = match crate::js::parse(req) {
        Ok(q) => q,
        Err(e) => return bad(&e),
    };
    let op = q.get("op").str().unwrap_or("run");
    if op == "learn" {
        return obj([("ok", true.into()), ("text", CARD.into())]).to_string();
    }
    if op == "mcp" {
        // One message of the Model Context Protocol; `max_timeout` caps what its tools may ask for.
        let most = q.get("max_timeout").num().unwrap_or(60.0);
        let work = |w: &Js| {
            let mut w = w.clone();
            let t = w.get("timeout").num().unwrap_or(most);
            w.put("timeout", Js::F(t.min(most)));
            if let Some(m) = q.get("memory_mb").num() {
                w.put("memory_mb", Js::F(m));
            }
            handle(&w.to_string())
        };
        return crate::mcp::answer(q.get("message"), &work).unwrap_or(Js::Null).to_string();
    }
    let Some(code) = q.get("code").str() else { return bad("`code` is missing") };
    let s = Src { text: code, name: "main.tw" };
    match op {
        "run" => {
            let mut o = Opts { stdin: Some(q.get("stdin").str().unwrap_or("").into()), capture: true, output: 1 << 20, memory: 512 << 20, ..Default::default() };
            o.timeout = q.get("timeout").num().filter(|t| *t > 0.0);
            if let Some(m) = q.get("memory_mb").num().filter(|m| *m > 0.0) {
                o.memory = (m * 1048576.0) as usize;
            }
            if let Some(m) = q.get("steps").num().filter(|m| *m > 0.0) {
                o.steps = m as u64;
            }
            if let Js::A(v) = q.get("args") {
                o.argv.extend(v.iter().filter_map(|a| a.str().map(String::from)));
            }
            if q.get("engine").str() == Some("interp") {
                o.engine = engine::Pick::Interp;
            }
            s.ran_js(&engine::run(code, &o)).to_string()
        }
        "check" => check_js(&s, &check(code, *q.get("tests") != Js::B(false), q.get("timeout").num().unwrap_or(10.0))).to_string(),
        "fix" => {
            let f = fix(code);
            let left = Src { text: &f.text, name: "main.tw" };
            let done = f.done.iter().map(|(l, m, d)| obj([("line", (*l).into()), ("problem", m.clone().into()), ("change", d.clone().into())]));
            obj([
                ("ok", f.left.is_empty().into()),
                ("code", f.text.clone().into()),
                ("changes", Js::A(done.collect())),
                ("diagnostics", Js::A(f.left.iter().take(20).map(|d| left.diag_js(d)).collect())),
            ])
            .to_string()
        }
        _ => bad("`op` is one of run, check, fix and learn"),
    }
}
