//! Turns problems into text for people and models, and into JSON for tools.
use crate::ast::{line_col, Diag, Sev, Span};
use crate::engine::{At, Fail, Ran};
use crate::js::{obj, Js};

/// The program text, with library code cut off.
pub struct Src<'a> {
    pub text: &'a str,
    pub name: &'a str,
}
impl Src<'_> {
    fn has(&self, s: Span) -> bool {
        (s.s as usize) < self.text.len().max(1)
    }
    pub fn line(&self, n: usize) -> &str {
        self.text.lines().nth(n.max(1) - 1).unwrap_or("").trim_end()
    }
    /// The source line with a marker under the span.
    fn quote(&self, s: Span) -> String {
        let (l, c) = line_col(self.text, s.s);
        let t = self.line(l);
        let left = l.to_string();
        let e = if line_col(self.text, s.e).0 == l { line_col(self.text, s.e).1 } else { t.chars().count() + 1 };
        let pad: String = t.chars().take(c - 1).map(|c| if c == '\t' { '\t' } else { ' ' }).collect();
        if t.chars().count() > 160 {
            return format!("  {left} | {}...\n", t.chars().take(150).collect::<String>());
        }
        format!("  {left} | {t}\n  {} | {pad}{}\n", " ".repeat(left.len()), "^".repeat(e.saturating_sub(c).max(1)))
    }
    pub fn diag(&self, d: &Diag) -> String {
        let (l, c) = line_col(self.text, d.span.s);
        let sev = if d.sev == Sev::Error { "error" } else { "warning" };
        let mut o = format!("{}:{l}:{c}: {sev} {}: {}\n{}", self.name, d.code, d.msg, self.quote(d.span));
        if let Some(h) = &d.hint {
            o += &format!("  help: {h}\n");
        }
        if !d.fix.is_empty() {
            o += &format!("  fix: {}\n", self.fix_text(d));
        }
        o
    }
    /// What a fix does, in one line.
    pub fn fix_text(&self, d: &Diag) -> String {
        let v: Vec<String> = d
            .fix
            .iter()
            .map(|e| {
                let old = self.text.get(e.span.s as usize..e.span.e as usize).unwrap_or("");
                let new = e.text.trim_end_matches('\n');
                match (old.is_empty(), new.is_empty()) {
                    (true, _) => format!("add `{}`", if new.is_empty() { "a new line" } else { new }),
                    (_, true) => format!("remove `{}`", old.trim_end()),
                    _ => format!("`{old}` -> `{new}`"),
                }
            })
            .collect();
        v.join(", ")
    }
    pub fn diag_js(&self, d: &Diag) -> Js {
        let ((l, c), (el, ec)) = (line_col(self.text, d.span.s), line_col(self.text, d.span.e));
        let mut o = obj([
            ("code", d.code.into()),
            ("severity", if d.sev == Sev::Error { "error" } else { "warning" }.into()),
            ("message", d.msg.clone().into()),
            ("line", l.into()),
            ("column", c.into()),
            ("end_line", el.into()),
            ("end_column", ec.into()),
            ("source", self.line(l).into()),
        ]);
        if let Some(h) = &d.hint {
            o.put("help", h.clone().into());
        }
        if !d.fix.is_empty() {
            let pos = |o: u32| {
                let (l, c) = line_col(self.text, o);
                obj([("line", l.into()), ("column", c.into())])
            };
            let v = d.fix.iter().map(|e| obj([("start", pos(e.span.s)), ("end", pos(e.span.e)), ("text", e.text.clone().into())]));
            o.put("fix", Js::A(v.collect()));
        }
        o
    }
    fn vars(&self, a: &At) -> String {
        a.locals.iter().map(|(n, v)| format!("{n} = {v}")).collect::<Vec<_>>().join(", ")
    }
    fn shown<'t>(&self, f: &'t Fail) -> Vec<&'t At> {
        f.trace.iter().filter(|a| self.has(a.span)).collect()
    }
    /// An error that ended a run, with the values that led to it.
    pub fn fail(&self, f: &Fail) -> String {
        let mut o = if f.msg.is_empty() { format!("{}\n", f.name) } else { format!("{}: {}\n", f.name, f.msg) };
        if let Some(n) = f.note {
            o += &format!("  ({n})\n");
        }
        for (i, a) in self.shown(f).into_iter().enumerate() {
            let (l, _) = line_col(self.text, a.span.s);
            let place = if a.func == "<module>" { String::new() } else { format!(" in {}", a.func) };
            o += &format!("  {} {}:{l}{place}\n", if i == 0 { "at" } else { "called from" }, self.name);
            o += &format!("    {}\n", self.line(l).trim_start());
            if !a.locals.is_empty() && (i < 3) {
                o += &format!("    with {}\n", self.vars(a));
            }
            if let (0, Some((a, b))) = (i, &f.sides) {
                o += &format!("    left side: {a}\n    right side: {b}\n");
            }
        }
        o
    }
    pub fn fail_js(&self, f: &Fail) -> Js {
        let mut o = obj([("type", f.name.clone().into()), ("message", f.msg.clone().into())]);
        if let Some(n) = f.note {
            o.put("note", n.into());
        }
        if let Some((a, b)) = &f.sides {
            o.put("left", a.clone().into());
            o.put("right", b.clone().into());
        }
        let t = self.shown(f);
        if let Some(a) = t.first() {
            let (l, c) = line_col(self.text, a.span.s);
            o.put("line", l.into());
            o.put("column", c.into());
            o.put("source", self.line(l).trim_start().into());
        }
        if !t.is_empty() {
            let v = t.iter().map(|a| {
                let (l, _) = line_col(self.text, a.span.s);
                obj([
                    ("function", a.func.clone().into()),
                    ("line", l.into()),
                    ("variables", Js::O(a.locals.iter().map(|(n, v)| (n.clone(), v.clone().into())).collect())),
                ])
            });
            o.put("trace", Js::A(v.collect()));
        }
        o
    }
    pub fn ran_js(&self, r: &Ran) -> Js {
        let mut o = obj([("ok", (r.exit == 0).into()), ("exit_code", Js::I(r.exit as i64)), ("stdout", r.out.clone().into())]);
        let e = crate::host::with(|h| std::mem::take(&mut h.err));
        if !e.is_empty() {
            o.put("stderr", e.into());
        }
        if let Some(f) = &r.fail {
            o.put("error", self.fail_js(f));
        }
        if !r.diags.is_empty() {
            o.put("diagnostics", Js::A(r.diags.iter().map(|d| self.diag_js(d)).collect()));
        }
        if r.exit != 2 || r.diags.is_empty() {
            o.put("engine", if r.native { "native" } else { "interpreter" }.into());
        }
        o.put("ms", Js::F((r.ms * 100.0).round() / 100.0));
        o
    }
}
/// The most serious problems first, and not too many.
pub fn trim(d: &[Diag], max: usize) -> (Vec<&Diag>, usize) {
    let mut v: Vec<&Diag> = d.iter().collect();
    v.sort_by_key(|d| (d.sev != Sev::Error, d.span.s));
    let more = v.len().saturating_sub(max);
    v.truncate(max);
    (v, more)
}
