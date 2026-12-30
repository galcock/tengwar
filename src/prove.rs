//! Tests a program with what it already contains: the examples in its docstrings, its `test_`
//! functions, and its asserts, which are tried on random inputs.
use crate::ast::*;
use crate::classes::Classes;
use crate::effects;
use crate::interp::{halted, Frame, Interp, Stop, Tr, R};
use crate::value::{self, Dict, FnV, V};
use crate::{host, mem, parser, resolve};
use std::cell::Cell;
use std::collections::HashMap;
use std::rc::Rc;
use std::sync::atomic::Ordering::Relaxed;

#[derive(Default)]
pub struct Proof {
    pub examples: usize,
    pub tests: usize,
    /// Functions tried on random inputs, and how many inputs in all.
    pub functions: usize,
    pub inputs: usize,
    pub diags: Vec<Diag>,
    /// Things that were not tested, and why.
    pub skipped: Vec<String>,
}

const CASES: usize = 200;
/// Steps one random input may take, and one test or example.
const SHORT: u64 = 60_000;
const LONG: u64 = 100_000_000;
/// For the file's own top-level code: about half a second, so that checking stays quick.
const TOP: u64 = 8_000_000;

struct Example {
    /// Where it starts in the extended program, and how long it is.
    at: u32,
    end: u32,
    want: String,
    span: Span,
    owner: Rc<str>,
}

/// `>>>` lines of a docstring, with the output each one promises.
fn examples(doc: &str) -> Vec<(usize, String, String)> {
    let mut out: Vec<(usize, String, String)> = vec![];
    let mut open = false;
    let mut code = false;
    for (i, l) in doc.lines().enumerate() {
        let t = l.trim_start();
        if let Some(r) = t.strip_prefix(">>>") {
            out.push((i, r.strip_prefix(' ').unwrap_or(r).to_string() + "\n", String::new()));
            (open, code) = (true, true);
        } else if let (true, true, Some(r)) = (open, code, t.strip_prefix("...")) {
            let e = out.last_mut().unwrap();
            e.1 += r.strip_prefix(' ').unwrap_or(r);
            e.1.push('\n');
        } else if t.is_empty() {
            open = false;
        } else if open {
            code = false;
            let e = out.last_mut().unwrap();
            e.2 += t.trim_end();
            e.2.push('\n');
        }
    }
    out
}

fn docs(m: &Module) -> Vec<(Rc<str>, Rc<str>, Span)> {
    let mut v = vec![];
    if let Some(Stmt { k: SK::Expr(Expr { k: EK::Str(s), span }), .. }) = m.main.body.first() {
        v.push(("the file".into(), s.clone(), *span));
    }
    let mut f1 = |f: &Rc<Func>| {
        if let Some((d, s)) = &f.doc {
            v.push((f.name.clone(), d.clone(), *s))
        }
    };
    m.funcs.iter().filter(|f| f.span.s < m.user_len).for_each(&mut f1);
    m.classes.iter().filter(|c| c.span.s < m.user_len).for_each(|c| c.methods.iter().for_each(&mut f1));
    for c in &m.classes {
        if let Some((d, s)) = &c.doc {
            v.push((c.name.clone(), d.clone(), *s))
        }
    }
    v.sort_by_key(|x| x.2.s);
    v.dedup_by_key(|x| x.2.s);
    v
}

/// Position of the `n`th line of a docstring in the file.
fn doc_line(src: &str, doc: Span, line: usize) -> Span {
    let mut at = doc.s as usize;
    for _ in 0..line {
        match src[at..].find('\n') {
            Some(i) => at += i + 1,
            None => break,
        }
    }
    let l = src[at..].lines().next().unwrap_or("");
    let lead = l.find(">>>").unwrap_or(l.len() - l.trim_start().len());
    Span { s: (at + lead) as u32, e: (at + l.trim_end().len()) as u32 }
}

/// Values to try, before they are built.
#[derive(Clone, Debug, PartialEq)]
enum X {
    N,
    B(bool),
    I(i64),
    F(f64),
    S(String),
    L(Vec<X>),
    T(Vec<X>),
    Set(Vec<X>),
    D(Vec<(X, X)>),
    /// Class and constructor arguments.
    O(u32, Vec<X>),
    E(u32, usize),
}
/// How to make values of a type.
#[derive(Clone, Debug)]
enum G {
    N,
    B,
    I,
    F,
    S,
    L(Box<G>),
    T(Vec<G>),
    Set(Box<G>),
    D(Box<G>, Box<G>),
    Or(Vec<G>),
    O(u32, Vec<G>),
    E(u32),
}

fn gen_of(e: &Expr, m: &Module, cs: &Classes, depth: u32) -> Option<G> {
    if depth > 6 {
        return None;
    }
    let sub = |e: &Expr| gen_of(e, m, cs, depth + 1);
    let args = |e: &Expr| match &e.k {
        EK::Tuple(v) => v.clone(),
        _ => vec![e.clone()],
    };
    Some(match &e.k {
        EK::None => G::N,
        EK::Str(s) => sub(&parser::parse_type(s, e.span).0?)?,
        EK::Bin(Op::BitOr, a, b) => G::Or(vec![sub(a)?, sub(b)?]),
        EK::Name(n, _) => match &**n {
            "int" => G::I,
            "float" => G::F,
            "bool" => G::B,
            "str" => G::S,
            "None" => G::N,
            n => {
                if let Some(a) = m.aliases.get(n) {
                    return sub(a);
                }
                let c = cs.v.iter().position(|c| &*c.name == n && c.decl.is_some())?;
                let i = &cs.v[c];
                if i.is_enum {
                    if i.statics.is_empty() {
                        return None;
                    }
                    return Some(G::E(c as u32));
                }
                if !i.dataclass || !i.subclasses.is_empty() {
                    return None;
                }
                if i.init_fields.iter().any(|f| crate::classes::field_opts(&f.default).is_none_or(|o| !o.init)) {
                    return None;
                }
                G::O(c as u32, i.init_fields.iter().map(|f| sub(f.ann.as_ref()?)).collect::<Option<_>>()?)
            }
        },
        EK::Index(b, i) => {
            let EK::Name(n, _) = &b.k else { return None };
            let a = args(i);
            match &**n {
                "list" | "List" | "Sequence" | "Iterable" | "Collection" | "MutableSequence" => G::L(Box::new(sub(&a[0])?)),
                "set" | "Set" | "frozenset" => G::Set(Box::new(sub(&a[0])?)),
                "dict" | "Dict" | "Mapping" if a.len() == 2 => G::D(Box::new(sub(&a[0])?), Box::new(sub(&a[1])?)),
                "tuple" | "Tuple" if !matches!(a.last().map(|e| &e.k), Some(EK::Ellipsis)) => G::T(a.iter().map(sub).collect::<Option<_>>()?),
                "Optional" => G::Or(vec![sub(&a[0])?, G::N]),
                "Union" => G::Or(a.iter().map(sub).collect::<Option<_>>()?),
                "Literal" => {
                    // Only the listed values are legal, and this maker does not list values.
                    return None;
                }
                _ => return None,
            }
        }
        _ => return None,
    })
}

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0.wrapping_mul(0x2545_F491_4F6C_DD1D)
    }
    fn below(&mut self, n: usize) -> usize {
        ((self.next() >> 33) as usize) % n.max(1)
    }
    fn one(&mut self, n: usize) -> bool {
        self.below(n) == 0
    }
}
const WORDS: [&str; 14] = ["", "a", "abc", "Hello, World", "racecar", "12", "-3.5", "()[]", "a b  c", "x=1,y=2", "ÅΩ é", "\n", "A", "aabbc"];

fn make(g: &G, r: &mut Rng, size: usize) -> X {
    match g {
        G::N => X::N,
        G::B => X::B(r.one(2)),
        G::I => X::I(match r.below(12) {
            0 => 0,
            1 => 1,
            2 => -1,
            3..=8 => r.below(size * 2 + 2) as i64 - (size as i64) / 2,
            9 | 10 => r.below(200) as i64 - 50,
            _ => [1000, 255, 65_536, -1000, 97][r.below(5)],
        }),
        G::F => X::F(match r.below(8) {
            0 => 0.0,
            1 => 1.0,
            2 => -1.0,
            3..=5 => (r.below(size * 8 + 2) as f64 - size as f64 * 2.0) / 4.0,
            6 => r.below(1000) as f64 / 10.0,
            _ => [1e9, 0.1, 1e-9, -2.5][r.below(4)],
        }),
        G::S => {
            if r.one(3) {
                return X::S(WORDS[r.below(WORDS.len())].into());
            }
            let set: &[u8] = [b"ab".as_slice(), b"abcxyz ", b"0123456789", b"(){}[]", b"aA1 ,.-"][r.below(5)];
            X::S((0..r.below(size + 1)).map(|_| set[r.below(set.len())] as char).collect())
        }
        G::L(g) => {
            let mut v: Vec<X> = (0..r.below(size + 1)).map(|_| make(g, r, size / 2 + 1)).collect();
            match r.below(6) {
                0 => sort(&mut v),
                1 if !v.is_empty() => {
                    let x = v[r.below(v.len())].clone();
                    v.push(x)
                }
                _ => {}
            }
            X::L(v)
        }
        G::Set(g) => {
            let mut v: Vec<X> = vec![];
            for _ in 0..r.below(size + 1) {
                let x = make(g, r, size / 2 + 1);
                if !v.contains(&x) {
                    v.push(x)
                }
            }
            X::Set(v)
        }
        G::D(k, w) => {
            let mut v: Vec<(X, X)> = vec![];
            for _ in 0..r.below(size + 1) {
                let x = make(k, r, size / 2 + 1);
                if v.iter().all(|y| y.0 != x) {
                    v.push((x, make(w, r, size / 2 + 1)))
                }
            }
            X::D(v)
        }
        G::T(v) => X::T(v.iter().map(|g| make(g, r, size)).collect()),
        G::Or(v) => make(&v[r.below(v.len())], r, size),
        G::O(c, v) => X::O(*c, v.iter().map(|g| make(g, r, size)).collect()),
        G::E(c) => X::E(*c, r.below(1 << 16)),
    }
}
fn sort(v: &mut [X]) {
    v.sort_by(|a, b| match (a, b) {
        (X::I(a), X::I(b)) => a.cmp(b),
        (X::F(a), X::F(b)) => a.total_cmp(b),
        (X::S(a), X::S(b)) => a.cmp(b),
        _ => std::cmp::Ordering::Equal,
    })
}
/// Simpler versions of a value, simplest first.
fn smaller(x: &X) -> Vec<X> {
    fn seq(v: &[X], wrap: impl Fn(Vec<X>) -> X, cut: bool) -> Vec<X> {
        let mut o = vec![];
        if cut && !v.is_empty() {
            o.push(wrap(vec![]));
            if v.len() > 2 {
                o.push(wrap(v[..v.len() / 2].to_vec()));
                o.push(wrap(v[v.len() / 2..].to_vec()));
            }
            for i in 0..v.len() {
                let mut w = v.to_vec();
                w.remove(i);
                o.push(wrap(w));
            }
        }
        for i in 0..v.len() {
            // Values that are equal may have to stay equal, so change those together too.
            let twins = (0..v.len()).filter(|k| v[*k] == v[i]).count() > 1;
            if twins && !v[..i].contains(&v[i]) {
                for s in smaller(&v[i]) {
                    o.push(wrap(v.iter().map(|x| if *x == v[i] { s.clone() } else { x.clone() }).collect()));
                }
            }
            for s in smaller(&v[i]) {
                let mut w = v.to_vec();
                w[i] = s;
                o.push(wrap(w));
            }
        }
        o
    }
    match x {
        X::B(true) => vec![X::B(false)],
        X::I(i) if *i != 0 => {
            let mut v = vec![0, i / 2, i - i.signum()];
            if *i < 0 {
                v.insert(1, -i);
            }
            v.dedup();
            v.into_iter().filter(|x| x != i).map(X::I).collect()
        }
        X::F(f) if *f != 0.0 => {
            let mut v = vec![0.0, f.trunc(), (f / 2.0).trunc()];
            if *f < 0.0 {
                v.insert(1, -f);
            }
            v.into_iter().filter(|x| x != f).map(X::F).collect()
        }
        X::S(s) if !s.is_empty() => {
            let c: Vec<char> = s.chars().collect();
            let mut o = vec![String::new()];
            if c.len() > 2 {
                o.push(c[..c.len() / 2].iter().collect());
                o.push(c[c.len() / 2..].iter().collect());
            }
            for i in 0..c.len() {
                let mut d = c.clone();
                d.remove(i);
                o.push(d.iter().collect());
                if !matches!(c[i], 'a' | '0' | ' ' | '(' | ')' | '[' | ']' | '{' | '}') {
                    let mut d = c.clone();
                    d[i] = if c[i].is_ascii_digit() { '0' } else { 'a' };
                    o.push(d.iter().collect());
                    if c[i].is_uppercase() && c[i] != 'A' {
                        d[i] = 'A';
                        o.push(d.iter().collect());
                    }
                }
            }
            o.into_iter().map(X::S).collect()
        }
        X::L(v) => seq(v, X::L, true),
        X::Set(v) => seq(v, X::Set, true),
        X::T(v) => seq(v, X::T, false),
        X::O(c, v) => seq(v, |v| X::O(*c, v), false),
        X::D(v) => (0..v.len())
            .map(|i| {
                let mut w = v.clone();
                w.remove(i);
                X::D(w)
            })
            .collect(),
        X::E(c, i) if *i != 0 => vec![X::E(*c, 0)],
        _ => vec![],
    }
}

fn big(x: &X) -> bool {
    match x {
        X::I(i) => i.abs() > 500,
        X::F(f) => f.abs() > 500.0,
        X::L(v) | X::T(v) | X::Set(v) | X::O(_, v) => v.iter().any(big),
        _ => false,
    }
}

enum End {
    Fine,
    /// The inputs are not ones the function accepts.
    NotFor,
    Slow,
    Fail { name: String, msg: String, span: Span, trace: Vec<Tr>, assert: bool, sides: Option<(String, String)> },
}

struct Prover {
    i: Interp,
    m: Rc<Module>,
    p: Proof,
}

impl Prover {
    fn build(&mut self, x: &X) -> R<V> {
        let all = |me: &mut Self, v: &[X]| v.iter().map(|x| me.build(x)).collect::<R<Vec<V>>>();
        Ok(match x {
            X::N => V::None,
            X::B(b) => V::Bool(*b),
            X::I(i) => V::Int(*i),
            X::F(f) => V::Float(*f),
            X::S(s) => value::s(s.clone()),
            X::L(v) => value::list(all(self, v)?),
            X::T(v) => value::tuple(all(self, v)?),
            X::Set(v) => {
                let mut d = Dict::default();
                all(self, v)?.into_iter().for_each(|v| {
                    d.insert(v, V::None);
                });
                value::set(d)
            }
            X::D(v) => {
                let mut d = Dict::default();
                for (k, v) in v {
                    let (k, v) = (self.build(k)?, self.build(v)?);
                    d.insert(k, v);
                }
                value::dict(d)
            }
            X::O(c, v) => {
                let a = all(self, v)?;
                self.i.call(&V::Fn(Rc::new(FnV::Class(*c))), a, vec![], Span::default())?
            }
            X::E(c, i) => {
                let v = self.i.static_values(*c);
                v[i % v.len()].clone()
            }
        })
    }
    fn budget(&mut self, n: u64) {
        self.i.max_steps = self.i.steps.saturating_add(n);
    }
    fn end<T>(&mut self, r: R<T>, own: Option<&Func>) -> End {
        host::with(|h| h.take());
        match r {
            Ok(_) => End::Fine,
            Err(Stop::Halt) if halted().is_some() => End::Fine,
            Err(Stop::Halt) => {
                // One greedy input must not end the whole test.
                let _ = mem::STOP.compare_exchange(mem::MEMORY, 0, Relaxed, Relaxed);
                End::Slow
            }
            Err(Stop::Exc(x)) => {
                self.budget(SHORT);
                let (name, msg) = self.i.exc_text(&x.obj);
                let assert = name == "AssertionError";
                if name == "MemoryError" {
                    return End::Slow;
                }
                if x.raised || name == "NotImplementedError" {
                    return End::Fine;
                }
                if let Some(f) = own {
                    let at = x.trace.first().map_or(x.span, |t| t.span);
                    if assert && x.trace.len() <= 1 && needs(f).any(|s| *s == at) {
                        return End::NotFor;
                    }
                }
                let span = x.trace.iter().map(|t| t.span).find(|s| s.s < self.m.user_len).unwrap_or(x.span);
                End::Fail { name, msg, span, trace: x.trace, assert, sides: x.sides }
            }
        }
    }
    fn try_one(&mut self, f: &Rc<Func>, a: &[X], own: bool) -> End {
        self.budget(SHORT);
        let mut v = vec![];
        for x in a {
            match self.build(x) {
                Ok(x) => v.push(x),
                Err(_) => return End::NotFor,
            }
        }
        let r = self.i.call_user(f, &Rc::new(vec![]), v, vec![], f.span);
        self.end(r, own.then_some(f))
    }
    fn shown(&mut self, f: &Func, a: &[X]) -> String {
        self.budget(SHORT);
        let v: Vec<String> = a
            .iter()
            .map(|x| match self.build(x) {
                Ok(v) => self.i.repr(&v, Span::default()).unwrap_or_else(|_| "?".into()),
                Err(_) => "?".into(),
            })
            .collect();
        format!("{}({})", f.name, v.join(", "))
    }

    /// Try a function on random inputs and report the simplest one it fails on.
    fn random(&mut self, f: &Rc<Func>, gs: &[G], is_test: bool) {
        let mut r = Rng(0x9E37_79B9_7F4A_7C15 ^ (f.name.len() as u64) << 32 ^ f.span.s as u64);
        let mut seen: Vec<(String, Span)> = vec![];
        let (mut ran, mut slow) = (0, 0);
        for k in 0..CASES * 3 {
            if ran >= CASES || slow > 8 || seen.len() >= 3 || mem::STOP.load(Relaxed) != 0 {
                break;
            }
            let a: Vec<X> = gs.iter().map(|g| make(g, &mut r, 1 + k * 12 / CASES)).collect();
            match self.try_one(f, &a, true) {
                End::Fine => ran += 1,
                End::NotFor => {}
                End::Slow => slow += 1,
                End::Fail { name, span, .. } => {
                    ran += 1;
                    if seen.iter().any(|s| s.0 == name && s.1 == span) {
                        continue;
                    }
                    self.report(f, a, &name, span, is_test);
                    seen.push((name, span));
                }
            }
        }
        self.p.inputs += ran;
        self.p.functions += (ran > 0) as usize;
        if ran == 0 && mem::STOP.load(Relaxed) == 0 {
            let why = if slow > 0 { "it was too slow on every input tried" } else { "no random input met its asserts" };
            self.p.skipped.push(format!("`{}`: {why}", f.name));
        }
    }
    fn report(&mut self, f: &Rc<Func>, mut a: Vec<X>, name: &str, at: Span, is_test: bool) {
        let mut left = 400;
        'again: loop {
            for i in 0..a.len() {
                for s in smaller(&a[i]) {
                    if left == 0 {
                        break 'again;
                    }
                    left -= 1;
                    let mut b = a.clone();
                    b[i] = s;
                    if matches!(self.try_one(f, &b, true), End::Fail { name: n, span, .. } if n == name && span == at) {
                        a = b;
                        continue 'again;
                    }
                }
            }
            break;
        }
        // Deep recursion is only a bug when small numbers cause it.
        if name == "RecursionError" && a.iter().any(big) {
            return;
        }
        let call = self.shown(f, &a);
        let End::Fail { name, msg, span, trace, assert, sides } = self.try_one(f, &a, true) else { return };
        let what = if msg.is_empty() { name.clone() } else { format!("{name}: {msg}") };
        if assert && self.p.diags.iter().any(|d| d.span == span) {
            return;
        }
        let vars = there(trace.first(), &sides);
        let own = trace.len() <= 1;
        let d = if is_test {
            Diag::err("E503", span, format!("`{call}` fails with {what}"))
        } else if assert && own {
            Diag::err("E502", span, format!("this assert does not hold for `{call}`{}", if msg.is_empty() { String::new() } else { format!(": {msg}") }))
        } else if assert {
            let callee = trace.first().map_or("a function".to_string(), |t| format!("`{}`", t.func));
            Diag::warn("W502", span, format!("`{call}` gives {callee} an argument its assert rejects"))
        } else {
            Diag::warn("W501", span, format!("`{call}` fails with {what}"))
        };
        let mut h = vec![];
        if d.sev == Sev::Warning {
            h.push(format!("handle this case, or start `{}` with an `assert` saying which inputs it accepts", f.name));
        }
        h.extend(vars);
        self.p.diags.push(if h.is_empty() { d } else { d.hint(h.join("; ")) });
    }

    /// The same value written differently, such as with the other kind of quotes.
    fn equal(&mut self, want: &str, got: &str) -> bool {
        let mut both = [want, got].into_iter().map(|t| {
            let (b, d) = parser::parse(&format!("{}\n", t.replace('\n', " ")), 0, &Cell::new(0));
            match b.first().map(|s| &s.k) {
                Some(SK::Expr(e)) if d.is_empty() && b.len() == 1 && literal(e) => Some(e.clone()),
                _ => None,
            }
        });
        let (Some(Some(a)), Some(Some(b))) = (both.next(), both.next()) else { return false };
        let mut fr = match self.i.begin() {
            Ok(f) => f,
            Err(_) => return false,
        };
        let mut show = |e: &Expr| self.i.eval(e, &mut fr).and_then(|v| self.i.repr(&v, e.span)).ok();
        let a = show(&a);
        a.is_some() && a == show(&b)
    }

    fn example(&mut self, e: &Example, body: &[Stmt], fr: &mut Frame) {
        self.p.examples += 1;
        self.budget(LONG);
        host::with(|h| h.take());
        let mut r: R<()> = Ok(());
        let mut value = V::None;
        for s in body.iter().filter(|s| e.at <= s.span.s && s.span.s < e.end) {
            r = match &s.k {
                SK::Expr(x) => self.i.eval(x, fr).and_then(|v| {
                    if !matches!(v, V::None) {
                        let t = self.i.repr(&v, x.span)?;
                        host::with(|h| h.print(&format!("{t}\n")));
                    }
                    value = v;
                    Ok(())
                }),
                _ => self.i.top(std::slice::from_ref(s), fr),
            };
            if r.is_err() {
                break;
            }
        }
        let mut got = host::with(|h| h.take());
        match r {
            // Without a promise there is nothing to compare, except in `f(x) == y`.
            Ok(()) if e.want.is_empty() => match value {
                V::Bool(false) if got == "False\n" => {
                    self.p.diags.push(Diag::err("E501", e.span, "this example is false"));
                    return;
                }
                _ => return,
            },
            Ok(()) => {}
            Err(Stop::Halt) if halted().is_none() => {
                self.p.skipped.push(format!("an example of `{}`: it takes too long", e.owner));
                return;
            }
            Err(Stop::Halt) => got += &format!("SystemExit: {}\n", halted().unwrap_or(0)),
            Err(Stop::Exc(x)) => {
                self.budget(SHORT);
                let (n, m) = self.i.exc_text(&x.obj);
                got += &if m.is_empty() { format!("{n}\n") } else { format!("{n}: {m}\n") };
            }
        }
        let clean = |s: &str| s.lines().map(|l| l.trim()).collect::<Vec<_>>().join("\n").trim().to_string();
        let mut want = clean(&e.want);
        // Of a traceback only the last line counts.
        if want.starts_with("Traceback (most recent call last):") {
            want = want.lines().last().unwrap_or("").into();
        }
        let got = clean(&got);
        if !same(&want, &got) && !self.equal(&want, &got) {
            let cut = |s: &str| if s.is_empty() { "nothing".to_string() } else { format!("`{}`", s.chars().take(300).collect::<String>().replace('\n', "\\n")) };
            self.p.diags.push(
                Diag::err("E501", e.span, format!("this example promises {} but gives {}", cut(&want), cut(&got)))
                    .hint("one of the two is wrong: the code or the example"),
            );
        }
    }
}
fn literal(e: &Expr) -> bool {
    match &e.k {
        EK::Int(_) | EK::BigInt(_) | EK::Float(_) | EK::Str(_) | EK::Bool(_) | EK::None => true,
        EK::Un(_, a) => literal(a),
        EK::List(v) | EK::Tuple(v) | EK::Set(v) => v.iter().all(literal),
        EK::Dict(v) => v.iter().all(|(k, v)| k.as_ref().is_some_and(literal) && literal(v)),
        _ => false,
    }
}
/// The values in play where something failed.
fn there(t: Option<&Tr>, sides: &Option<(String, String)>) -> Option<String> {
    let mut v: Vec<String> = t.map(|t| t.locals.iter().map(|(n, v)| format!("{n} = {v}")).collect()).unwrap_or_default();
    if let Some((a, b)) = sides {
        v.push(format!("left side = {a}, right side = {b}"));
    }
    (!v.is_empty()).then(|| format!("there, {}", v.join(", ")))
}
/// Equal, where `...` in the promise stands for anything.
fn same(want: &str, got: &str) -> bool {
    if want == got {
        return true;
    }
    if !want.contains("...") {
        return false;
    }
    let mut at = 0;
    let parts: Vec<&str> = want.split("...").collect();
    for (i, p) in parts.iter().enumerate() {
        match got[at..].find(p) {
            Some(k) if i > 0 || k == 0 => at += k + p.len(),
            _ => return false,
        }
    }
    parts.last().unwrap().is_empty() || got.ends_with(parts.last().unwrap())
}
/// The asserts a function starts with: what it demands of its inputs.
fn needs(f: &Func) -> impl Iterator<Item = &Span> {
    f.body
        .iter()
        .skip_while(|s| matches!(&s.k, SK::Expr(Expr { k: EK::Str(_), .. })))
        .map_while(|s| match &s.k {
            SK::Assert(c, _) => Some(&c.span),
            _ => None,
        })
}

/// `sigs` are the inferred signatures, for parameters without annotations.
pub fn prove(src: &str, sigs: &[(String, String)]) -> Proof {
    let first = resolve::build(src).0;
    let mut p = Proof::default();
    // Examples become more top-level code, so they see everything the file defines.
    let mut long = src.trim_end().to_string() + "\n";
    let mut ex = vec![];
    for (owner, doc, span) in docs(&first) {
        for (line, code, want) in examples(&doc) {
            let at = doc_line(src, span, line);
            let (_, bad) = parser::parse(&code, 0, &Cell::new(0));
            if let Some(b) = bad.iter().find(|d| d.sev == Sev::Error) {
                p.skipped.push(format!("the example on line {}: {}", line_col(src, at.s).0, b.msg));
                continue;
            }
            let s = long.len() as u32;
            long += &code;
            ex.push(Example { at: s, end: long.len() as u32, want, span: at, owner: owner.clone() });
        }
    }
    let (m, mut d) = resolve::build(&long);
    let cs = Classes::build(&m, &mut d);
    let user = src.len() as u32;
    let mut broken = false;
    for b in d.into_iter().filter(|d| d.sev == Sev::Error) {
        match ex.iter().find(|e| e.at <= b.span.s && b.span.s < e.end) {
            Some(e) => p.diags.push(Diag { span: e.span, fix: vec![], ..b }),
            None => broken = true,
        }
    }
    if broken || !p.diags.is_empty() {
        return p;
    }
    let (eff, _) = effects::find(&m);
    let (m, cs) = (Rc::new(m), Rc::new(cs));
    host::with(|h| {
        h.reset();
        // The same program always gets the same verdict.
        h.seed = Some(0x5eed);
        h.set_stdin(String::new());
        (h.allow_read, h.allow_write, h.allow_env) = (false, false, false);
        h.capture = true;
        h.out_limit = 1 << 24;
    });
    let mut i = Interp::new(m.clone(), cs.clone());
    i.name = "__test__";
    #[cfg(not(target_arch = "wasm32"))]
    {
        i.max_depth = 2_000;
    }
    i.max_steps = TOP;
    let mut t = Prover { i, m: m.clone(), p };
    let main = m.main.clone();
    let cut = main.body.iter().position(|s| s.span.s >= user).unwrap_or(main.body.len());
    let mut fr = match t.i.begin() {
        Ok(f) => f,
        Err(_) => return t.p,
    };
    // Run the file itself. A script that needs input stops there, but its functions can still be tested.
    let mut stuck = false;
    for s in &main.body[..cut] {
        if stuck && !matches!(s.k, SK::Def(..) | SK::Class(_)) {
            continue;
        }
        match t.i.top(std::slice::from_ref(s), &mut fr) {
            Ok(()) => {}
            Err(Stop::Halt) if halted().is_some() => stuck = true,
            Err(Stop::Halt) => {
                stuck = true;
                t.budget(LONG);
                t.p.skipped.push("the top-level code: it takes too long".into());
            }
            Err(Stop::Exc(x)) => {
                stuck = true;
                t.budget(SHORT);
                let (n, msg) = t.i.exc_text(&x.obj);
                if matches!(&*n, "EOFError" | "PermissionError") {
                    let l = line_col(src, x.span.s).0;
                    t.p.skipped.push(format!("the top-level code from line {l}: it needs input, files or the environment"));
                } else {
                    let inner = x.trace.iter().find(|t| t.span.s < user);
                    let span = inner.map_or(x.span, |t| t.span);
                    let mut d = Diag::err("E500", span, format!("running this file fails with {n}{}", if msg.is_empty() { String::new() } else { format!(": {msg}") }));
                    if let Some(h) = there(inner, &x.sides) {
                        d = d.hint(h);
                    }
                    t.p.diags.push(d);
                }
                t.budget(LONG);
            }
        }
    }
    host::with(|h| h.take());
    for e in &ex {
        t.example(e, &main.body, &mut fr);
    }
    let known: HashMap<&str, &str> = sigs.iter().rev().map(|(a, b)| (&**a, &**b)).collect();
    let outside = effects::INPUT | effects::READ | effects::WRITE | effects::ENV | effects::EXIT | effects::TIME;
    for s in &main.body[..cut] {
        let SK::Def(f, _) = &s.k else { continue };
        let test = f.name.starts_with("test");
        if test && f.params.is_empty() {
            t.p.tests += 1;
            t.budget(LONG);
            let r = t.i.call_user(f, &Rc::new(vec![]), vec![], vec![], f.span);
            let raised = matches!(&r, Err(Stop::Exc(x)) if x.raised);
            match t.end(r.map(|_| ()), None) {
                End::Slow => t.p.skipped.push(format!("`{}`: it takes too long", f.name)),
                End::Fail { name, msg, span, trace, sides, .. } => {
                    let what = if msg.is_empty() { name } else { format!("{name}: {msg}") };
                    let mut d = Diag::err("E503", span, format!("`{}` fails with {what}", f.name));
                    if let Some(h) = there(trace.first(), &sides) {
                        d = d.hint(h);
                    }
                    t.p.diags.push(d);
                }
                End::Fine if raised => t.p.diags.push(Diag::err("E503", f.span, format!("`{}` raises an error", f.name))),
                _ => {}
            }
            continue;
        }
        if f.params.is_empty() || !f.decorators.is_empty() || eff.get(&*f.name).is_some_and(|e| e & outside != 0) {
            continue;
        }
        // Parameters without annotations take the type the checker found for them.
        let sig = known.get(&*f.name).map(|s| format!("def {}: pass\n", s.rsplit_once(" -> ").map_or(*s, |x| x.0)));
        let sig = sig.map(|s| parser::parse(&s, 0, &Cell::new(1 << 30)).0);
        let inferred = sig.as_ref().and_then(|b| match b.first().map(|s| &s.k) {
            Some(SK::Def(f, _)) => Some(f.clone()),
            _ => None,
        });
        let gs: Option<Vec<G>> = f
            .params
            .iter()
            .enumerate()
            .map(|(i, p)| {
                if p.star {
                    return None;
                }
                let a = p.ann.as_ref().or_else(|| inferred.as_ref()?.params.get(i)?.ann.as_ref())?;
                gen_of(a, &m, &cs, 0)
            })
            .collect();
        match gs {
            Some(gs) => t.random(f, &gs, test),
            None if test => t.p.skipped.push(format!("`{}`: its parameters need type annotations", f.name)),
            None => {}
        }
    }
    t.p.diags.sort_by_key(|d| (d.sev != Sev::Error, d.span.s));
    t.p
}
