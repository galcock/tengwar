//! What each function can touch outside itself, following the calls it makes.
use crate::ast::*;
use crate::resolve;
use std::collections::HashMap;
use std::rc::Rc;

pub const PRINT: u16 = 1;
pub const INPUT: u16 = 2;
pub const READ: u16 = 4;
pub const WRITE: u16 = 8;
pub const ENV: u16 = 16;
pub const TIME: u16 = 32;
pub const RANDOM: u16 = 64;
pub const EXIT: u16 = 128;
pub const GLOBAL: u16 = 256;
const NAMES: [&str; 9] = ["print", "input", "read files", "write files", "environment", "time", "random", "exit", "change globals"];

pub fn words(e: u16) -> Vec<&'static str> {
    NAMES.iter().enumerate().filter(|(i, _)| e >> i & 1 == 1).map(|x| *x.1).collect()
}
/// Permissions a program needs, as given to `--allow`.
pub fn allow(e: u16) -> Vec<&'static str> {
    [(READ, "read"), (WRITE, "write"), (ENV, "env")].iter().filter(|x| e & x.0 != 0).map(|x| x.1).collect()
}

fn of(b: &str, args: &[Expr], kw: &[(Rc<str>, Expr)]) -> u16 {
    match b {
        "print" | "sys.stdout.write" | "sys.stdout.flush" => PRINT,
        "input" | "sys.stdin.read" | "sys.stdin.readline" | "sys.stdin.readlines" | "sys.stdin" => INPUT,
        "open" => {
            let m = args.get(1).or(kw.iter().find(|k| &*k.0 == "mode").map(|k| &k.1));
            match m.map(|e| &e.k) {
                None => READ,
                Some(EK::Str(s)) if s.starts_with(['w', 'a', 'x']) => WRITE,
                Some(EK::Str(s)) if !s.contains('+') => READ,
                _ => READ | WRITE,
            }
        }
        "os.path.exists" => READ,
        "os.getenv" => ENV,
        "exit" | "quit" | "sys.exit" => EXIT,
        b if b.starts_with("time.") => TIME,
        b if b.starts_with("random.") => RANDOM,
        _ => 0,
    }
}

/// Every statement in a function, at any depth, but not in functions inside it.
pub fn each_stmt(b: &[Stmt], f: &mut dyn FnMut(&Stmt)) {
    for s in b {
        f(s);
        match &s.k {
            SK::If(_, a, b) | SK::While(_, a, b) | SK::For(_, _, a, b) => {
                each_stmt(a, f);
                each_stmt(b, f)
            }
            SK::With(_, a) => each_stmt(a, f),
            SK::Match(_, cs) => cs.iter().for_each(|c| each_stmt(&c.body, f)),
            SK::Try(a, hs, b, c) => {
                each_stmt(a, f);
                hs.iter().for_each(|h| each_stmt(&h.body, f));
                each_stmt(b, f);
                each_stmt(c, f)
            }
            _ => {}
        }
    }
}

struct Look<'a> {
    m: &'a Module,
    own: u16,
    calls: Vec<Rc<str>>,
}
impl Look<'_> {
    fn expr(&mut self, e: &Expr) {
        match &e.k {
            EK::Call(f, a, kw) => {
                if let Some(b) = self.m.builtin(f) {
                    self.own |= of(b, a, kw);
                }
            }
            EK::Name(n, _) => match self.m.builtin(e) {
                Some(b) if b != "open" => self.own |= of(b, &[], &[]),
                Some(_) => {}
                None => match self.m.res(e) {
                    Some(Res::Func(i)) => self.calls.push(self.m.funcs[i as usize].name.clone()),
                    _ => self.calls.push(n.clone()),
                },
            },
            EK::Attr(_, n) => match (self.m.builtin(e), self.m.res(e)) {
                (Some(b), _) => self.own |= of(b, &[], &[]),
                (_, Some(Res::Func(i))) => self.calls.push(self.m.funcs[i as usize].name.clone()),
                _ => self.calls.push(n.clone()),
            },
            EK::Lambda(f) => self.body(&f.body),
            _ => {}
        }
    }
    fn body(&mut self, b: &[Stmt]) {
        each_stmt(b, &mut |s| {
            resolve::walk_exprs(s, &mut |e| self.expr(e));
            match &s.k {
                SK::Global(_) => self.own |= GLOBAL,
                SK::Def(f, _) => self.body(&f.body),
                _ => {}
            }
        });
    }
}

/// Effects by function name (methods as `Class.method`), and of the whole program.
pub fn find(m: &Module) -> (HashMap<String, u16>, u16) {
    let mut fns: Vec<(String, Rc<str>, Look)> = vec![];
    let mut add = |full: String, f: &Rc<Func>| {
        let mut l = Look { m, own: 0, calls: vec![] };
        l.body(&f.body);
        fns.push((full, f.name.clone(), l));
    };
    for f in &m.funcs {
        add(f.name.to_string(), f);
    }
    for c in &m.classes {
        for f in &c.methods {
            add(format!("{}.{}", c.name, f.name), f);
        }
    }
    let mut top = Look { m, own: 0, calls: vec![] };
    top.body(&m.main.body);
    // Calls are matched by name, so a method counts for every class that has one like it.
    let mut by: HashMap<Rc<str>, u16> = HashMap::new();
    loop {
        let mut changed = false;
        for (_, n, l) in &fns {
            let e = l.calls.iter().fold(l.own, |e, c| e | by.get(c).copied().unwrap_or(0));
            let old = by.entry(n.clone()).or_default();
            if *old | e != *old {
                *old |= e;
                changed = true;
            }
        }
        for c in &m.classes {
            let e = by.get("__init__").copied().unwrap_or(0) & if c.methods.iter().any(|f| &*f.name == "__init__") { !0 } else { 0 };
            let old = by.entry(c.name.clone()).or_default();
            if *old | e != *old {
                *old |= e;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    let sum = |l: &Look| l.calls.iter().fold(l.own, |e, c| e | by.get(c).copied().unwrap_or(0));
    let all = sum(&top);
    (fns.iter().map(|(n, _, l)| (n.clone(), sum(l))).collect(), all)
}

/// What in a program changes things outside the function doing it, so that running it early would show.
pub struct Movers {
    names: std::collections::HashSet<Rc<str>>,
}
const CHANGE: &[&str] = &[
    "append", "appendleft", "add", "pop", "popleft", "popitem", "update", "extend", "extendleft", "insert", "remove", "discard", "clear", "sort", "reverse",
    "setdefault", "subtract", "move_to_end", "rotate", "write", "writelines", "send", "__setitem__", "__next__", "difference_update", "intersection_update",
    "symmetric_difference_update", "seed", "shuffle", "readline", "readlines", "read",
];
fn root(e: &Expr) -> &Expr {
    match &e.k {
        EK::Attr(b, _) | EK::Index(b, _) | EK::Slice(b, ..) => root(b),
        _ => e,
    }
}
/// The local variables an assignment to `t` sets.
fn bound(t: &Expr, f: &mut dyn FnMut(u32)) {
    match &t.k {
        EK::Name(_, r) => {
            if let Res::Local(i) = r.get() {
                f(i)
            }
        }
        EK::Tuple(v) | EK::List(v) => v.iter().for_each(|t| bound(t, f)),
        EK::Star(t) => bound(t, f),
        _ => {}
    }
}
/// Made on the spot, so nobody else holds it.
fn fresh(m: &Module, e: &Expr) -> bool {
    match &e.k {
        EK::List(_) | EK::Dict(..) | EK::Set(_) | EK::Comp(..) => true,
        EK::Bin(_, a, _) => fresh(m, a),
        EK::Call(f, ..) => {
            matches!(m.res(f), Some(Res::Class(_)))
                || m.builtin(f).is_some_and(|b| matches!(b, "list" | "dict" | "set" | "sorted" | "bytearray") || b.starts_with("collections."))
        }
        _ => false,
    }
}
impl Movers {
    pub fn find(m: &Module) -> Movers {
        let mut fns: Vec<(Rc<str>, bool, Vec<Rc<str>>)> = vec![];
        let mut add = |f: &Rc<Func>, name: &Rc<str>| {
            let mut own = std::collections::HashSet::new();
            let mut old = std::collections::HashSet::new();
            each_stmt(&f.body, &mut |s| {
                let (ts, v) = match &s.k {
                    SK::Assign(t, v) => (t.iter().collect::<Vec<_>>(), Some(v)),
                    SK::Ann(t, _, v) => (vec![t], v.as_ref()),
                    SK::For(t, ..) => (vec![t], None),
                    SK::With(w, _) => (w.iter().filter_map(|w| w.1.as_ref()).collect(), None),
                    _ => return,
                };
                for t in ts {
                    let good = v.is_some_and(|v| fresh(m, v)) && matches!(t.k, EK::Name(..));
                    bound(t, &mut |i| {
                        if good { own.insert(i) } else { old.insert(i) };
                    });
                }
            });
            let made = matches!(&*f.name, "__init__" | "__post_init__");
            let mine = |e: &Expr| match &root(e).k {
                EK::Name(_, r) => match r.get() {
                    Res::Local(0) if made => true,
                    Res::Local(i) => i as usize >= f.params.len() && own.contains(&i) && !old.contains(&i),
                    _ => false,
                },
                _ => fresh(m, root(e)),
            };
            let (mut moves, mut calls) = (false, vec![]);
            scan(m, &f.body, &mine, &mut moves, &mut calls);
            fns.push((name.clone(), moves, calls));
        };
        m.funcs.iter().for_each(|f| add(f, &f.name));
        for c in &m.classes {
            for f in &c.methods {
                add(f, &f.name);
                if matches!(&*f.name, "__init__" | "__post_init__") {
                    add(f, &c.name);
                }
            }
        }
        let mut names = std::collections::HashSet::new();
        loop {
            let n = names.len();
            for (f, own, calls) in &fns {
                if *own || calls.iter().any(|c| names.contains(c)) {
                    names.insert(f.clone());
                }
            }
            if n == names.len() {
                return Movers { names };
            }
        }
    }
    /// Would working this out change anything a later step could see?
    pub fn stirs(&self, m: &Module, e: &Expr) -> bool {
        let (mut moves, mut calls) = (false, vec![]);
        look(m, e, &|_| false, &mut moves, &mut calls);
        moves || calls.iter().any(|c| self.names.contains(c))
    }
}
fn scan(m: &Module, b: &[Stmt], mine: &dyn Fn(&Expr) -> bool, moves: &mut bool, calls: &mut Vec<Rc<str>>) {
    each_stmt(b, &mut |s| {
        resolve::walk_exprs(s, &mut |e| one(m, e, mine, moves, calls));
        let mut set = |t: &Expr| resolve::walk(t, &mut |t| *moves |= matches!(t.k, EK::Attr(..) | EK::Index(..) | EK::Slice(..)) && !mine(t));
        match &s.k {
            SK::Assign(t, _) => t.iter().for_each(set),
            SK::Aug(t, ..) | SK::Ann(t, ..) | SK::For(t, ..) => set(t),
            SK::Del(t) => t.iter().for_each(set),
            SK::Global(_) | SK::Nonlocal(_) => *moves = true,
            SK::Def(f, _) => scan(m, &f.body, &|_| false, moves, calls),
            _ => {}
        }
    });
}
fn look(m: &Module, e: &Expr, mine: &dyn Fn(&Expr) -> bool, moves: &mut bool, calls: &mut Vec<Rc<str>>) {
    resolve::walk(e, &mut |e| one(m, e, mine, moves, calls));
}
fn one(m: &Module, e: &Expr, mine: &dyn Fn(&Expr) -> bool, moves: &mut bool, calls: &mut Vec<Rc<str>>) {
    match &e.k {
        EK::Call(f, a, _) => {
            if let Some(b) = m.builtin(f) {
                let touches = matches!(b, "next" | "setattr" | "delattr") || b.starts_with("heapq.") && !b.contains("st") || b.contains("insort") || b.ends_with(".shuffle");
                *moves |= touches && !a.first().is_some_and(mine);
            } else if let EK::Attr(o, n) = &f.k {
                *moves |= CHANGE.contains(&&**n) && !mine(o);
            }
        }
        EK::Name(n, _) => match m.res(e) {
            Some(Res::Func(i)) => {
                let f = &m.funcs[i as usize].name;
                *moves |= ["heapq__heap", "bisect__insort", "random__shuffle"].iter().any(|p| f.starts_with(p));
                calls.push(f.clone())
            }
            _ => calls.push(n.clone()),
        },
        EK::Attr(_, n) => match m.res(e) {
            Some(Res::Func(i)) => calls.push(m.funcs[i as usize].name.clone()),
            _ => calls.push(n.clone()),
        },
        EK::Lambda(f) => scan(m, &f.body, &|_| false, moves, calls),
        _ => {}
    }
}
