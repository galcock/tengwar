//! Builds a `Module`: finds functions, classes and library code, and gives every name a slot.
use crate::ast::*;
use crate::parser::parse;
use crate::prelude;
use std::cell::Cell;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

struct FnCtx {
    func: Rc<Func>,
    /// name -> slot, innermost block last (comprehensions add blocks)
    blocks: Vec<HashMap<Rc<str>, u32>>,
    scope: Scope,
    globals: HashSet<Rc<str>>,
    nonlocals: HashSet<Rc<str>>,
    info: HashMap<Rc<str>, Bind>,
    captured: HashSet<u32>,
    /// Slots a nested function rebinds with `nonlocal`.
    mutated: HashSet<u32>,
    frees: HashMap<Rc<str>, u32>,
    is_main: bool,
}

#[derive(Default, Clone)]
struct Bind {
    count: u32,
    nested: bool,
    end: u32,
    param: bool,
}

struct Rs {
    m: Module,
    diags: Vec<Diag>,
    func_ix: HashMap<Rc<str>, u32>,
    class_ix: HashMap<Rc<str>, u32>,
    global_ix: HashMap<Rc<str>, u32>,
    builtin_ix: HashMap<Rc<str>, u32>,
    lib_ix: HashMap<Rc<str>, u32>,
    stack: Vec<FnCtx>,
    in_lib: bool,
}

/// Names that only matter to type annotations.
const TYPING: [&str; 6] = ["typing", "__future__", "dataclasses", "abc", "enum", "collections.abc"];

pub fn build(src: &str) -> (Module, Vec<Diag>) {
    let ids = Cell::new(0);
    let (body, diags) = parse(src, 0, &ids);
    let bad = diags.iter().any(|d| d.sev == Sev::Error);
    let main = Rc::new(Func {
        id: u32::MAX,
        name: "<module>".into(),
        params: vec![],
        ret: None,
        body: body.clone(),
        decorators: vec![],
        span: Span::default(),
        doc: None,
        is_lambda: false,
        has_yield: Cell::new(false),
        scope: Default::default(),
    });
    let mut r = Rs {
        m: Module {
            body,
            main: main.clone(),
            funcs: vec![],
            classes: vec![],
            aliases: HashMap::new(),
            builtins: vec![],
            lib: vec![],
            globals: vec![],
            shared: vec![],
            imports: HashMap::new(),
            from_imports: HashMap::new(),
            user_len: src.len() as u32 + 1,
        },
        diags,
        func_ix: HashMap::new(),
        class_ix: HashMap::new(),
        global_ix: HashMap::new(),
        builtin_ix: HashMap::new(),
        lib_ix: HashMap::new(),
        stack: vec![],
        in_lib: false,
    };
    if bad {
        return (r.m, r.diags);
    }
    // Library code first, so user definitions of the same name win.
    let mut mods: Vec<Rc<str>> = vec!["builtins".into()];
    collect_imports(&main.body, &mut r.m, &mut mods, &mut r.diags);
    let mut base = r.m.user_len;
    let mut i = 0;
    while i < mods.len() {
        let m = mods[i].clone();
        i += 1;
        for dep in prelude::deps(&m) {
            if !mods.iter().any(|x| &**x == *dep) {
                mods.push((*dep).into());
            }
        }
        let text = prelude::source(&m);
        if text.is_empty() {
            continue;
        }
        let (b, d) = parse(text, base, &ids);
        debug_assert!(d.is_empty(), "{m}: {d:?}");
        base += text.len() as u32 + 1;
        for s in &b {
            match &s.k {
                SK::Def(f, _) => {
                    let n: Rc<str> = f.name.replacen("__", ".", 1).into();
                    let n = if f.name.starts_with('_') { f.name.clone() } else { n };
                    r.func_ix.insert(n, r.m.funcs.len() as u32);
                    r.m.funcs.push(f.clone());
                }
                SK::Class(c) => {
                    r.class_ix.insert(c.name.replacen("__", ".", 1).into(), r.m.classes.len() as u32);
                    r.m.classes.push(c.clone());
                }
                _ => {}
            }
        }
    }
    let lib_funcs = r.m.funcs.len();
    let lib_classes = r.m.classes.len();
    // Every name bound at the top level.
    let mut info = HashMap::new();
    let mut order = vec![];
    for s in &main.body {
        binds(std::slice::from_ref(s), false, &mut info, &mut order, &mut HashSet::new(), &mut HashSet::new());
    }
    for s in &main.body {
        match &s.k {
            SK::Def(f, _) => {
                if let Some(i) = r.func_ix.get(&f.name).filter(|i| **i as usize >= lib_funcs).copied() {
                    let old = r.m.funcs[i as usize].span;
                    r.diags.push(
                        Diag::warn("W201", old, format!("`{}` is defined again later, so this version never runs", f.name)),
                    );
                }
                if info.get(&f.name).map_or(0, |b| b.count) > 1 && !all_defs(&main.body, &f.name) {
                    r.diags.push(
                        Diag::err("E202", f.span, format!("`{}` is both a function and a variable", f.name))
                            .hint("rename one of them"),
                    );
                }
                r.func_ix.insert(f.name.clone(), r.m.funcs.len() as u32);
                r.m.funcs.push(f.clone());
            }
            SK::Class(c) => {
                r.class_ix.insert(c.name.clone(), r.m.classes.len() as u32);
                r.m.classes.push(c.clone());
            }
            SK::TypeAlias(n, e) => {
                r.m.aliases.insert(n.clone(), e.clone());
            }
            SK::Assign(t, v) if t.len() == 1 => {
                if let EK::Name(n, _) = &t[0].k {
                    if looks_like_type(v, &r) {
                        r.m.aliases.insert(n.clone(), v.clone());
                    }
                }
            }
            _ => {}
        }
    }
    for n in order {
        if r.func_ix.get(&n).is_some_and(|i| *i as usize >= lib_funcs)
            || r.class_ix.get(&n).is_some_and(|i| *i as usize >= lib_classes)
            || r.m.aliases.contains_key(&n)
        {
            continue;
        }
        r.global_ix.insert(n.clone(), r.m.globals.len() as u32);
        r.m.globals.push(n);
        r.m.shared.push(false);
    }
    r.func(&main, true);
    let fs = r.m.funcs.clone();
    for (i, f) in fs.iter().enumerate() {
        r.in_lib = i < lib_funcs;
        r.func(f, false);
    }
    for (i, c) in r.m.classes.clone().iter().enumerate() {
        r.in_lib = i < lib_classes;
        r.class(c);
    }
    r.diags.sort_by_key(|d| d.span.s);
    (r.m, r.diags)
}

fn all_defs(body: &[Stmt], n: &str) -> bool {
    let mut c = 0;
    let mut info = HashMap::new();
    for s in body {
        if let SK::Def(f, _) = &s.k {
            c += (&*f.name == n) as u32;
        }
        binds(std::slice::from_ref(s), false, &mut info, &mut vec![], &mut HashSet::new(), &mut HashSet::new());
    }
    info.get(n).map_or(0, |b| b.count) == c
}

fn looks_like_type(e: &Expr, r: &Rs) -> bool {
    match &e.k {
        EK::Bin(Op::BitOr, a, b) => looks_like_type(a, r) && (looks_like_type(b, r) || matches!(b.k, EK::None)),
        EK::Index(b, _) => matches!(&b.k, EK::Name(n, _) if matches!(&**n,
            "list" | "dict" | "set" | "tuple" | "List" | "Dict" | "Set" | "Tuple" | "Union" | "Optional" | "Callable")),
        EK::Name(n, _) => {
            r.class_ix.contains_key(n) || matches!(&**n, "int" | "str" | "float" | "bool" | "list" | "dict" | "set" | "tuple")
        }
        _ => false,
    }
}

fn collect_imports(body: &[Stmt], m: &mut Module, mods: &mut Vec<Rc<str>>, diags: &mut Vec<Diag>) {
    for s in body {
        match &s.k {
            SK::Import(v) => {
                for (md, alias) in v {
                    if !prelude::known_module(md) && !TYPING.contains(&&**md) {
                        diags.push(unknown_module(md, s.span));
                    }
                    let alias: Rc<str> = if md == alias { alias.split('.').next().unwrap().into() } else { alias.clone() };
                    let target: Rc<str> =
                        if md.contains('.') && alias.as_ref() == md.split('.').next().unwrap() { alias.clone() } else { md.clone() };
                    m.imports.insert(alias, target);
                    mods.push(md.clone());
                }
            }
            SK::From(md, v) => {
                if !prelude::known_module(md) && !TYPING.contains(&&**md) {
                    diags.push(unknown_module(md, s.span));
                    continue;
                }
                mods.push(md.clone());
                for (n, a) in v {
                    if &**n == "*" {
                        for x in prelude::names(md) {
                            m.from_imports.insert(x.as_str().into(), (md.clone(), x.as_str().into()));
                        }
                    } else {
                        let full = format!("{md}.{n}");
                        if !TYPING.contains(&&**md) && !prelude::known(&full) && !prelude::known_module(&full) {
                            diags.push(no_member(md, n, s.span));
                        }
                        if prelude::known_module(&full) {
                            m.imports.insert(a.clone(), full.into());
                        }
                        m.from_imports.insert(a.clone(), (md.clone(), n.clone()));
                    }
                }
            }
            SK::Def(f, _) => collect_imports(&f.body, m, mods, diags),
            SK::Class(c) => c.methods.iter().for_each(|f| collect_imports(&f.body, m, mods, diags)),
            SK::If(_, a, b) | SK::While(_, a, b) | SK::For(_, _, a, b) => {
                collect_imports(a, m, mods, diags);
                collect_imports(b, m, mods, diags);
            }
            SK::Try(a, h, b, c) => {
                for x in [a, b, c] {
                    collect_imports(x, m, mods, diags);
                }
                h.iter().for_each(|h| collect_imports(&h.body, m, mods, diags));
            }
            _ => {}
        }
    }
}

fn unknown_module(m: &str, s: Span) -> Diag {
    let have = prelude::MODULES.iter().map(|x| x.0).filter(|x| *x != "builtins").collect::<Vec<_>>().join(", ");
    Diag::err("E203", s, format!("no module named `{m}`")).hint(format!("available: {have}"))
}
fn no_member(m: &str, n: &str, s: Span) -> Diag {
    let names = prelude::names(m);
    let d = Diag::err("E204", s, format!("`{m}` has no `{n}`"));
    match closest(n, names.iter().map(|x| x.as_str())) {
        Some(c) if !c.eq_ignore_ascii_case(n) => d.hint(format!("did you mean `{c}`?")),
        _ => d.hint(format!("it has: {}", names.join(", "))),
    }
}

/// Closest spelling within a small edit distance.
pub fn closest<'a>(n: &str, it: impl Iterator<Item = &'a str>) -> Option<String> {
    let mut best = (usize::MAX, None);
    for c in it {
        let d = distance(n, c);
        if d < best.0 {
            best = (d, Some(c.to_string()));
        }
    }
    if best.0 <= 1 + n.len() / 4 && best.0 < n.len() {
        best.1
    } else {
        None
    }
}
fn distance(a: &str, b: &str) -> usize {
    let b: Vec<char> = b.chars().collect();
    let mut row: Vec<usize> = (0..=b.len()).collect();
    let mut prev_row: Vec<usize>;
    let mut pa = '\0';
    let mut pp: Vec<usize> = row.clone();
    for (i, ca) in a.chars().enumerate() {
        prev_row = row.clone();
        row[0] = i + 1;
        for (j, cb) in b.iter().enumerate() {
            let sub = prev_row[j] + (ca != *cb) as usize;
            row[j + 1] = sub.min(prev_row[j + 1] + 1).min(row[j] + 1);
            if i > 0 && j > 0 && ca == b[j - 1] && pa == *cb {
                row[j + 1] = row[j + 1].min(pp[j - 1] + 1);
            }
        }
        pp = prev_row;
        pa = ca;
    }
    row[b.len()]
}

type Info = HashMap<Rc<str>, Bind>;

fn bind(e: &Expr, nested: bool, info: &mut Info, order: &mut Vec<Rc<str>>) {
    match &e.k {
        EK::Name(n, _) => bind_name(n, e.span.e, nested, info, order),
        EK::Tuple(v) | EK::List(v) => v.iter().for_each(|x| bind(x, nested, info, order)),
        EK::Star(x) => bind(x, nested, info, order),
        _ => {}
    }
}
fn bind_name(n: &Rc<str>, end: u32, nested: bool, info: &mut Info, order: &mut Vec<Rc<str>>) {
    let b = info.entry(n.clone()).or_insert_with(|| {
        order.push(n.clone());
        Bind::default()
    });
    b.count += 1;
    b.nested |= nested;
    b.end = b.end.max(end);
}

/// Names assigned by a function body, not looking inside nested functions.
fn binds(
    body: &[Stmt],
    nested: bool,
    info: &mut Info,
    order: &mut Vec<Rc<str>>,
    glob: &mut HashSet<Rc<str>>,
    nonl: &mut HashSet<Rc<str>>,
) {
    for s in body {
        let end = s.span.e;
        walk_exprs(s, &mut |e| {
            if let EK::Walrus(t, _) = &e.k {
                bind(t, nested, info, order)
            }
        });
        match &s.k {
            SK::Assign(ts, _) => {
                for t in ts {
                    if let EK::Name(n, _) = &t.k {
                        bind_name(n, end, nested, info, order)
                    } else {
                        bind(t, nested, info, order)
                    }
                }
            }
            SK::Aug(t, _, _) => bind(t, true, info, order),
            SK::Ann(t, _, v) => {
                if v.is_some() {
                    bind(t, nested, info, order)
                } else if let EK::Name(n, _) = &t.k {
                    info.entry(n.clone()).or_insert_with(|| {
                        order.push(n.clone());
                        Bind::default()
                    });
                }
            }
            SK::If(_, a, b) => {
                binds(a, true, info, order, glob, nonl);
                binds(b, true, info, order, glob, nonl);
            }
            SK::While(_, a, b) => {
                binds(a, true, info, order, glob, nonl);
                binds(b, true, info, order, glob, nonl);
            }
            SK::For(t, _, a, b) => {
                bind(t, true, info, order);
                binds(a, true, info, order, glob, nonl);
                binds(b, true, info, order, glob, nonl);
            }
            SK::Def(f, _) => bind_name(&f.name, end, true, info, order),
            SK::Class(c) => bind_name(&c.name, end, true, info, order),
            SK::Try(a, hs, b, c) => {
                for x in [a, b, c] {
                    binds(x, true, info, order, glob, nonl);
                }
                for h in hs {
                    if let Some(n) = &h.name {
                        bind(n, true, info, order)
                    }
                    binds(&h.body, true, info, order, glob, nonl);
                }
            }
            SK::With(items, b) => {
                for (_, t) in items {
                    if let Some(t) = t {
                        bind(t, true, info, order)
                    }
                }
                binds(b, true, info, order, glob, nonl);
            }
            SK::Match(_, cs) => {
                for c in cs {
                    pat_binds(&c.pat, &mut |e| bind(e, true, info, order));
                    binds(&c.body, true, info, order, glob, nonl);
                }
            }
            SK::Global(v) => glob.extend(v.iter().cloned()),
            SK::Nonlocal(v) => nonl.extend(v.iter().cloned()),
            _ => {}
        }
    }
}

pub fn pat_binds(p: &Pat, f: &mut dyn FnMut(&Expr)) {
    match p {
        Pat::Bind(e) | Pat::Star(Some(e)) => f(e),
        Pat::Seq(v, _) | Pat::Or(v) => v.iter().for_each(|p| pat_binds(p, f)),
        Pat::Class(_, a, b) => {
            a.iter().for_each(|p| pat_binds(p, f));
            b.iter().for_each(|p| pat_binds(&p.1, f));
        }
        Pat::Map(v) => v.iter().for_each(|p| pat_binds(&p.1, f)),
        Pat::As(p, e) => {
            pat_binds(p, f);
            f(e)
        }
        _ => {}
    }
}

/// Visit the expressions belonging directly to a statement (not its nested blocks).
pub fn walk_exprs(s: &Stmt, f: &mut dyn FnMut(&Expr)) {
    match &s.k {
        SK::Expr(e) => walk(e, f),
        SK::Assign(t, v) => {
            t.iter().for_each(|e| walk(e, f));
            walk(v, f)
        }
        SK::Aug(t, _, v) => {
            walk(t, f);
            walk(v, f)
        }
        SK::Ann(t, _, v) => {
            walk(t, f);
            v.iter().for_each(|e| walk(e, f))
        }
        SK::If(c, ..) | SK::While(c, ..) => walk(c, f),
        SK::For(t, i, ..) => {
            walk(t, f);
            walk(i, f)
        }
        SK::Return(Some(e)) | SK::Raise(Some(e)) => walk(e, f),
        SK::Assert(a, b) => {
            walk(a, f);
            b.iter().for_each(|e| walk(e, f))
        }
        SK::With(v, _) => v.iter().for_each(|(e, _)| walk(e, f)),
        SK::Match(e, cs) => {
            walk(e, f);
            cs.iter().for_each(|c| c.guard.iter().for_each(|g| walk(g, f)))
        }
        SK::Del(v) => v.iter().for_each(|e| walk(e, f)),
        SK::Try(_, hs, ..) => hs.iter().for_each(|h| h.types.iter().for_each(|e| walk(e, f))),
        _ => {}
    }
}
/// Pre-order walk of an expression, not entering lambdas.
pub fn walk(e: &Expr, f: &mut dyn FnMut(&Expr)) {
    f(e);
    match &e.k {
        EK::FStr(ps) => walk_f(ps, f),
        EK::Bin(_, a, b) | EK::Index(a, b) | EK::Walrus(a, b) => {
            walk(a, f);
            walk(b, f)
        }
        EK::Un(_, a) | EK::Attr(a, _) | EK::Star(a) => walk(a, f),
        EK::And(v) | EK::Or(v) | EK::List(v) | EK::Tuple(v) | EK::Set(v) => v.iter().for_each(|x| walk(x, f)),
        EK::Cmp(a, v) => {
            walk(a, f);
            v.iter().for_each(|x| walk(&x.1, f))
        }
        EK::Call(c, a, k) => {
            walk(c, f);
            a.iter().for_each(|x| walk(x, f));
            k.iter().for_each(|x| walk(&x.1, f))
        }
        EK::Slice(a, x, y, z) => {
            walk(a, f);
            [x, y, z].iter().for_each(|o| o.iter().for_each(|e| walk(e, f)))
        }
        EK::Dict(v) => v.iter().for_each(|(k, v)| {
            k.iter().for_each(|k| walk(k, f));
            walk(v, f)
        }),
        EK::Comp(_, a, b, fs) => {
            for c in fs {
                walk(&c.iter, f);
                walk(&c.target, f);
                c.ifs.iter().for_each(|x| walk(x, f));
            }
            walk(a, f);
            b.iter().for_each(|x| walk(x, f));
        }
        EK::IfExp(a, b, c) => {
            walk(a, f);
            walk(b, f);
            walk(c, f)
        }
        _ => {}
    }
}
fn walk_f(ps: &[FPart], f: &mut dyn FnMut(&Expr)) {
    for p in ps {
        if let FPart::Val(e, _, s, _) = p {
            walk(e, f);
            if let Some(s) = s {
                walk_f(s, f)
            }
        }
    }
}

impl Rs {
    fn intern_builtin(&mut self, n: &str) -> u32 {
        if let Some(i) = self.builtin_ix.get(n) {
            return *i;
        }
        let i = self.m.builtins.len() as u32;
        self.m.builtins.push(n.into());
        self.builtin_ix.insert(n.into(), i);
        i
    }

    fn func(&mut self, f: &Rc<Func>, is_main: bool) {
        let mut info = Info::new();
        let mut order = vec![];
        let (mut globals, mut nonlocals) = (HashSet::new(), HashSet::new());
        let mut top = HashMap::new();
        let mut scope = Scope::default();
        for p in &f.params {
            info.insert(p.name.clone(), Bind { param: true, ..Default::default() });
            p.res.set(Res::Local(scope.locals.len() as u32));
            top.insert(p.name.clone(), scope.locals.len() as u32);
            scope.locals.push(p.name.clone());
        }
        if !is_main {
            binds(&f.body, false, &mut info, &mut order, &mut globals, &mut nonlocals);
            for n in order {
                if !globals.contains(&n) && !nonlocals.contains(&n) && !top.contains_key(&n) {
                    top.insert(n.clone(), scope.locals.len() as u32);
                    scope.locals.push(n);
                }
            }
        }
        for g in &globals {
            if !self.global_ix.contains_key(g) {
                self.global_ix.insert(g.clone(), self.m.globals.len() as u32);
                self.m.globals.push(g.clone());
                self.m.shared.push(true);
            }
        }
        for n in &nonlocals {
            match self.stack.iter_mut().rev().find_map(|c| c.blocks[0].get(n).copied().map(|i| (i, c))) {
                Some((i, c)) => {
                    c.mutated.insert(i);
                }
                None => self.diags.push(Diag::err("E208", f.span, format!("no enclosing variable `{n}` for `nonlocal`"))),
            }
        }
        // Defaults and decorators belong to the enclosing scope.
        for p in &f.params {
            if let Some(d) = &p.default {
                self.expr(d);
            }
        }
        for d in &f.decorators {
            self.decorator(d);
        }
        self.stack.push(FnCtx {
            func: f.clone(),
            blocks: vec![top],
            scope,
            globals,
            nonlocals,
            info,
            captured: HashSet::new(),
            mutated: HashSet::new(),
            frees: HashMap::new(),
            is_main,
        });
        self.body(&f.body);
        let mut c = self.stack.pop().unwrap();
        c.scope.boxed = (0..c.scope.locals.len() as u32)
            .map(|i| c.captured.contains(&i) && !Self::stable(&c, i, u32::MAX))
            .collect();
        *f.scope.borrow_mut() = c.scope;
        if self.stack.is_empty() || self.stack[0].is_main && self.stack.len() == 1 {
            fill_free_boxed(f);
        }
    }

    /// A captured variable that is set once, before any closure sees it, can be copied.
    fn stable(c: &FnCtx, slot: u32, _at: u32) -> bool {
        let n = &c.scope.locals[slot as usize];
        if c.mutated.contains(&slot) {
            return false;
        }
        match c.info.get(n) {
            Some(b) if c.blocks[0].get(n) == Some(&slot) => {
                let first_def = first_closure(&c.func.body).unwrap_or(u32::MAX);
                (b.param && b.count == 0) || (!b.param && b.count == 1 && !b.nested && b.end <= first_def)
            }
            _ => false,
        }
    }

    fn decorator(&mut self, d: &Expr) {
        let (n, args): (&Expr, &[Expr]) = match &d.k {
            EK::Call(f, a, _) => (f, a),
            _ => (d, &[]),
        };
        let nm = match &n.k {
            EK::Name(n, _) => n.to_string(),
            EK::Attr(_, n) => n.to_string(),
            _ => String::new(),
        };
        let ok = ["staticmethod", "classmethod", "property", "cache", "lru_cache", "dataclass", "abstractmethod", "total_ordering", "override", "setter", "wraps", "unique"];
        if !ok.contains(&&*nm) {
            self.diags.push(
                Diag::err("E205", d.span, format!("decorator `@{nm}` is not supported"))
                    .hint(format!("supported: {}", ok[..8].join(", "))),
            );
        }
        args.iter().for_each(|a| self.expr(a));
    }

    fn class(&mut self, c: &Rc<Class>) {
        for d in &c.decorators {
            self.decorator(d);
        }
        for b in &c.bases {
            if let EK::Name(n, _) = &b.k {
                if matches!(&**n, "ABC" | "Enum" | "IntEnum" | "StrEnum" | "Protocol" | "NamedTuple" | "object" | "Exception" | "TypedDict") {
                    continue;
                }
            }
            if matches!(&b.k, EK::Attr(..)) {
                continue;
            }
            self.expr(b);
        }
        for f in &c.fields {
            if let Some(d) = &f.default {
                self.expr(d);
            }
        }
        for f in &c.methods {
            self.func(f, false);
        }
    }

    fn lookup(&mut self, n: &Rc<str>, span: Span) -> Res {
        let depth = self.stack.len();
        if depth > 0 {
            if let Some(r) = self.lookup_fn(depth - 1, n) {
                return r;
            }
        }
        self.global(n, span)
    }

    fn lookup_fn(&mut self, d: usize, n: &Rc<str>) -> Option<Res> {
        let c = &self.stack[d];
        if c.globals.contains(n) {
            return None;
        }
        if !c.nonlocals.contains(n) || c.blocks.len() > 1 {
            for b in c.blocks.iter().rev() {
                if let Some(i) = b.get(n) {
                    return Some(Res::Local(*i));
                }
            }
        }
        if let Some(i) = c.frees.get(n) {
            return Some(Res::Free(*i));
        }
        if d == 0 {
            return None;
        }
        let outer = self.lookup_fn(d - 1, n)?;
        if let Res::Local(i) = outer {
            self.stack[d - 1].captured.insert(i);
        }
        let c = &mut self.stack[d];
        let i = c.scope.captures.len() as u32;
        c.scope.captures.push(outer);
        c.scope.free_names.push(n.clone());
        c.frees.insert(n.clone(), i);
        Some(Res::Free(i))
    }

    fn global(&mut self, n: &Rc<str>, span: Span) -> Res {
        if !self.in_lib {
            if let Some(i) = self.global_ix.get(n) {
                if !(self.stack.len() == 1 && self.stack[0].is_main) {
                    self.m.shared[*i as usize] = true;
                }
                return Res::Global(*i);
            }
        }
        if let Some(i) = self.func_ix.get(n) {
            return Res::Func(*i);
        }
        if let Some(i) = self.class_ix.get(n) {
            return Res::Class(*i);
        }
        let mut full = n.to_string();
        if self.in_lib {
            full = n.replacen("__", ".", 1);
        } else {
            if let Some((m, x)) = self.m.from_imports.get(n) {
                full = if TYPING.contains(&&**m) { x.to_string() } else { format!("{m}.{x}") };
            }
        }
        if let Some(i) = self.func_ix.get(&*full) {
            return Res::Func(*i);
        }
        if let Some(i) = self.class_ix.get(&*full) {
            return Res::Class(*i);
        }
        if prelude::known(&full) || prelude::TYPE_NAMES.contains(&&*full) {
            return Res::Builtin(self.intern_builtin(&full));
        }
        if self.m.aliases.contains_key(n) {
            return Res::Builtin(self.intern_builtin("object"));
        }
        let mut d = Diag::err("E200", span, format!("`{n}` is not defined"));
        if let Some(m) = prelude::MODULES.iter().find(|(m, ..)| *m == &**n) {
            let at = Span { s: 0, e: 0 };
            d = Diag::err("E206", span, format!("`{}` is used but never imported", m.0)).edit(at, format!("import {}\n", m.0));
        } else if let Some(m) = prelude::home(n) {
            let at = Span { s: 0, e: 0 };
            d = Diag::err("E206", span, format!("`{n}` is used but never imported"))
                .edit(at, format!("from {m} import {n}\n"));
        } else {
            let mut names: Vec<String> = self.m.globals.iter().map(|x| x.to_string()).collect();
            for c in &self.stack {
                names.extend(c.scope.locals.iter().map(|x| x.to_string()));
            }
            names.extend(self.func_ix.keys().chain(self.class_ix.keys()).map(|x| x.to_string()));
            names.extend(prelude::BUILTINS.iter().map(|x| x.to_string()));
            names.sort();
            if let Some(c) = closest(n, names.iter().map(|x| x.as_str())) {
                d = d.hint(format!("did you mean `{c}`?")).edit(span, c);
            }
        }
        if !self.in_lib {
            self.diags.push(d);
        }
        Res::Unresolved
    }

    fn body(&mut self, b: &[Stmt]) {
        for s in b {
            self.stmt(s)
        }
    }

    fn stmt(&mut self, s: &Stmt) {
        match &s.k {
            SK::Expr(e) => self.expr(e),
            SK::Assign(ts, v) => {
                self.expr(v);
                ts.iter().for_each(|t| self.expr_t(t));
            }
            SK::Aug(t, _, v) => {
                self.expr(v);
                self.expr_t(t)
            }
            SK::Ann(t, _, v) => {
                v.iter().for_each(|v| self.expr(v));
                self.expr_t(t)
            }
            SK::If(c, a, b) | SK::While(c, a, b) => {
                self.expr(c);
                self.body(a);
                self.body(b)
            }
            SK::For(t, i, a, b) => {
                self.expr(i);
                self.expr_t(t);
                self.body(a);
                self.body(b)
            }
            SK::Def(f, n) => {
                let top = self.stack.len() == 1 && self.stack[0].is_main;
                if top && self.m.funcs.iter().any(|g| g.id == f.id) {
                    return; // handled as a top-level function
                }
                self.expr_t(n);
                self.func(f, false);
            }
            SK::Class(c) => {
                if !self.m.classes.iter().any(|x| x.id == c.id) {
                    self.diags.push(
                        Diag::err("E207", c.span, "classes must be defined at the top level").hint("move it out of the function"),
                    );
                }
            }
            SK::Return(v) | SK::Raise(v) => v.iter().for_each(|v| self.expr(v)),
            SK::Try(a, hs, b, c) => {
                self.body(a);
                for h in hs {
                    h.types.iter().for_each(|t| self.expr(t));
                    h.name.iter().for_each(|n| self.expr_t(n));
                    self.body(&h.body);
                }
                self.body(b);
                self.body(c);
            }
            SK::With(v, b) => {
                for (e, t) in v {
                    self.expr(e);
                    t.iter().for_each(|t| self.expr_t(t));
                }
                self.body(b)
            }
            SK::Assert(a, b) => {
                self.expr(a);
                b.iter().for_each(|b| self.expr(b))
            }
            SK::Match(e, cs) => {
                self.expr(e);
                for c in cs {
                    self.pat(&c.pat);
                    c.guard.iter().for_each(|g| self.expr(g));
                    self.body(&c.body);
                }
            }
            SK::Del(v) => v.iter().for_each(|e| self.expr_t(e)),
            SK::TypeAlias(..) | SK::Pass | SK::Break | SK::Continue | SK::Global(_) | SK::Nonlocal(_) | SK::Import(_) | SK::From(..) => {}
        }
    }

    fn pat(&mut self, p: &Pat) {
        match p {
            Pat::Bind(e) | Pat::Star(Some(e)) => self.expr_t(e),
            Pat::Lit(e) | Pat::Value(e) => self.expr(e),
            Pat::Seq(v, _) | Pat::Or(v) => v.iter().for_each(|p| self.pat(p)),
            Pat::Class(c, a, b) => {
                self.expr(c);
                a.iter().for_each(|p| self.pat(p));
                b.iter().for_each(|p| self.pat(&p.1));
            }
            Pat::Map(v) => {
                for (k, p) in v {
                    self.expr(k);
                    self.pat(p)
                }
            }
            Pat::As(p, e) => {
                self.pat(p);
                self.expr_t(e)
            }
            Pat::Wild | Pat::Star(None) => {}
        }
    }

    /// Assignment target.
    fn expr_t(&mut self, e: &Expr) {
        match &e.k {
            EK::Name(n, r) => {
                let v = self.lookup(n, e.span);
                if matches!(v, Res::Builtin(_)) && self.m.aliases.contains_key(n) {
                    return;
                }
                r.set(v)
            }
            EK::Tuple(v) | EK::List(v) => v.iter().for_each(|x| self.expr_t(x)),
            EK::Star(x) => self.expr_t(x),
            _ => self.expr(e),
        }
    }

    fn expr(&mut self, e: &Expr) {
        match &e.k {
            EK::Name(n, r) => {
                let v = self.lookup(n, e.span);
                r.set(v)
            }
            EK::Attr(..) if self.library_path(e) => {}
            EK::Attr(a, _) => self.expr(a),
            EK::FStr(ps) => self.fparts(ps),
            EK::Bin(_, a, b) | EK::Index(a, b) => {
                self.expr(a);
                self.expr(b)
            }
            EK::Walrus(t, v) => {
                self.expr(v);
                self.expr_t(t)
            }
            EK::Un(_, a) | EK::Star(a) => self.expr(a),
            EK::And(v) | EK::Or(v) | EK::List(v) | EK::Tuple(v) | EK::Set(v) => v.iter().for_each(|x| self.expr(x)),
            EK::Cmp(a, v) => {
                self.expr(a);
                v.iter().for_each(|x| self.expr(&x.1))
            }
            EK::Call(c, a, k) => {
                self.expr(c);
                // the first argument of these is a type or a name, not a value
                a.iter().for_each(|x| self.expr(x));
                k.iter().for_each(|x| self.expr(&x.1))
            }
            EK::Slice(a, x, y, z) => {
                self.expr(a);
                [x, y, z].iter().for_each(|o| o.iter().for_each(|e| self.expr(e)))
            }
            EK::Dict(v) => v.iter().for_each(|(k, v)| {
                k.iter().for_each(|k| self.expr(k));
                self.expr(v)
            }),
            EK::Comp(_, a, b, fs) => {
                self.expr(&fs[0].iter);
                let mut block = HashMap::new();
                for f in fs {
                    let mut order = vec![];
                    bind(&f.target, true, &mut Info::new(), &mut order);
                    let c = self.stack.last_mut().unwrap();
                    for n in order {
                        block.insert(n.clone(), c.scope.locals.len() as u32);
                        c.scope.locals.push(n);
                    }
                }
                self.stack.last_mut().unwrap().blocks.push(block);
                for (i, f) in fs.iter().enumerate() {
                    if i > 0 {
                        self.expr(&f.iter);
                    }
                    self.expr_t(&f.target);
                    f.ifs.iter().for_each(|x| self.expr(x));
                }
                self.expr(a);
                b.iter().for_each(|b| self.expr(b));
                self.stack.last_mut().unwrap().blocks.pop();
            }
            EK::Lambda(f) => self.func(f, false),
            EK::IfExp(a, b, c) => {
                self.expr(a);
                self.expr(b);
                self.expr(c)
            }
            _ => {}
        }
    }

    fn fparts(&mut self, ps: &[FPart]) {
        for p in ps {
            if let FPart::Val(e, _, s, _) = p {
                self.expr(e);
                if let Some(s) = s {
                    self.fparts(s)
                }
            }
        }
    }

    /// `math.sqrt`, `os.path.join`: a dotted path into an imported module.
    fn library_path(&mut self, e: &Expr) -> bool {
        let mut parts = vec![];
        let mut x = e;
        let root = loop {
            match &x.k {
                EK::Attr(b, n) => {
                    parts.push(n.clone());
                    x = b;
                }
                EK::Name(n, r) => break (n, r),
                _ => return false,
            }
        };
        let n = root.0;
        let modname: Rc<str> = if self.in_lib {
            if !prelude::known_module(n) {
                return false;
            }
            n.clone()
        } else {
            match self.m.imports.get(n) {
                Some(m) => m.clone(),
                None => return false,
            }
        };
        if !self.stack.is_empty() && self.lookup_fn(self.stack.len() - 1, n).is_some() {
            return false;
        }
        if TYPING.contains(&&*modname) {
            let b = self.intern_builtin(&parts[0]);
            self.set_lib(root.1, &format!("typing.{}", parts[0]), 1, Res::Builtin(b));
            return parts.len() == 1;
        }
        parts.reverse();
        let mut full = modname.to_string();
        for (i, p) in parts.iter().enumerate() {
            full.push('.');
            full.push_str(p);
            let target = if let Some(f) = self.func_ix.get(&*full) {
                Res::Func(*f)
            } else if let Some(c) = self.class_ix.get(&*full) {
                Res::Class(*c)
            } else if prelude::known(&full) {
                Res::Builtin(self.intern_builtin(&full))
            } else {
                continue;
            };
            self.set_lib(root.1, &full, i + 1, target);
            return true;
        }
        self.diags.push(no_member(&modname, &parts.join("."), e.span));
        true
    }
    fn set_lib(&mut self, cell: &Cell<Res>, full: &str, dots: usize, target: Res) {
        let i = *self.lib_ix.entry(full.into()).or_insert_with(|| {
            self.m.lib.push((full.into(), dots, target));
            self.m.lib.len() as u32 - 1
        });
        cell.set(Res::Lib(i));
    }
}

/// Offset of the first nested function or lambda in a body.
fn first_closure(b: &[Stmt]) -> Option<u32> {
    let mut best: Option<u32> = None;
    let mut see = |s: u32| best = Some(best.map_or(s, |b| b.min(s)));
    for s in b {
        walk_exprs(s, &mut |e| {
            if let EK::Lambda(_) = e.k {
                see(e.span.s)
            }
        });
        match &s.k {
            SK::Def(f, _) => see(f.span.s),
            SK::If(_, a, b) | SK::While(_, a, b) | SK::For(_, _, a, b) => {
                [a, b].iter().for_each(|x| first_closure(x).into_iter().for_each(&mut see))
            }
            SK::With(_, a) => first_closure(a).into_iter().for_each(&mut see),
            SK::Match(_, c) => c.iter().for_each(|c| first_closure(&c.body).into_iter().for_each(&mut see)),
            SK::Try(a, h, b, c) => {
                [a, b, c].iter().for_each(|x| first_closure(x).into_iter().for_each(&mut see));
                h.iter().for_each(|h| first_closure(&h.body).into_iter().for_each(&mut see))
            }
            _ => {}
        }
    }
    best
}

/// Push the boxed-or-copied decision down to every closure that captures the variable.
fn fill_free_boxed(f: &Rc<Func>) {
    each_closure(&f.body, &mut |g: &Rc<Func>| {
        let outer = f.scope.borrow();
        let v = {
            let s = g.scope.borrow();
            s.captures
                .iter()
                .map(|c| match c {
                    Res::Local(i) => outer.boxed[*i as usize],
                    Res::Free(i) => outer.free_boxed.get(*i as usize).copied().unwrap_or(true),
                    _ => true,
                })
                .collect()
        };
        g.scope.borrow_mut().free_boxed = v;
        fill_free_boxed(g);
    });
}
pub fn each_closure(b: &[Stmt], f: &mut dyn FnMut(&Rc<Func>)) {
    for s in b {
        walk_exprs(s, &mut |e| {
            if let EK::Lambda(l) = &e.k {
                f(l)
            }
        });
        match &s.k {
            SK::Def(g, _) => f(g),
            SK::If(_, a, b) | SK::While(_, a, b) | SK::For(_, _, a, b) => {
                each_closure(a, f);
                each_closure(b, f)
            }
            SK::With(_, a) => each_closure(a, f),
            SK::Match(_, c) => c.iter().for_each(|c| each_closure(&c.body, f)),
            SK::Try(a, h, b, c) => {
                [a, b, c].iter().for_each(|x| each_closure(x, f));
                h.iter().for_each(|h| each_closure(&h.body, f))
            }
            _ => {}
        }
    }
}
