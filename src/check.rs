//! Type inference and lowering in one traversal.
//!
//! Every function is typed per call signature. The whole program is walked again until no type
//! changes; the walk that changes nothing also produced the code to compile. Anything outside
//! the native subset is not an error: it is noted, and the program runs in the reference engine.
use crate::ast::*;
use crate::classes::*;
use crate::ir::*;
use crate::ty::*;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

/// A lowered expression. `n` says whether a `Num` is an int (3), a float (0) or unknown (1).
#[derive(Clone, Debug)]
pub struct Val {
    pub e: E,
    pub t: Ty,
    pub n: Option<Box<E>>,
}
pub fn val(e: E, t: Ty) -> Val {
    Val { e, t, n: None }
}
pub fn bx(e: E) -> Box<E> {
    Box::new(e)
}
pub fn rt(f: &'static str, a: Vec<E>) -> E {
    E::Rt(f, a)
}

#[derive(Clone, Default, Debug)]
pub struct Env {
    /// slot -> cell holding the current value
    pub vars: Vec<Option<u32>>,
    pub narrow: HashMap<String, Ty>,
    pub dead: bool,
}

#[derive(Clone)]
pub enum Kind {
    User(Rc<Func>),
    /// A builtin, class or function wrapped up as a value.
    Wrap(Callee),
}
#[derive(Clone)]
pub enum Callee {
    /// Function instance and its closure object.
    Inst(usize, Option<E>),
    /// Nested function whose instance depends on how many arguments it gets.
    Nested(usize, Rc<Func>, E),
    Func(u32),
    Class(u32),
    Builtin(Rc<str>),
    /// Unbound method of a built-in type, e.g. `str.lower`.
    Method(Rc<str>),
    /// Bound method: receiver and name.
    Bound(Box<Val>, Rc<str>),
    Ptr(E, Rc<(Vec<Ty>, Ty)>),
    /// Could be anything.
    Unknown,
}

pub struct Inst {
    pub kind: Kind,
    pub name: String,
    key: Vec<Ty>,
    pub params: Vec<Ty>,
    pub ret: Ty,
    pub owner: Option<u32>,
    parent: Option<usize>,
    pub caps: Vec<Ty>,
    cells: HashMap<(usize, u8), Ty>,
    slots: HashMap<u32, Ty>,
    loops: HashMap<usize, Env>,
    maybe: HashSet<u32>,
    seen: bool,
    /// Something in it could not be worked out, so its result may be anything.
    hazy: bool,
    pub ir: Option<FnIr>,
    pub idx: u32,
    pub can_raise: bool,
}

impl Inst {
    pub fn is_func(&self, f: &Rc<Func>) -> bool {
        matches!(&self.kind, Kind::User(g) if g.id == f.id)
    }
}

pub struct LoopCx {
    id: u32,
    brk: Vec<Env>,
    cont: Vec<Env>,
    finals: usize,
}
#[derive(Clone)]
pub struct Final {
    body: *const Vec<Stmt>,
    /// Handlers active outside this `finally`.
    depth: u32,
}

#[derive(Default)]
pub struct Fx {
    pub inst: usize,
    pub env: Env,
    pub locals: Vec<Rep>,
    lmap: HashMap<(u32, Rep), u32>,
    flags: HashMap<u32, u32>,
    numflag: HashMap<u32, u32>,
    pub loops: Vec<LoopCx>,
    pub nloop: u32,
    pub tries: u32,
    pub finals: Vec<Final>,
    pub envl: Option<u32>,
    boxed: Vec<bool>,
    free_boxed: Vec<bool>,
    nslots: u32,
    pub nonneg: HashSet<u32>,
    pub is_main: bool,
    params: u32,
    /// Inside a `try` that expects a type error.
    pub caught: u32,
    /// Item type of the generator being checked.
    pub gen: Option<Ty>,
}

pub struct Ck<'a> {
    pub m: &'a Module,
    pub cs: &'a Classes,
    /// Iterators used up on the spot, by where they are written.
    pub eager: HashSet<usize>,
    pub movers: crate::effects::Movers,
    pub c: Cells,
    pub fields: Vec<Vec<Ty>>,
    pub statics: Vec<Vec<(Ty, u32)>>,
    pub globals: Vec<Ty>,
    pub insts: Vec<Inst>,
    by_func: HashMap<u32, Vec<usize>>,
    pub fx: Fx,
    pub diags: Vec<Diag>,
    pub unsup: Option<(Span, String)>,
    pub types: Vec<RtTy>,
    type_ix: HashMap<RtTy, u32>,
    open: bool,
    skipped: bool,
    pub nglobals: u32,
    pub memo: HashMap<usize, u32>,
    defs: HashMap<u32, Rc<HashMap<u32, Rc<Func>>>>,
    pub crt: Vec<ClassRt>,
    pub depth: u32,
    wraps: HashMap<(usize, usize), usize>,
    /// Arguments were spread in a way that cannot be counted.
    pub spread: bool,
    /// Some function used as a value has optional parameters, so counting arguments proves nothing.
    pub flex: bool,
}

pub struct Checked {
    pub prog: Option<Program>,
    pub diags: Vec<Diag>,
    /// Why the program cannot be compiled, if it cannot.
    pub slow: Option<(Span, String)>,
    /// name, signature as inferred
    pub sigs: Vec<(String, String)>,
}

pub fn check(m: &Module, cs: &Classes) -> Checked {
    let mut c = Ck {
        m,
        cs,
        c: Cells::new(cs),
        fields: vec![],
        statics: vec![],
        eager: HashSet::new(),
        movers: crate::effects::Movers::find(m),
        globals: vec![],
        insts: vec![],
        by_func: HashMap::new(),
        fx: Fx::default(),
        diags: vec![],
        unsup: None,
        types: vec![],
        type_ix: HashMap::new(),
        open: false,
        skipped: false,
        nglobals: m.globals.len() as u32,
        memo: HashMap::new(),
        defs: HashMap::new(),
        crt: vec![],
        depth: 0,
        wraps: HashMap::new(),
        spread: false,
        flex: false,
    };
    c.setup();
    c.run()
}

impl<'a> Ck<'a> {
    // ------------------------------------------------------------ driver

    fn setup(&mut self) {
        self.types = base_types();
        for i in 0..self.cs.v.len() {
            self.types.push(RtTy::Class(i as u32));
        }
        for (i, t) in self.types.iter().enumerate() {
            self.type_ix.insert(t.clone(), i as u32);
        }
        for _ in &self.m.globals {
            let t = self.c.fresh();
            self.globals.push(t);
        }
        for i in 0..self.cs.v.len() {
            let k = &self.cs.v[i];
            let mut f: Vec<Ty> = match k.base {
                Some(b) if (b as usize) < i || b >= self.cs.exc0 && i < self.cs.exc0 as usize => {
                    self.fields.get(b as usize).cloned().unwrap_or_default()
                }
                _ => vec![],
            };
            while f.len() < k.fields.len() {
                f.push(self.c.fresh());
            }
            if k.is_exc {
                self.c.unify(&f[0].clone(), &vtuple(Ty::Any));
            }
            if k.is_enum {
                self.c.unify(&f[0].clone(), &Ty::Str);
            }
            self.fields.push(f);
            let mut st = vec![];
            for _ in &k.statics {
                st.push((self.c.fresh(), self.nglobals));
                self.nglobals += 1;
            }
            self.statics.push(st);
        }
        for (i, k) in self.cs.v.iter().enumerate() {
            let Some(d) = &k.decl else { continue };
            for f in &d.fields {
                let Some(a) = &f.ann else { continue };
                let t = self.ann(a);
                let cell = match self.cs.field(i as u32, &f.name) {
                    Some(j) => self.fields[i][j].clone(),
                    None => match self.cs.static_var(i as u32, &f.name) {
                        Some((c, j)) => self.statics[c as usize][j].0.clone(),
                        None => continue,
                    },
                };
                self.pin(&cell, &t);
            }
        }
    }

    /// Give a cell its declared type.
    fn pin(&mut self, cell: &Ty, t: &Ty) {
        if !self.c.unify(cell, t) {
            let r = self.c.r(cell);
            self.c.flow(&r, t);
        }
        if !matches!(t, Ty::Var(_)) {
            self.c.mark_rigid(cell);
        }
    }

    fn run(mut self) -> Checked {
        let main = self.new_inst(Kind::User(self.m.main.clone()), "main".into(), vec![], vec![], None, None);
        let mut n = 0;
        loop {
            n += 1;
            self.c.changed = false;
            self.skipped = false;
            self.diags.clear();
            self.unsup = None;
            self.insts.iter_mut().for_each(|i| i.seen = false);
            self.memo.clear();
            self.nglobals = self.statics.iter().flatten().map(|s| s.1 + 1).max().unwrap_or(0).max(self.m.globals.len() as u32);
            self.fx = Fx::default();
            self.visit(main);
            self.forced();
            if n > 60 || self.insts.len() > 5000 {
                self.unsup(Span::default(), "its types keep changing");
                break;
            }
            if self.c.changed {
                continue;
            }
            if self.skipped && !self.open {
                self.open = true;
                continue;
            }
            // A function that never returns normally gives None.
            for i in 0..self.insts.len() {
                let r = self.insts[i].ret.clone();
                if self.insts[i].seen && !self.c.known(&r) {
                    let vague = self.insts[i].hazy
                        || matches!(self.c.r(&r), Ty::Var(_) | Ty::Bot) && matches!(&self.insts[i].kind, Kind::User(f) if returns(&f.body) && f.span.s < self.m.user_len);
                    self.c.unify(&r, if vague { &Ty::Any } else { &Ty::None });
                    self.c.changed = true;
                }
            }
            if !self.c.closed {
                self.c.close();
                self.open = true;
                continue;
            }
            if self.c.changed {
                continue;
            }
            break;
        }
        let sigs = self.signatures();
        let mut d = std::mem::take(&mut self.diags);
        d.sort_by_key(|x| (x.span.s, x.code));
        d.dedup_by(|a, b| a.span == b.span && a.code == b.code && a.msg == b.msg);
        if let Some(e) = d.iter().find(|d| d.sev == Sev::Error) {
            self.unsup.get_or_insert((e.span, e.msg.clone()));
        }
        let slow = self.unsup.take();
        let prog = if slow.is_none() { Some(self.finish(main)) } else { None };
        Checked { prog, diags: d, slow, sigs }
    }

    fn signatures(&self) -> Vec<(String, String)> {
        let mut out: Vec<(String, String)> = vec![];
        for i in &self.insts {
            let Kind::User(f) = &i.kind else { continue };
            if !i.seen || f.is_lambda || f.id == u32::MAX || f.span.s >= self.m.user_len {
                continue;
            }
            let ps: Vec<String> =
                f.params.iter().zip(&i.params).map(|(p, t)| format!("{}: {}", p.name, self.c.show(t, self.cs))).collect();
            out.push((i.name.clone(), format!("{}({}) -> {}", i.name, ps.join(", "), self.c.show(&i.ret, self.cs))));
        }
        out.sort();
        out.dedup();
        out
    }

    fn finish(&mut self, main: usize) -> Program {
        let mut order = vec![];
        for i in 0..self.insts.len() {
            if self.insts[i].seen {
                self.insts[i].idx = order.len() as u32;
                order.push(i);
            }
        }
        // Calls refer to instances; the generator wants dense numbers.
        let map: Vec<u32> = self.insts.iter().map(|i| i.idx).collect();
        let mut fns = vec![];
        for i in order {
            let mut f = self.insts[i].ir.take().unwrap();
            crate::ir::renumber(&mut f.body, &map);
            fns.push(f);
        }
        let mut classes = std::mem::take(&mut self.crt);
        for c in &mut classes {
            for f in [&mut c.eq, &mut c.hash, &mut c.lt, &mut c.str, &mut c.repr] {
                if let Some(f) = f {
                    *f = map[*f as usize];
                }
            }
        }
        Program { fns, main: map[main], types: std::mem::take(&mut self.types), classes, globals: self.nglobals as usize }
    }

    /// Methods the runtime calls by itself, and annotated functions nobody called.
    fn forced(&mut self) {
        let mut out = vec![];
        for i in 0..self.cs.v.len() {
            let k = &self.cs.v[i];
            let mut r = ClassRt {
                name: k.name.to_string(),
                parent: k.base,
                dataclass: k.dataclass,
                ordered: k.ordered,
                hashable: !k.dataclass || k.frozen,
                is_enum: k.is_enum,
                is_exc: k.is_exc,
                ..Default::default()
            };
            for (j, f) in k.fields.iter().enumerate() {
                let t = self.fields[i][j].clone();
                let id = self.tid(&t);
                let how = k.init_fields.iter().find(|x| x.name == *f).map_or(0, |x| {
                    let o = crate::classes::field_opts(&x.default);
                    o.map_or(3, |o| o.repr as u8 | (o.compare as u8) << 1)
                });
                r.fields.push((f.to_string(), id, how));
            }
            if k.opaque {
                out.push(r);
                continue;
            }
            let me = Ty::Class(i as u32);
            let force = |s: &mut Self, name: &str, args: Vec<Ty>, want: Ty| -> Option<u32> {
                let (f, k, c) = s.cs.method(i as u32, name)?;
                if k != MKind::Normal || f.params.len() != args.len() + 1 {
                    return None;
                }
                let mut a = vec![Ty::Class(c)];
                a.extend(args);
                let ix = s.instance(&f, a, Some(c))?;
                s.visit(ix);
                let got = s.c.r(&s.insts[ix].ret);
                if s.c.known(&got) && got != want {
                    s.unsup(f.span, &format!("`{name}` does not return {}", s.c.show(&want, s.cs)));
                }
                Some(ix as u32)
            };
            r.eq = force(self, "__eq__", vec![me.clone()], Ty::Bool);
            r.hash = force(self, "__hash__", vec![], Ty::Int);
            r.lt = force(self, "__lt__", vec![me.clone()], Ty::Bool);
            r.str = force(self, "__str__", vec![], Ty::Str);
            r.repr = force(self, "__repr__", vec![], Ty::Str);
            if r.eq.is_some() && !k.dataclass {
                r.hashable = r.hash.is_some();
            }
            out.push(r);
        }
        self.crt = out;
        let mut fs: Vec<(Rc<Func>, Option<u32>)> = self.m.funcs.iter().map(|f| (f.clone(), None)).collect();
        for (i, k) in self.cs.v.iter().enumerate() {
            let mut v: Vec<_> = k.methods.values().map(|x| (x.0.clone(), Some(i as u32), x.1)).collect();
            v.sort_by_key(|x| x.0.id);
            fs.extend(v.into_iter().filter(|x| x.2 != MKind::Class).map(|x| (x.0, x.1)));
        }
        for (f, own) in fs {
            if own.is_some_and(|c| self.cs.v[c as usize].opaque) {
                continue;
            }
            if f.span.s >= self.m.user_len || self.by_func.get(&f.id).is_some_and(|v| v.iter().any(|i| self.insts[*i].seen)) {
                continue;
            }
            // Only its types matter, so do not let it decide whether the program compiles.
            let (keep, n) = (self.unsup.clone(), self.diags.len());
            let mut a = vec![];
            let mut ok = true;
            let is_static = own.is_some_and(|c| self.cs.v[c as usize].methods.get(&f.name).is_some_and(|m| m.1 == MKind::Static));
            for (j, p) in f.params.iter().enumerate() {
                match (&p.ann, own) {
                    (_, Some(c)) if j == 0 && !is_static => a.push(Ty::Class(c)),
                    (Some(x), _) => {
                        let t = self.ann_at(x, x as *const Expr as usize);
                        ok &= self.c.solved(&t) || self.is_float_ann(x);
                        a.push(if p.star { vtuple(t) } else { t })
                    }
                    _ => ok = false,
                }
            }
            if ok {
                if let Some(i) = self.instance(&f, a, own) {
                    self.visit(i);
                }
            } else {
                self.diags.truncate(n);
            }
            self.unsup = keep;
        }
    }
    /// What a name means here; `cls` in a class method is the class it was called on.
    pub fn res(&self, e: &Expr) -> Option<Res> {
        match self.m.res(e) {
            Some(Res::Local(0)) => {
                let i = &self.insts[self.fx.inst];
                if let (Kind::User(f), Some(Ty::Class(c))) = (&i.kind, i.key.first()) {
                    if is_classmethod(f) {
                        return Some(Res::Class(*c));
                    }
                }
                Some(Res::Local(0))
            }
            r => r,
        }
    }
    fn forget(&mut self, n: &Expr) {
        let s = match self.res(n) {
            Some(Res::Local(s)) if !self.is_boxed(s) => s,
            Some(Res::Global(g)) if self.local_global(g) => self.fx.nslots + g,
            _ => return,
        };
        self.fx.env.vars[s as usize] = None;
        self.kill(&format!("L{s}"));
    }
    /// `float` accepts every number, and says nothing about how it is stored.
    fn number_for(&self, a: &Expr, t: &Ty) -> bool {
        let num = |t: &Ty| matches!(self.c.r(t), Ty::Int | Ty::Float | Ty::Bool | Ty::Num);
        self.is_float_ann(a) && (num(t) || matches!(self.c.r(t), Ty::Union(v) if v.iter().all(num)))
    }
    pub fn is_float_ann(&self, e: &Expr) -> bool {
        matches!(&e.k, EK::Name(n, _) if &**n == "float")
    }

    pub fn err(&mut self, code: &'static str, sp: Span, msg: impl Into<String>) {
        self.push(Diag::err(code, sp, msg));
    }
    pub fn push(&mut self, d: Diag) {
        // A complaint about a type with parts nobody knows is only a guess.
        let vague = d.msg.split(|c: char| !c.is_alphanumeric() && c != '_' && c != '?').any(|w| w == "Any" || w == "?");
        if d.sev == Sev::Error && (vague || self.fx.caught > 0) {
            self.unsup.get_or_insert((d.span, d.msg));
            let i = self.fx.inst;
            self.insts[i].hazy = true;
        } else if d.span.s < self.m.user_len {
            self.diags.push(d);
        } else {
            self.unsup.get_or_insert((d.span, d.msg));
        }
    }
    pub fn unsup(&mut self, sp: Span, why: &str) {
        self.unsup.get_or_insert((sp, why.to_string()));
    }
    /// Unsupported, with a placeholder so checking can go on.
    pub fn no(&mut self, sp: Span, why: &str) -> Val {
        self.unsup(sp, why);
        val(E::Null, Ty::Any)
    }
    pub fn show(&self, t: &Ty) -> String {
        self.c.show(t, self.cs)
    }
    /// The type of a class's objects.
    pub fn of(&mut self, c: u32, sp: Span) -> Ty {
        let k = &self.cs.v[c as usize];
        if let Some(why) = k.odd {
            let o = k.opaque;
            self.unsup(sp, why);
            if o {
                return Ty::Any;
            }
        }
        Ty::Class(c)
    }
    /// Library code that is never compiled.
    pub fn exact_only(&self, f: &Func) -> bool {
        f.span.s >= self.m.user_len
            && !f.name.split_once("__").is_some_and(|x| matches!(x.0, "bisect" | "heapq" | "itertools" | "math" | "functools" | "random" | "string" | "operator"))
            && !f.is_lambda
    }

    // ------------------------------------------------------------ instances

    fn new_inst(&mut self, kind: Kind, name: String, key: Vec<Ty>, params: Vec<Ty>, owner: Option<u32>, parent: Option<usize>) -> usize {
        let ret = self.c.fresh();
        self.insts.push(Inst {
            kind,
            name,
            key,
            params,
            ret,
            owner,
            parent,
            caps: vec![],
            cells: HashMap::new(),
            slots: HashMap::new(),
            loops: HashMap::new(),
            maybe: HashSet::new(),
            seen: false,
            hazy: false,
            ir: None,
            idx: 0,
            can_raise: true,
        });
        self.c.changed = true;
        self.insts.len() - 1
    }

    fn same_key(&self, a: &[Ty], b: &[Ty]) -> bool {
        a.len() == b.len() && a.iter().zip(b).all(|(a, b)| self.same(a, b))
    }
    fn same(&self, a: &Ty, b: &Ty) -> bool {
        match (self.c.r(a), self.c.r(b)) {
            (Ty::Fn(f), Ty::Fn(g)) => Rc::ptr_eq(&f, &g) || self.same_key(&f.0, &g.0) && self.same(&f.1, &g.1),
            (Ty::List(a, k), Ty::List(b, l)) => k == l && self.same(&a, &b),
            (Ty::Set(a, k), Ty::Set(b, l)) => k == l && self.same(&a, &b),
            (Ty::Dict(a, c, k), Ty::Dict(b, d, l)) => k == l && self.same(&a, &b) && self.same(&c, &d),
            (Ty::Tuple(a), Ty::Tuple(b)) | (Ty::Union(a), Ty::Union(b)) => self.same_key(&a, &b),
            (a, b) => a == b,
        }
    }

    /// The version of a top-level function or method for these argument types.
    pub fn instance(&mut self, f: &Rc<Func>, args: Vec<Ty>, owner: Option<u32>) -> Option<usize> {
        let args: Vec<Ty> = args.iter().map(|t| self.c.r(t)).collect();
        if let Some(v) = self.by_func.get(&f.id) {
            for i in v {
                if self.same_key(&self.insts[*i].key, &args) {
                    return Some(*i);
                }
            }
            if v.len() > 40 {
                self.unsup(f.span, "it is called with too many different types");
                return None;
            }
        }
        if !args.iter().all(|t| self.c.solved(t)) {
            if !self.open {
                self.skipped = true;
                return None;
            }
            self.open = false;
        }
        let name = match owner {
            Some(c) => format!("{}.{}", self.cs.v[c as usize].name, f.name),
            None => f.name.to_string(),
        };
        let i = self.new_inst(Kind::User(f.clone()), name, args.clone(), args, owner, None);
        self.by_func.entry(f.id).or_default().push(i);
        Some(i)
    }

    /// Persistent cell for one place in the program.
    pub fn site(&mut self, addr: usize, k: u8) -> Ty {
        let i = self.fx.inst;
        if let Some(t) = self.insts[i].cells.get(&(addr, k)) {
            return t.clone();
        }
        let t = self.c.fresh();
        self.insts[i].cells.insert((addr, k), t.clone());
        t
    }

    pub fn visit(&mut self, i: usize) {
        if self.insts[i].seen {
            return;
        }
        self.insts[i].seen = true;
        let saved = std::mem::take(&mut self.fx);
        self.fx.inst = i;
        let kind = self.insts[i].kind.clone();
        let mut body = vec![];
        let params = self.insts[i].params.clone();
        let mut pl = vec![];
        let closure = self.insts[i].parent.is_some();
        for t in &params {
            let r = self.rep(t);
            pl.push(self.local(r));
        }
        if closure {
            self.fx.envl = Some(self.local(Rep::P));
        }
        match kind {
            Kind::User(f) => self.user_body(&f, &pl, &params, &mut body),
            Kind::Wrap(c) => {
                let c = match c {
                    Callee::Bound(v, n) => {
                        let e = E::Load(bx(E::L(self.fx.envl.unwrap())), 16, Rep::P);
                        Callee::Bound(Box::new(val(e, v.t.clone())), n)
                    }
                    c => c,
                };
                let a = pl.iter().zip(&params).map(|(l, t)| val(E::L(*l), t.clone())).collect();
                let v = self.call_vals(&c, a, vec![], Span::default(), i);
                let r = self.insts[i].ret.clone();
                let e = self.coerce(v, &r, Span::default());
                body.push(St::Ret(Some(e)));
            }
        }
        let r = self.insts[i].ret.clone();
        let ret = self.rep(&r);
        let name = self.insts[i].name.clone();
        let locals = std::mem::take(&mut self.fx.locals);
        self.insts[i].ir = Some(FnIr { name, params: pl, env: self.fx.envl, locals, ret, body });
        self.fx = saved;
    }

    fn user_body(&mut self, f: &Rc<Func>, pl: &[u32], ptys: &[Ty], out: &mut Vec<St>) {
        let sc = f.scope.borrow().clone();
        let main = f.id == u32::MAX;
        self.fx.is_main = main;
        self.fx.nslots = sc.locals.len() as u32;
        self.fx.boxed = sc.boxed.clone();
        self.fx.free_boxed = sc.free_boxed.clone();
        self.fx.params = f.params.len() as u32;
        let n = sc.locals.len() + if main { self.m.globals.len() } else { 0 };
        self.fx.env.vars = vec![None; n];
        for (s, b) in sc.boxed.iter().enumerate() {
            if *b {
                let l = self.slot_box(s as u32);
                out.push(St::Let(l, E::Obj(0, vec![E::I(0)])));
            }
        }
        if main {
            self.init_statics(out);
        }
        for (j, p) in f.params.iter().enumerate() {
            let v = match pl.get(j) {
                Some(l) => val(E::L(*l), ptys[j].clone()),
                None => {
                    // Defaults travel in the closure object.
                    let k = sc.captures.len() + self.default_ix(f, j);
                    let t = self.insts[self.fx.inst].caps.get(k).cloned().unwrap_or(Ty::Bot);
                    let r = self.rep(&t);
                    val(E::Load(bx(E::L(self.fx.envl.unwrap())), 16 + 8 * k as i32, r), t)
                }
            };
            self.set_slot(j as u32, &p.name, p as *const Param as usize, v, p.span, out);
        }
        if is_classmethod(f) {
            let mut bad = false;
            crate::resolve::each_closure(&f.body, &mut |g| bad |= g.scope.borrow().captures.iter().any(|c| matches!(c, Res::Local(0))));
            if bad {
                self.unsup(f.span, "a function inside a class method uses `cls`");
            }
        }
        if f.has_yield.get() {
            self.unsup(f.span, "generators are not compiled");
            let el = self.site(&f.id as *const u32 as usize, 9);
            self.fx.gen = Some(el.clone());
            self.block(&f.body);
            let r = self.insts[self.fx.inst].ret.clone();
            let t = Ty::List(Rc::new(el), LK::Iter);
            self.c.unify(&r, &t);
            return;
        }
        let b = self.block(&f.body);
        out.extend(b);
        if !self.fx.env.dead {
            let r = self.insts[self.fx.inst].ret.clone();
            let strict = f.ret.as_ref().is_some_and(|a| {
                let w = self.ann_at(a, a as *const Expr as usize);
                self.c.known(&w) && self.c.fits(&Ty::None, &w) == Fit::No
            });
            if main {
                out.push(St::Ret(None));
                self.flow(&Ty::None, &r, f.span);
            } else if strict && returns(&f.body) {
                let d = Diag::warn("W404", f.span, format!("`{}` can reach its end without returning a value", f.name));
                self.push(d.hint("return or raise on every path"));
                out.push(St::Deopt);
            } else {
                let e = self.coerce(val(E::Null, Ty::None), &r, f.span);
                out.push(St::Ret(Some(e)));
            }
        }
        if let (Some(a), false) = (&f.ret, main) {
            let r = self.insts[self.fx.inst].ret.clone();
            let mut want = self.ann_at(a, a as *const Expr as usize);
            if self.fx.env.dead && matches!(&a.k, EK::Name(n, _) if &**n == "NoReturn") {
                want = r.clone();
            }
            let got = self.c.r(&r);
            if self.number_for(a, &got) {
            } else if self.c.known(&got) && self.c.fits(&got, &want) == Fit::No {
                let (g, w) = (self.show(&got), self.show(&want));
                self.err("E401", a.span, format!("`{}` is declared to return {w} but returns {g}", f.name));
            } else {
                // Empty containers take their type from the annotation.
                self.c.unify(&r, &want);
            }
        }
    }
    fn default_ix(&self, f: &Func, j: usize) -> usize {
        f.params[..j].iter().filter(|p| p.default.is_some()).count()
    }

    // ------------------------------------------------------------ locals

    pub fn local(&mut self, r: Rep) -> u32 {
        self.fx.locals.push(r);
        self.fx.locals.len() as u32 - 1
    }
    pub fn rep(&self, t: &Ty) -> Rep {
        match self.c.r(t) {
            Ty::Int | Ty::Bool => Rep::I,
            Ty::Float | Ty::Num => Rep::F,
            _ => Rep::P,
        }
    }
    fn slot_box(&mut self, s: u32) -> u32 {
        if let Some(l) = self.fx.lmap.get(&(s, Rep::V)) {
            return *l;
        }
        let l = self.local(Rep::P);
        self.fx.lmap.insert((s, Rep::V), l);
        l
    }
    fn cell_local(&mut self, cell: u32) -> u32 {
        let r = self.c.root(cell);
        let rep = self.rep(&Ty::Var(r));
        if let Some(l) = self.fx.lmap.get(&(r, rep)) {
            return *l;
        }
        let l = self.local(rep);
        self.fx.lmap.insert((r, rep), l);
        if self.c.r(&Ty::Var(r)) == Ty::Num {
            let f = self.local(Rep::I);
            self.fx.numflag.insert(l, f);
        }
        l
    }
    fn is_boxed(&self, s: u32) -> bool {
        self.fx.boxed.get(s as usize).copied().unwrap_or(false)
    }
    /// Type cell of a variable that closures share.
    fn slot_cell(&mut self, inst: usize, s: u32) -> Ty {
        if let Some(t) = self.insts[inst].slots.get(&s) {
            return t.clone();
        }
        let t = self.c.fresh();
        self.insts[inst].slots.insert(s, t.clone());
        t
    }

    fn set_slot(&mut self, s: u32, name: &str, addr: usize, v: Val, sp: Span, out: &mut Vec<St>) {
        let key = format!("L{s}");
        self.kill(&key);
        if self.is_boxed(s) {
            let c = self.slot_cell(self.fx.inst, s);
            let vt = self.c.r(&v.t);
            let e = self.coerce(v, &c, sp);
            let l = self.slot_box(s);
            out.push(St::Store(E::L(l), 8, e));
            if self.c.known(&vt) && !self.c.eqv(&vt, &c) {
                self.fx.env.narrow.insert(key, vt);
            }
            self.fx.env.vars[s as usize] = Some(u32::MAX);
            return;
        }
        let c = self.site(addr, 0);
        let Ty::Var(ix) = c else { unreachable!() };
        let vt = self.c.r(&v.t);
        self.flow(&vt, &c, sp);
        let l = self.cell_local(ix);
        self.fx.nonneg.remove(&l);
        let rt = self.c.r(&c);
        if rt == Ty::Num {
            let n = self.numness(&v);
            if let Some(f) = self.fx.numflag.get(&l).copied() {
                // Working out the value can set the flag, and both may read the variable being replaced.
                let (t, k) = (self.local(Rep::F), self.local(Rep::I));
                let e = self.coerce(v, &c, sp);
                out.extend([St::Let(t, e), St::Let(k, n), St::Let(l, E::L(t)), St::Let(f, E::L(k))]);
            }
        } else {
            let e = self.coerce(v, &c, sp);
            out.push(St::Let(l, e));
        }
        if self.c.known(&vt) && !self.c.eqv(&vt, &rt) && matches!(rt, Ty::Union(_) | Ty::Any) {
            self.fx.env.narrow.insert(key, vt);
        }
        self.fx.env.vars[s as usize] = Some(self.c.root(ix));
        if self.insts[self.fx.inst].maybe.contains(&s) {
            let f = self.flag(s);
            out.push(St::Let(f, E::I(1)));
        }
        let _ = name;
    }
    fn flag(&mut self, s: u32) -> u32 {
        if let Some(f) = self.fx.flags.get(&s) {
            return *f;
        }
        let f = self.local(Rep::I);
        self.fx.flags.insert(s, f);
        f
    }

    fn get_slot(&mut self, s: u32, name: &str, sp: Span) -> Val {
        let key = format!("L{s}");
        if self.is_boxed(s) {
            let c = self.slot_cell(self.fx.inst, s);
            let l = self.slot_box(s);
            return self.boxed_load(E::L(l), 8, &c, &key);
        }
        let Some(c) = self.fx.env.vars[s as usize] else {
            if !self.fx.env.dead {
                self.push(
                    Diag::err("E402", sp, format!("`{name}` is used before it is given a value")),
                );
            }
            return val(E::Null, Ty::Bot);
        };
        let l = self.cell_local(c);
        let t = self.c.r(&Ty::Var(c));
        let mut e = E::L(l);
        if self.insts[self.fx.inst].maybe.contains(&s) && self.fx.env.narrow.get(&format!("?{s}")).is_none() {
            let f = self.flag(s);
            e = E::Block(vec![St::If(E::L(f), vec![], vec![St::Deopt])], bx(E::L(l)));
            // Checked once is enough until control flow merges.
            self.fx.env.narrow.insert(format!("?{s}"), Ty::Bot);
        }
        let n = self.fx.numflag.get(&l).map(|f| bx(E::L(*f)));
        if let Some(nt) = self.fx.env.narrow.get(&key).cloned() {
            return self.unwrap(e, &nt, false);
        }
        Val { e, t, n }
    }

    /// Read a shared slot, trusting but verifying what we know about it.
    pub fn boxed_load(&mut self, base: E, off: i32, t: &Ty, key: &str) -> Val {
        let t = self.c.r(t);
        let r = self.rep(&t);
        let e = E::Load(bx(base), off, r);
        if let Some(nt) = self.fx.env.narrow.get(key).cloned() {
            if matches!(t, Ty::Union(_) | Ty::Any) {
                return self.unwrap(e, &nt, true);
            }
        }
        val(e, t)
    }

    /// Take a value of a known narrower type out of a dynamic one.
    pub fn unwrap(&mut self, e: E, t: &Ty, check: bool) -> Val {
        let t = self.c.r(t);
        let e = match &t {
            Ty::Int | Ty::Bool | Ty::Float | Ty::Num if !check && t != Ty::Num => E::Load(bx(e), 8, self.rep(&t)),
            Ty::Int => rt("dyn_int", vec![e]),
            Ty::Bool => rt("dyn_bool", vec![e]),
            Ty::Float => rt("dyn_float", vec![e]),
            Ty::Num => rt("dyn_num", vec![e]),
            Ty::Union(_) | Ty::Any | Ty::None | Ty::Var(_) | Ty::Bot => e,
            _ if check => {
                let id = self.tid(&t);
                rt("cast", vec![e, E::I(id as i64)])
            }
            _ => e,
        };
        val(e, t)
    }

    pub fn kill(&mut self, key: &str) {
        let q = format!("?{}", &key[1..]);
        self.fx.env.narrow.retain(|k, _| {
            *k != q && !(k.starts_with(key) && (k.len() == key.len() || k.as_bytes()[key.len()] == b'.'))
        });
    }

    /// Runtime id of a type.
    pub fn tid(&mut self, t: &Ty) -> u32 {
        let r = match self.c.r(t) {
            Ty::Int => return T_INT,
            Ty::Float => return T_FLOAT,
            Ty::Num => return T_NUM,
            Ty::Bool => return T_BOOL,
            Ty::Str => return T_STR,
            Ty::None | Ty::Var(_) | Ty::Bot => return T_NONE,
            Ty::Any | Ty::Union(_) => return T_DYN,
            Ty::Fn(_) => return T_FN,
            Ty::File => return T_FILE,
            Ty::Class(c) => return T_CLASS0 + c,
            Ty::List(a, k) => RtTy::List(self.tid(&a), k),
            Ty::Set(a, f) => RtTy::Set(self.tid(&a), f),
            Ty::Dict(a, b, _) => RtTy::Dict(self.tid(&a), self.tid(&b)),
            Ty::Tuple(v) => RtTy::Tuple(v.iter().map(|t| self.tid(t)).collect()),
        };
        if let Some(i) = self.type_ix.get(&r) {
            return *i;
        }
        let i = self.types.len() as u32;
        self.types.push(r.clone());
        self.type_ix.insert(r, i);
        i
    }

    // ------------------------------------------------------------ conversions

    pub fn numness(&mut self, v: &Val) -> E {
        match self.c.r(&v.t) {
            Ty::Int => E::I(3),
            Ty::Num => v.n.as_ref().map_or(E::I(1), |n| (**n).clone()),
            _ => E::I(0),
        }
    }

    pub fn flow(&mut self, from: &Ty, to: &Ty, sp: Span) -> bool {
        if self.c.flow(from, to) == Fit::No {
            let (a, b) = (self.show(from), self.show(to));
            self.err("E403", sp, format!("expected {b}, got {a}"));
            return false;
        }
        true
    }

    /// Convert a value to the representation of `to`, widening `to` if it is still open.
    pub fn coerce(&mut self, v: Val, to: &Ty, sp: Span) -> E {
        if !self.flow(&v.t.clone(), to, sp) {
            return v.e;
        }
        self.conv(v, to, sp)
    }
    pub fn conv(&mut self, v: Val, to: &Ty, sp: Span) -> E {
        let (f, t) = (self.c.r(&v.t), self.c.r(to));
        match (&f, &t) {
            (Ty::Int, Ty::Num) => match v.e {
                E::I(i) if i.abs() <= 1 << 53 => E::F(i as f64),
                e => E::I2N(bx(e)),
            },
            (Ty::Int, Ty::Union(u)) if !u.contains(&Ty::Int) && u.contains(&Ty::Float) => {
                self.unsup(sp, "it mixes ints and floats in one optional value");
                v.e
            }
            (Ty::Num, Ty::Union(_) | Ty::Any) => {
                let n = self.numness(&v);
                rt("box_num", vec![v.e, n])
            }
            (Ty::Int, Ty::Union(_) | Ty::Any) => rt("box_int", vec![v.e]),
            (Ty::Bool, Ty::Union(_) | Ty::Any) => rt("box_bool", vec![v.e]),
            (Ty::Float, Ty::Union(_) | Ty::Any) => rt("box_float", vec![v.e]),
            (Ty::Tuple(a), Ty::Union(u)) => {
                for x in u.iter() {
                    if let Ty::Tuple(b) = x {
                        if a.len() == b.len() {
                            return self.conv(v, &x.clone(), sp);
                        }
                    }
                }
                v.e
            }
            (_, Ty::Union(_) | Ty::Any) => v.e,
            (Ty::Union(_) | Ty::Any, Ty::Int | Ty::Float | Ty::Bool | Ty::Num) => self.unwrap(v.e, &t, true).e,
            (Ty::Union(u), _) if self.c.known(&t) => {
                // Only `None` can be in the way: a later use of the null pointer is caught.
                if u.len() == 2 && u.contains(&Ty::None) && t != Ty::None {
                    let o = self.c.without(&f, |x| *x == Ty::None);
                    let e = rt("not_none", vec![v.e.clone()]);
                    if self.c.eqv(&o, &t) {
                        return e;
                    }
                    if matches!((&o, &t), (Ty::List(_, LK::Tuple), Ty::Tuple(_))) {
                        return self.conv(val(e, o), to, sp);
                    }
                }
                self.unwrap(v.e, &t, true).e
            }
            (Ty::Any, _) if self.c.known(&t) && t != Ty::None => self.unwrap(v.e, &t, true).e,
            (Ty::Class(a), Ty::Class(b)) if !self.cs.is_sub(*a, *b) => self.unwrap(v.e, &t, true).e,
            (Ty::Tuple(a), Ty::Tuple(b)) if a.len() == b.len() => {
                if a.iter().zip(b.iter()).all(|(x, y)| self.same_rep(x, y)) {
                    return v.e;
                }
                let mut st = vec![];
                let l = self.temp(v.e, Rep::P, &mut st);
                let mut es = vec![];
                for (i, (x, y)) in a.iter().zip(b.iter()).enumerate() {
                    let r = self.rep(x);
                    let x = val(E::Load(bx(l.clone()), 8 + 8 * i as i32, r), x.clone());
                    es.push(self.slot(x, y, sp));
                }
                let id = self.tid(&t);
                block(st, E::Obj(id, es))
            }
            (Ty::List(a, LK::Tuple), Ty::Tuple(b)) => {
                let mut st = vec![];
                let l = self.temp(v.e, Rep::P, &mut st);
                st.push(St::If(E::CmpI(Cc::Ne, bx(E::ListLen(bx(l.clone()))), bx(E::I(b.len() as i64))), vec![St::Deopt], vec![]));
                let r = self.rep(a);
                let mut es = vec![];
                for (i, y) in b.iter().enumerate() {
                    let x = val(E::ListGetU(bx(l.clone()), bx(E::I(i as i64)), r), (**a).clone());
                    es.push(self.slot(x, y, sp));
                }
                let id = self.tid(&t);
                block(st, E::Obj(id, es))
            }
            (Ty::Tuple(a), Ty::List(b, LK::Tuple)) => {
                let mut st = vec![];
                let l = self.temp(v.e, Rep::P, &mut st);
                let mut es = vec![];
                for (i, x) in a.iter().enumerate() {
                    let r = self.rep(x);
                    es.push(val(E::Load(bx(l.clone()), 8 + 8 * i as i32, r), x.clone()));
                }
                let id = self.tid(&t);
                let e = self.build_list(es, b, id, sp);
                block(st, e)
            }
            (Ty::List(a, LK::Tuple), Ty::List(b, LK::Tuple)) if !self.same_rep(a, b) => {
                self.unsup(sp, "a tuple changes element type here");
                v.e
            }
            _ => v.e,
        }
    }
    fn same_rep(&mut self, a: &Ty, b: &Ty) -> bool {
        let (a, b) = (self.c.r(a), self.c.r(b));
        match (&a, &b) {
            (Ty::Union(_) | Ty::Any, Ty::Union(_) | Ty::Any) => true,
            (Ty::Tuple(x), Ty::Tuple(y)) => x.len() == y.len() && x.iter().zip(y.iter()).all(|(a, b)| self.same_rep(a, b)),
            (Ty::Class(_), Ty::Class(_)) => true,
            (Ty::List(..) | Ty::Dict(..) | Ty::Set(..) | Ty::Fn(_), _) => true,
            (_, Ty::Union(_) | Ty::Any) => !matches!(a, Ty::Int | Ty::Float | Ty::Bool | Ty::Num),
            (Ty::Var(_) | Ty::Bot, _) => true,
            _ => a == b,
        }
    }
    /// Convert and turn into raw slot bits.
    pub fn slot(&mut self, v: Val, t: &Ty, sp: Span) -> E {
        let e = self.coerce(v, t, sp);
        self.bits(e, t)
    }
    pub fn bits(&self, e: E, t: &Ty) -> E {
        if self.rep(t) == Rep::F {
            E::Bits(bx(e))
        } else {
            e
        }
    }
    pub fn from_bits(&self, e: E, t: &Ty) -> E {
        E::FromBits(bx(e), self.rep(t))
    }
    pub fn temp(&mut self, e: E, r: Rep, out: &mut Vec<St>) -> E {
        match e {
            E::L(_) | E::I(_) | E::F(_) | E::Null | E::S(_) => e,
            e => {
                let l = self.local(r);
                out.push(St::Let(l, e));
                E::L(l)
            }
        }
    }
    /// Evaluate once, use many times.
    pub fn hold(&mut self, v: Val, out: &mut Vec<St>) -> Val {
        // The value comes first: working it out also settles what kind of number it is.
        let r = self.rep(&v.t);
        let e = self.temp(v.e, r, out);
        let n = v.n.map(|n| match *n {
            E::L(_) | E::I(_) => n,
            e => {
                let l = self.local(Rep::I);
                out.push(St::Let(l, e));
                bx(E::L(l))
            }
        });
        Val { e, t: v.t, n }
    }
    /// Like `hold`, but copies variables too, since a plain variable could be reassigned meanwhile.
    pub fn freeze(&mut self, v: Val, out: &mut Vec<St>) -> Val {
        let r = self.rep(&v.t);
        let e = match v.e {
            E::L(x) => {
                let l = self.local(r);
                out.push(St::Let(l, E::L(x)));
                E::L(l)
            }
            e => self.temp(e, r, out),
        };
        let n = v.n.map(|n| match *n {
            E::I(_) => n,
            e => {
                let l = self.local(Rep::I);
                out.push(St::Let(l, e));
                bx(E::L(l))
            }
        });
        Val { e, t: v.t, n }
    }

    pub fn build_list(&mut self, es: Vec<Val>, el: &Ty, id: u32, sp: Span) -> E {
        let n = es.len();
        let l = self.local(Rep::P);
        let mut st = vec![St::Let(l, rt("list_new", vec![E::I(id as i64), E::I(n as i64)]))];
        for v in es {
            let e = self.slot(v, el, sp);
            st.push(St::Push(E::L(l), e));
        }
        block(st, E::L(l))
    }

    // ------------------------------------------------------------ environments

    fn join(&mut self, a: Env, b: Env) -> Env {
        if a.dead {
            return b;
        }
        if b.dead {
            return a;
        }
        let mut o = Env { vars: a.vars.clone(), ..Default::default() };
        for i in 0..a.vars.len() {
            match (a.vars[i], b.vars[i]) {
                (Some(x), Some(y)) if x != y && x != u32::MAX && y != u32::MAX => {
                    if !self.c.merge(x, y) {
                        self.unsup(Span::default(), "a variable changes type halfway");
                    }
                    o.vars[i] = Some(self.c.root(x));
                }
                (Some(x), None) | (None, Some(x)) => {
                    if x != u32::MAX && self.insts[self.fx.inst].maybe.insert(i as u32) {
                        self.c.changed = true;
                    }
                    o.vars[i] = Some(x);
                }
                _ => {}
            }
        }
        for (k, t) in &a.narrow {
            if let Some(u) = b.narrow.get(k) {
                if k.starts_with('?') {
                    o.narrow.insert(k.clone(), t.clone());
                } else if self.c.eqv(t, u) {
                    o.narrow.insert(k.clone(), t.clone());
                } else if self.c.known(t) && self.c.known(u) {
                    let j = self.c.join(t, u);
                    o.narrow.insert(k.clone(), j);
                }
            }
        }
        o
    }

    /// Environment at a loop head, given what the last walk saw at its end.
    fn enter_loop(&mut self, key: usize) -> Env {
        let entry = self.fx.env.clone();
        let head = match self.insts[self.fx.inst].loops.get(&key).cloned() {
            Some(e) => self.join(entry, e),
            None => entry,
        };
        self.fx.env = head.clone();
        self.fx.env.narrow.retain(|k, _| !k.starts_with('?'));
        head
    }
    fn end_loop(&mut self, key: usize, head: &Env, ends: Vec<Env>) {
        let mut e = Env { dead: true, ..Default::default() };
        for x in ends {
            e = self.join(e, x);
        }
        if e.dead {
            return;
        }
        // Merge now, so the variables assigned in the body share storage with the ones at the top.
        self.join(head.clone(), e.clone());
        let old = self.insts[self.fx.inst].loops.get(&key);
        let same = old.is_some_and(|o| {
            o.vars.len() == e.vars.len()
                && o.vars.iter().zip(&e.vars).all(|(a, b)| match (a, b) {
                    (Some(a), Some(b)) => a == b || *a != u32::MAX && *b != u32::MAX && self.c.root(*a) == self.c.root(*b),
                    (None, None) => true,
                    _ => false,
                })
                && o.narrow.len() == e.narrow.len()
                && o.narrow.iter().all(|(k, t)| e.narrow.get(k).is_some_and(|u| self.c.eqv(t, u)))
        });
        if !same {
            self.c.changed = true;
        }
        self.insts[self.fx.inst].loops.insert(key, e);
    }

    // ------------------------------------------------------------ narrowing

    /// Name of a variable or field path we can remember facts about.
    pub fn path(&self, e: &Expr) -> Option<String> {
        match &e.k {
            EK::Name(_, r) => Some(match r.get() {
                Res::Local(s) => format!("L{s}"),
                Res::Free(s) => format!("F{s}"),
                Res::Global(g) if self.local_global(g) => format!("L{}", self.fx.nslots + g),
                Res::Global(g) => format!("G{g}"),
                _ => return None,
            }),
            EK::Attr(a, n) => Some(format!("{}.{n}", self.path(a)?)),
            EK::Walrus(a, _) => self.path(a),
            _ => None,
        }
    }
    pub fn local_global(&self, g: u32) -> bool {
        self.fx.is_main && !self.m.shared[g as usize]
    }

    /// Current type of a path without generating code.
    fn peek(&mut self, e: &Expr) -> Option<Ty> {
        let k = self.path(e)?;
        if let Some(t) = self.fx.env.narrow.get(&k) {
            return Some(self.c.r(t));
        }
        let t = match &e.k {
            EK::Walrus(a, _) => return self.peek(a),
            EK::Name(_, r) => match r.get() {
                Res::Local(s) if self.is_boxed(s) => self.slot_cell(self.fx.inst, s),
                Res::Local(s) => Ty::Var(self.fx.env.vars[s as usize]?),
                Res::Free(k) => self.insts[self.fx.inst].caps.get(k as usize)?.clone(),
                Res::Global(g) if self.local_global(g) => Ty::Var(self.fx.env.vars[(self.fx.nslots + g) as usize]?),
                Res::Global(g) => self.globals[g as usize].clone(),
                _ => return None,
            },
            EK::Attr(a, n) => match self.peek(a)? {
                Ty::Class(c) => self.fields[c as usize][self.cs.field(c, n)?].clone(),
                _ => return None,
            },
            _ => return None,
        };
        Some(self.c.r(&t))
    }

    /// Learn from `e` being true or false.
    pub fn assume(&mut self, e: &Expr, truth: bool) {
        match &e.k {
            EK::Un(UnOp::Not, a) => self.assume(a, !truth),
            EK::And(v) if truth => v.iter().for_each(|x| self.assume(x, true)),
            EK::Or(v) if !truth => v.iter().for_each(|x| self.assume(x, false)),
            EK::Cmp(a, v) if v.len() == 1 => {
                let (op, b) = &v[0];
                let eq = matches!(op, CmpOp::Is | CmpOp::Eq);
                if !eq && !matches!(op, CmpOp::IsNot | CmpOp::Ne) {
                    return;
                }
                match b.k {
                    EK::None => self.narrow_none(a, eq == truth),
                    // `isinstance(x, int) == False`
                    EK::Bool(k) if matches!(a.k, EK::Call(..)) => self.assume(a, eq == truth && k || eq != truth && !k),
                    _ => {}
                }
            }
            EK::Call(f, a, _) if a.len() == 2 && self.m.builtin(f) == Some("isinstance") => {
                let (Some(k), Some(t)) = (self.path(&a[0]), self.peek(&a[0])) else { return };
                let Some(want) = self.type_test(&a[1]) else { return };
                let have = match &t {
                    Ty::Union(v) => v.to_vec(),
                    Ty::Any => {
                        if truth && want.len() == 1 {
                            let t = match want[0].clone() {
                                Test::Ty(t) => t,
                                Test::List => Ty::List(Rc::new(Ty::Any), LK::List),
                                Test::Dict => dict(Ty::Str, Ty::Any),
                                _ => return,
                            };
                            self.fx.env.narrow.insert(k, t);
                        }
                        return;
                    }
                    Ty::Class(c) if truth => {
                        if let [Test::Ty(Ty::Class(d))] = want[..] {
                            if self.cs.is_sub(d, *c) {
                                self.fx.env.narrow.insert(k, Ty::Class(d));
                            }
                        }
                        return;
                    }
                    _ => return,
                };
                let keep: Vec<Ty> = have.iter().filter(|x| self.tests(x, &want) == truth).cloned().collect();
                self.narrow_to(k, keep, have.len());
            }
            _ => {
                // Truthiness rules out `None`.
                if truth {
                    self.narrow_none(e, false);
                } else if let (Some(Ty::Union(v)), Some(k)) = (self.peek(e), self.path(e)) {
                    // An object without `__bool__` is always true.
                    if v.iter().all(|t| *t == Ty::None || matches!(t, Ty::Class(c) if !self.has_truth(*c))) {
                        self.fx.env.narrow.insert(k, Ty::None);
                    }
                }
            }
        }
    }
    pub fn has_truth(&self, c: u32) -> bool {
        self.descend(c).iter().any(|c| self.cs.method(*c, "__bool__").is_some() || self.cs.method(*c, "__len__").is_some())
    }
    fn narrow_none(&mut self, e: &Expr, is: bool) {
        let (Some(k), Some(t)) = (self.path(e), self.peek(e)) else { return };
        if let Ty::Union(v) = &t {
            let keep: Vec<Ty> = v.iter().filter(|x| (**x == Ty::None) == is).cloned().collect();
            self.narrow_to(k, keep, v.len());
        }
    }
    fn narrow_to(&mut self, k: String, keep: Vec<Ty>, was: usize) {
        if keep.len() == was || keep.is_empty() {
            return;
        }
        let t = if keep.len() == 1 { keep[0].clone() } else { Ty::Union(Rc::new(keep)) };
        self.fx.env.narrow.insert(k, t);
    }

    /// What the second argument of `isinstance` accepts.
    pub fn type_test(&mut self, e: &Expr) -> Option<Vec<Test>> {
        match &e.k {
            EK::Tuple(v) => {
                let mut o = vec![];
                for x in v {
                    o.extend(self.type_test(x)?)
                }
                Some(o)
            }
            EK::Bin(Op::BitOr, a, b) => {
                let mut o = self.type_test(a)?;
                o.extend(self.type_test(b)?);
                Some(o)
            }
            EK::None => Some(vec![Test::Ty(Ty::None)]),
            _ => match self.res(e)? {
                Res::Class(c) if self.cs.v[c as usize].opaque => None,
                Res::Class(c) => Some(vec![Test::Ty(Ty::Class(c))]),
                Res::Builtin(i) => Some(vec![match &*self.m.builtins[i as usize] {
                    "int" => Test::Int,
                    "float" => Test::Ty(Ty::Float),
                    "bool" => Test::Ty(Ty::Bool),
                    "str" => Test::Ty(Ty::Str),
                    "list" | "List" => Test::List,
                    "dict" | "Dict" => Test::Dict,
                    "set" | "Set" => Test::Set,
                    "tuple" | "Tuple" => Test::Tuple,
                    n if crate::prelude::exc_base(n).is_some() => Test::Ty(Ty::Class(self.cs.exc(n))),
                    _ => return None,
                }]),
                _ => None,
            },
        }
    }
    pub fn tests(&self, t: &Ty, want: &[Test]) -> bool {
        let t = self.c.r(t);
        want.iter().any(|w| match (w, &t) {
            (Test::Int, Ty::Int | Ty::Bool) => true,
            (Test::List, Ty::List(_, LK::List)) => true,
            (Test::Tuple, Ty::Tuple(_) | Ty::List(_, LK::Tuple)) => true,
            (Test::Dict, Ty::Dict(..)) | (Test::Set, Ty::Set(_, false)) => true,
            (Test::Ty(Ty::Class(b)), Ty::Class(a)) => self.cs.is_sub(*a, *b),
            (Test::Ty(a), b) => a == b,
            _ => false,
        })
    }
    /// A class and everything below it.
    pub fn descend(&self, c: u32) -> Vec<u32> {
        let mut o = vec![c];
        let mut i = 0;
        while i < o.len() {
            o.extend(self.cs.v[o[i] as usize].subclasses.iter().copied());
            i += 1;
        }
        o
    }

    // ------------------------------------------------------------ annotations

    pub fn ann(&mut self, e: &Expr) -> Ty {
        self.ann_at(e, 0)
    }
    /// `addr` keeps the open parts of an annotation (`list`, `float`) the same on every walk.
    pub fn ann_at(&mut self, e: &Expr, addr: usize) -> Ty {
        let mut n = 100;
        self.ann_in(e, addr, &mut n)
    }
    fn hole(&mut self, addr: usize, n: &mut u8, num: bool) -> Ty {
        *n = n.wrapping_add(1);
        if addr == 0 {
            return if num { self.c.number() } else { self.c.fresh() };
        }
        let i = self.fx.inst;
        if let Some(t) = self.insts[i].cells.get(&(addr, *n)) {
            return t.clone();
        }
        let t = if num { self.c.number() } else { self.c.fresh() };
        self.insts[i].cells.insert((addr, *n), t.clone());
        t
    }
    fn ann_in(&mut self, e: &Expr, a: usize, n: &mut u8) -> Ty {
        match &e.k {
            EK::None => Ty::None,
            EK::Str(s) => {
                let (x, _) = crate::parser::parse_type(s, e.span);
                match x {
                    Some(x) => self.ann_in(&x, a, n),
                    None => self.hole(a, n, false),
                }
            }
            EK::Bin(Op::BitOr, x, y) => {
                let (x, y) = (self.ann_in(x, a, n), self.ann_in(y, a, n));
                self.ann_union(vec![x, y], a, n)
            }
            EK::Name(s, _) => self.ann_name(s, a, n),
            EK::Attr(_, s) => self.ann_name(s, a, n),
            EK::Index(b, i) => {
                let nm = match &b.k {
                    EK::Name(s, _) | EK::Attr(_, s) => s.clone(),
                    _ => return self.hole(a, n, false),
                };
                let args: Vec<&Expr> = match &i.k {
                    EK::Tuple(v) => v.iter().collect(),
                    _ => vec![i],
                };
                match &*nm {
                    "list" | "List" | "Sequence" | "Iterable" | "MutableSequence" | "Collection" => {
                        let t = self.ann_in(args[0], a, n);
                        if matches!(&*nm, "list" | "List" | "MutableSequence") {
                            list(t)
                        } else {
                            self.hole(a, n, false)
                        }
                    }
                    "deque" | "Deque" => Ty::List(Rc::new(self.ann_in(args[0], a, n)), LK::Deque),
                    "set" | "Set" => set(self.ann_in(args[0], a, n)),
                    "frozenset" | "FrozenSet" => Ty::Set(Rc::new(self.ann_in(args[0], a, n)), true),
                    "dict" | "Dict" | "Mapping" | "MutableMapping" | "defaultdict" | "DefaultDict" | "OrderedDict" if args.len() == 2 => {
                        let (k, v) = (self.ann_in(args[0], a, n), self.ann_in(args[1], a, n));
                        dict(k, v)
                    }
                    "Counter" => {
                        let k = self.ann_in(args[0], a, n);
                        Ty::Dict(Rc::new(k), Rc::new(Ty::Int), DKind::Counter)
                    }
                    "tuple" | "Tuple" => {
                        if args.len() == 2 && matches!(args[1].k, EK::Ellipsis) {
                            return self.hole(a, n, false);
                        }
                        if let EK::Tuple(v) = &args[0].k {
                            if v.is_empty() {
                                return tuple(vec![]);
                            }
                        }
                        tuple(args.iter().map(|x| self.ann_in(x, a, n)).collect())
                    }
                    "Optional" => {
                        let t = self.ann_in(args[0], a, n);
                        self.ann_union(vec![t, Ty::None], a, n)
                    }
                    "Union" => {
                        let v = args.iter().map(|x| self.ann_in(x, a, n)).collect();
                        self.ann_union(v, a, n)
                    }
                    "Final" | "ClassVar" => self.ann_in(args[0], a, n),
                    _ => self.hole(a, n, false),
                }
            }
            _ => self.hole(a, n, false),
        }
    }
    fn ann_union(&mut self, v: Vec<Ty>, a: usize, n: &mut u8) -> Ty {
        // `int | float` is a number; a float in a boxed union may be either.
        let isnum = |c: &Cells, t: &Ty| matches!(t, Ty::Int | Ty::Num) || matches!(t, Ty::Var(x) if c.is_num(*x));
        if v.iter().all(|t| isnum(&self.c, t)) {
            return self.hole(a, n, true);
        }
        if v.iter().any(|t| matches!(t, Ty::Var(_))) {
            // Let use decide which of the two it is; `T | None` can be anything.
            return self.hole(a, n, false);
        }
        let mut t = v[0].clone();
        for x in &v[1..] {
            t = self.c.join(&t, x);
        }
        t
    }
    fn ann_name(&mut self, s: &Rc<str>, a: usize, n: &mut u8) -> Ty {
        let m = self.m;
        if let Some(x) = m.aliases.get(s) {
            return self.ann_in(x, a, n);
        }
        if let Some(i) = m.classes.iter().rposition(|c| c.name == *s) {
            // A protocol stands for whatever has its methods.
            let base = |b: &Expr| crate::classes::dec_name(if let EK::Index(b, _) = &b.k { b } else { b }) == "Protocol";
            if m.classes[i].bases.iter().any(base) {
                return self.hole(a, n, false);
            }
            return self.of(i as u32, Span::default());
        }
        let mut el = |me: &mut Self| Rc::new(me.hole(a, n, false));
        match &**s {
            "int" => Ty::Int,
            "float" => self.hole(a, n, true),
            "bool" => Ty::Bool,
            "str" | "Text" => Ty::Str,
            "None" => Ty::None,
            "list" | "List" => Ty::List(el(self), LK::List),
            "deque" | "Deque" => Ty::List(el(self), LK::Deque),
            "set" | "Set" => Ty::Set(el(self), false),
            "frozenset" | "FrozenSet" => Ty::Set(el(self), true),
            "dict" | "Dict" | "defaultdict" | "DefaultDict" | "OrderedDict" => Ty::Dict(el(self), el(self), DKind::Plain),
            "Counter" => Ty::Dict(el(self), Rc::new(Ty::Int), DKind::Counter),
            x if crate::prelude::exc_base(x).is_some() => Ty::Class(self.cs.exc(x)),
            _ => self.hole(a, n, false),
        }
    }

    // ------------------------------------------------------------ statements

    pub fn block(&mut self, b: &[Stmt]) -> Vec<St> {
        let mut out = vec![];
        for s in b {
            if self.fx.env.dead {
                break;
            }
            self.stmt(s, &mut out);
        }
        out
    }

    fn loop_id(&mut self) -> u32 {
        self.fx.nloop += 1;
        self.fx.nloop
    }

    /// Run the `finally` blocks between here and handler level `down_to`.
    fn unwind(&mut self, keep: usize, out: &mut Vec<St>) {
        let all = self.fx.finals.clone();
        let tries = self.fx.tries;
        for i in (keep..all.len()).rev() {
            let f = all[i].clone();
            self.fx.finals.truncate(i);
            self.fx.tries = f.depth;
            let env = self.fx.env.clone();
            // The statement list outlives this walk: it belongs to the module.
            let b = self.block(unsafe { &*f.body });
            out.push(St::Outside(tries - f.depth, b));
            if self.fx.env.dead {
                break;
            }
            self.fx.env = env;
        }
        self.fx.finals = all;
        self.fx.tries = tries;
    }

    fn stmt(&mut self, s: &Stmt, out: &mut Vec<St>) {
        let sp = s.span;
        match &s.k {
            SK::Expr(e) => {
                if matches!(e.k, EK::Str(_) | EK::Ellipsis) {
                    return;
                }
                let v = self.expr(e, None);
                if !matches!(v.e, E::L(_) | E::I(_) | E::Null) {
                    out.push(St::Do(v.e));
                }
            }
            SK::Assign(ts, v) => {
                if let ([t], EK::Tuple(b)) = (&ts[..], &v.k) {
                    if let EK::Tuple(a) | EK::List(a) = &t.k {
                        if a.len() == b.len() && !a.iter().chain(b).any(|x| matches!(x.k, EK::Star(_))) {
                            let vs: Vec<Val> = b
                                .iter()
                                .map(|x| {
                                    let v = self.expr(x, None);
                                    self.freeze(v, out)
                                })
                                .collect();
                            for (t, v) in a.iter().zip(vs) {
                                self.assign(t, v, out);
                            }
                            return;
                        }
                    }
                }
                // A name that stands for a type.
                if let [Expr { k: EK::Name(n, _), .. }] = &ts[..] {
                    if self.m.aliases.contains_key(n) && self.fx.is_main {
                        return;
                    }
                }
                let want = if ts.len() == 1 { self.target_ty(&ts[0]) } else { None };
                let x = self.expr(v, want.as_ref());
                if ts.len() == 1 {
                    self.assign(&ts[0], x, out);
                } else {
                    let x = self.freeze(x, out);
                    for t in ts {
                        self.assign(t, x.clone(), out);
                    }
                }
            }
            SK::Ann(t, a, v) => {
                let ty = self.ann_at(a, a as *const Expr as usize);
                if let EK::Attr(o, n) = &t.k {
                    if let Some(Ty::Class(c)) = self.peek(o) {
                        if let Some(i) = self.cs.field(c, n) {
                            let cell = self.fields[c as usize][i].clone();
                            self.pin(&cell, &ty);
                        }
                    }
                }
                let Some(v) = v else { return };
                let x = self.expr(v, Some(&ty));
                let got = self.c.r(&x.t);
                if self.c.flow(&got, &ty) == Fit::No {
                    let (g, w) = (self.show(&got), self.show(&ty));
                    self.err("E404", v.span, format!("declared as {w} but the value is {g}"));
                    return;
                }
                let k = self.c.r(&ty);
                if matches!(k, Ty::Union(_)) || matches!(got, Ty::Union(_) | Ty::Any) && self.c.known(&k) {
                    // Keep the declared type for later assignments, but remember what is in there now.
                    let e = self.conv(x, &k, v.span);
                    self.assign(t, val(e, k.clone()), out);
                    if let (Some(p), true) = (self.path(t), self.c.known(&got) && !matches!(got, Ty::Any)) {
                        if !self.c.eqv(&got, &k) {
                            self.fx.env.narrow.insert(p, got);
                        }
                    }
                } else {
                    self.assign(t, x, out);
                }
            }
            SK::Aug(t, op, v) => self.aug(t, *op, v, sp, out),
            SK::If(c, a, b) => {
                if matches!(&c.k, EK::Cmp(x, _) if self.m.builtin(x) == Some("__name__")) {
                    let b = self.block(a);
                    out.extend(b);
                    return;
                }
                let e = self.cond(c);
                let env = self.fx.env.clone();
                self.assume(c, true);
                if let E::I(0) = e {
                    self.fx.env.dead = true;
                }
                let x = self.block(a);
                let ea = std::mem::replace(&mut self.fx.env, env);
                self.assume(c, false);
                if let E::I(1) = e {
                    self.fx.env.dead = true;
                }
                let y = self.block(b);
                let eb = std::mem::take(&mut self.fx.env);
                self.fx.env = self.join(ea, eb);
                out.push(St::If(e, x, y));
            }
            SK::While(c, a, b) => {
                let key = s as *const Stmt as usize;
                let head = self.enter_loop(key);
                let id = self.loop_id();
                let e = self.cond(c);
                let forever = matches!(e, E::I(i) if i != 0);
                let test = self.fx.env.clone();
                self.assume(c, true);
                self.fx.loops.push(LoopCx { id, brk: vec![], cont: vec![], finals: self.fx.finals.len() });
                let x = self.block(a);
                let cx = self.fx.loops.pop().unwrap();
                let mut ends = cx.cont;
                ends.push(std::mem::take(&mut self.fx.env));
                self.end_loop(key, &head, ends);
                self.fx.env = test;
                self.assume(c, false);
                self.fx.env.dead = forever;
                self.after_loop(id, if forever { None } else { Some(e) }, x, vec![], b, cx.brk, out);
            }
            SK::For(t, i, a, b) => {
                let key = s as *const Stmt as usize;
                let it = self.iter(i, out);
                let head = self.enter_loop(key);
                let id = self.loop_id();
                let mut body = it.head;
                self.bind_item(t, it.item, &mut body);
                self.fx.loops.push(LoopCx { id, brk: vec![], cont: vec![], finals: self.fx.finals.len() });
                let x = self.block(a);
                let cx = self.fx.loops.pop().unwrap();
                let mut ends = cx.cont;
                ends.push(std::mem::take(&mut self.fx.env));
                let body = guard(body, it.guards, x);
                self.end_loop(key, &head, ends);
                // The loop may not run at all.
                self.fx.env = match self.insts[self.fx.inst].loops.get(&key).cloned() {
                    Some(e) => self.join(head, e),
                    None => head,
                };
                self.after_loop(id, it.cond, body, it.step, b, cx.brk, out);
            }
            SK::Def(f, n) => {
                if !matches!(self.res(n), Some(Res::Local(_) | Res::Global(_) | Res::Free(_))) {
                    return; // a plain top-level function
                }
                let v = self.closure(f, None);
                self.assign(n, v, out);
            }
            SK::Class(c) if matches!(c.slot.get(), Res::Local(_) | Res::Global(_) | Res::Free(_)) => {
                let v = self.no(sp, "it makes a class inside a function");
                let n = Expr { k: EK::Name(c.name.clone(), std::cell::Cell::new(c.slot.get())), span: sp };
                self.assign(&n, v, out);
            }
            SK::Class(c) if c.slot.get() == Res::Unresolved || matches!(c.slot.get(), Res::Class(_)) => {
                if self.at_top(c) {
                    self.class_body(c, out);
                }
            }
            SK::Class(_) | SK::Pass | SK::Global(_) | SK::Nonlocal(_) | SK::Import(_) | SK::From(..) | SK::TypeAlias(..) => {}
            SK::Return(v) if self.fx.gen.is_some() => {
                if let Some(v) = v {
                    self.expr(v, None);
                }
                self.fx.env.dead = true;
            }
            SK::Return(v) => {
                let r = self.insts[self.fx.inst].ret.clone();
                let f = match &self.insts[self.fx.inst].kind {
                    Kind::User(f) => f.clone(),
                    _ => unreachable!(),
                };
                let want = f.ret.as_ref().map(|a| self.ann_at(a, a as *const Expr as usize));
                let want = want.or_else(|| self.c.known(&r).then(|| r.clone()));
                let x = match v {
                    Some(e) => self.expr(e, want.as_ref()),
                    None => val(E::Null, Ty::None),
                };
                let sp = v.as_ref().map_or(sp, |e| e.span);
                if let Some(w) = want.filter(|_| f.ret.is_some()) {
                    let got = self.c.r(&x.t);
                    let any = f.ret.as_ref().is_some_and(|a| self.number_for(a, &got));
                    if !any && self.c.known(&got) && self.c.fits(&got, &w) == Fit::No {
                        let (g, ws) = (self.show(&got), self.show(&w));
                        self.err("E401", sp, format!("`{}` is declared to return {ws} but returns {g}", f.name));
                        self.fx.env.dead = true;
                        return;
                    }
                    // Take its word for what could not be worked out.
                    if !self.c.known(&got) && self.c.known(&w) && !self.c.known(&r) {
                        self.c.unify(&r, &w);
                    }
                }
                let mut e = self.coerce(x, &r, sp);
                if !self.fx.finals.is_empty() {
                    let rp = self.rep(&r);
                    let l = self.local(rp);
                    out.push(St::Let(l, e));
                    e = E::L(l);
                    self.unwind(0, out);
                }
                out.push(St::Ret(Some(e)));
                self.fx.env.dead = true;
            }
            SK::Break | SK::Continue => {
                let Some(l) = self.fx.loops.last() else { return };
                let (id, keep) = (l.id, l.finals);
                self.unwind(keep, out);
                let env = std::mem::replace(&mut self.fx.env, Env { dead: true, ..Default::default() });
                let l = self.fx.loops.last_mut().unwrap();
                if matches!(s.k, SK::Break) {
                    l.brk.push(env);
                    out.push(St::Break(id));
                } else {
                    l.cont.push(env);
                    out.push(St::Continue(id));
                }
            }
            SK::Raise(v) => {
                match v {
                    Some(e) => {
                        // `raise A from b`: the cause only shows if the program asks for it.
                        let mut e = e;
                        if let EK::Call(f, a, _) = &e.k {
                            if matches!(&f.k, EK::Name(n, _) if &**n == "__raise_from__") && a.len() == 2 && !self.m.asks_cause {
                                let c = self.expr(&a[1], None);
                                out.push(St::Do(c.e));
                                e = &a[0];
                            }
                        }
                        let x = match self.res(e) {
                            Some(Res::Class(c)) => self.construct(c, vec![], vec![], sp),
                            Some(Res::Builtin(i)) if crate::prelude::exc_base(&self.m.builtins[i as usize]).is_some() => {
                                let c = self.cs.exc(&self.m.builtins[i as usize]);
                                self.construct(c, vec![], vec![], sp)
                            }
                            _ => self.expr(e, None),
                        };
                        match self.c.r(&x.t) {
                            Ty::Class(c) if self.cs.v[c as usize].is_exc => {}
                            Ty::Var(_) | Ty::Bot => {}
                            t => {
                                let t = self.show(&t);
                                self.err("E405", e.span, format!("cannot raise {t}; it is not an exception"))
                            }
                        }
                        out.push(St::Do(rt("raise", vec![x.e])));
                    }
                    None => match self.handling() {
                        Some(l) => out.push(St::Do(rt("raise", vec![E::L(l)]))),
                        None => out.push(St::Deopt),
                    },
                }
                self.fx.env.dead = true;
            }
            SK::Try(a, hs, b, c) => self.try_stmt(a, hs, b, c, out),
            SK::With(items, b) => self.with(items, b, out),
            SK::Assert(c, m) => {
                let e = self.cond(c);
                let env = self.fx.env.clone();
                self.assume(c, false);
                let mut fail = vec![];
                let args = match m {
                    Some(m) => vec![self.expr(m, None)],
                    None => vec![],
                };
                let x = self.construct(self.cs.exc("AssertionError"), args, vec![], sp);
                fail.push(St::Do(rt("raise", vec![x.e])));
                self.fx.env = env;
                self.assume(c, true);
                if let E::I(0) = e {
                    self.fx.env.dead = true;
                }
                out.push(St::If(e, vec![], fail));
            }
            SK::Match(e, cs) => self.match_stmt(e, cs, out),
            SK::Del(v) => {
                for e in v {
                    match &e.k {
                        EK::Name(_, r) => {
                            let s = match r.get() {
                                Res::Local(s) if !self.is_boxed(s) => s,
                                Res::Global(g) if self.local_global(g) => self.fx.nslots + g,
                                _ => {
                                    self.unsup(e.span, "it deletes a shared variable");
                                    continue;
                                }
                            };
                            self.fx.env.vars[s as usize] = None;
                            if self.insts[self.fx.inst].maybe.contains(&s) {
                                let f = self.flag(s);
                                out.push(St::Let(f, E::I(0)));
                            }
                        }
                        EK::Index(o, i) => {
                            let o = self.expr(o, None);
                            let i = self.expr(i, None);
                            match self.c.r(&o.t) {
                                Ty::List(_, LK::List | LK::Deque) => {
                                    let i = self.coerce(i, &Ty::Int, e.span);
                                    out.push(St::Do(rt("list_del", vec![o.e, i])))
                                }
                                Ty::Dict(k, ..) => {
                                    let i = self.slot(i, &k, e.span);
                                    out.push(St::Do(rt("dict_del", vec![o.e, i])))
                                }
                                Ty::Class(_) => {
                                    let v = self.method(o, "__delitem__", vec![i], vec![], e.span, e as *const _ as usize);
                                    out.push(St::Do(v.e))
                                }
                                _ => self.unsup(e.span, "it deletes from a dynamic value"),
                            }
                        }
                        EK::Slice(o, x, y, None) => {
                            let o = self.expr(o, None);
                            let (x, y) = (self.bound(x), self.bound(y));
                            out.push(St::Do(rt("list_del_slice", vec![o.e, x, y])))
                        }
                        _ => self.unsup(e.span, "this kind of `del` is not compiled"),
                    }
                }
            }
        }
    }

    fn after_loop(&mut self, id: u32, cond: Option<E>, body: Vec<St>, step: Vec<St>, els: &[Stmt], brk: Vec<Env>, out: &mut Vec<St>) {
        if els.is_empty() {
            out.push(St::Loop(id, cond, body, step));
        } else {
            let f = self.local(Rep::I);
            out.push(St::Let(f, E::I(1)));
            // `break` skips the else block.
            fn mark(b: &mut Vec<St>, id: u32, f: u32) {
                let mut i = 0;
                while i < b.len() {
                    match &mut b[i] {
                        St::Break(x) if *x == id => {
                            b.insert(i, St::Let(f, E::I(0)));
                            i += 1;
                        }
                        St::If(_, a, c) | St::Loop(_, _, a, c) | St::Try(a, _, c) => {
                            mark(a, id, f);
                            mark(c, id, f)
                        }
                        St::Outside(_, a) => mark(a, id, f),
                        _ => {}
                    }
                    i += 1;
                }
            }
            let mut body = body;
            mark(&mut body, id, f);
            out.push(St::Loop(id, cond, body, step));
            let e = self.block(els);
            out.push(St::If(E::L(f), e, vec![]));
        }
        let mut env = std::mem::take(&mut self.fx.env);
        for b in brk {
            env = self.join(env, b);
        }
        self.fx.env = env;
    }

    /// Local holding the exception being handled.
    fn handling(&self) -> Option<u32> {
        self.fx.lmap.get(&(u32::MAX, Rep::V)).copied().filter(|l| *l != u32::MAX)
    }

    fn try_stmt(&mut self, a: &Vec<Stmt>, hs: &[Handler], els: &[Stmt], fin: &Vec<Stmt>, out: &mut Vec<St>) {
        if !fin.is_empty() {
            let depth = self.fx.tries;
            self.fx.finals.push(Final { body: fin, depth });
            self.fx.tries += 1;
            let start = self.fx.env.clone();
            let mut b = vec![];
            if hs.is_empty() {
                b = self.block(a);
            } else {
                self.try_stmt(a, hs, els, &vec![], &mut b);
            }
            self.fx.tries -= 1;
            self.fx.finals.pop();
            let done = std::mem::take(&mut self.fx.env);
            // Something failed part way: any assignment may or may not have happened.
            self.fx.env = self.anywhere(start, &done, a, hs);
            let x = self.local(Rep::P);
            let mut h = self.block(fin);
            if !self.fx.env.dead {
                h.push(St::Do(rt("raise", vec![E::L(x)])));
            }
            out.push(St::Try(b, x, h));
            self.fx.env = done;
            if !self.fx.env.dead {
                let f = self.block(fin);
                out.extend(f);
            }
            return;
        }
        let start = self.fx.env.clone();
        self.fx.tries += 1;
        let expected = crate::sigs::expects(self.m, hs);
        self.fx.caught += expected as u32;
        let mut b = self.block(a);
        self.fx.caught -= expected as u32;
        self.fx.tries -= 1;
        let done = std::mem::take(&mut self.fx.env);
        let ok = self.local(Rep::I);
        let use_ok = !els.is_empty();
        if use_ok {
            out.push(St::Let(ok, E::I(0)));
            b.push(St::Let(ok, E::I(1)));
        }
        let x = self.local(Rep::P);
        let failed = self.anywhere(start, &done, a, &[]);
        let outer = self.fx.lmap.insert((u32::MAX, Rep::V), x);
        let mut envs = vec![];
        let mut chain = vec![St::Do(rt("raise", vec![E::L(x)]))];
        let mut arms = vec![];
        for h in hs {
            self.fx.env = failed.clone();
            let mut tests = vec![];
            for t in &h.types {
                match self.res(t) {
                    Some(Res::Class(c)) => tests.push(c),
                    Some(Res::Builtin(i)) => tests.push(self.cs.exc(&self.m.builtins[i as usize])),
                    _ => self.unsup(t.span, "the exception type is computed"),
                }
            }
            let mut body = vec![];
            if let Some(n) = &h.name {
                let c = if tests.len() == 1 { tests[0] } else { self.cs.exc("BaseException") };
                let t = self.of(c, n.span);
                self.assign(n, val(E::L(x), t), &mut body);
            }
            let b = self.block(&h.body);
            body.extend(b);
            // The name is gone after the handler.
            if let Some(n) = &h.name {
                self.forget(n);
            }
            envs.push(std::mem::take(&mut self.fx.env));
            arms.push((tests, body));
        }
        for (tests, body) in arms.into_iter().rev() {
            let any = self.cs.exc("BaseException");
            if tests.is_empty() || tests.contains(&any) {
                chain = body;
                continue;
            }
            let mut c = E::I(0);
            for t in tests {
                let one = rt("is_a", vec![E::L(x), E::I(t as i64)]);
                c = if let E::I(0) = c { one } else { E::BinI(IOp::Or, bx(c), bx(one)) };
            }
            chain = vec![St::If(c, body, chain)];
        }
        match outer {
            Some(o) => self.fx.lmap.insert((u32::MAX, Rep::V), o),
            None => self.fx.lmap.remove(&(u32::MAX, Rep::V)),
        };
        out.push(St::Try(b, x, chain));
        self.fx.env = done;
        if use_ok && !self.fx.env.dead {
            let e = self.block(els);
            out.push(St::If(E::L(ok), e, vec![]));
        }
        let mut env = std::mem::take(&mut self.fx.env);
        for e in envs {
            env = self.join(env, e);
        }
        self.fx.env = env;
    }

    /// Variables as they may be when a block is interrupted.
    fn anywhere(&mut self, start: Env, done: &Env, b: &[Stmt], hs: &[Handler]) -> Env {
        let mut env = start;
        env.narrow.retain(|k, _| !k.starts_with('?'));
        let mut names: Vec<usize> = vec![];
        fn targets(b: &[Stmt], f: &mut dyn FnMut(&Expr)) {
            for s in b {
                crate::resolve::walk_exprs(s, &mut |e| {
                    if let EK::Walrus(t, _) = &e.k {
                        f(t)
                    }
                });
                match &s.k {
                    SK::Assign(t, _) => t.iter().for_each(&mut *f),
                    SK::Aug(t, ..) | SK::Ann(t, ..) => f(t),
                    SK::Def(_, n) => f(n),
                    SK::If(_, a, b) | SK::While(_, a, b) => {
                        targets(a, f);
                        targets(b, f)
                    }
                    SK::For(t, _, a, b) => {
                        f(t);
                        targets(a, f);
                        targets(b, f)
                    }
                    SK::With(v, a) => {
                        v.iter().for_each(|x| x.1.iter().for_each(&mut *f));
                        targets(a, f)
                    }
                    SK::Try(a, h, b, c) => {
                        [a, b, c].iter().for_each(|x| targets(x, f));
                        h.iter().for_each(|h| targets(&h.body, f))
                    }
                    SK::Match(_, c) => c.iter().for_each(|c| {
                        crate::resolve::pat_binds(&c.pat, f);
                        targets(&c.body, f)
                    }),
                    _ => {}
                }
            }
        }
        let mut see = |t: &Expr| {
            crate::resolve::walk(t, &mut |e| {
                if let EK::Name(_, r) = &e.k {
                    let c = self.insts[self.fx.inst].cells.get(&(e as *const Expr as usize, 0));
                    let s = match r.get() {
                        Res::Local(s) => s as usize,
                        Res::Global(g) if self.fx.is_main && !self.m.shared[g as usize] => (self.fx.nslots + g) as usize,
                        _ => return,
                    };
                    if let Some(Ty::Var(c)) = c {
                        names.push(s);
                        names.push(*c as usize);
                    }
                }
            })
        };
        targets(b, &mut see);
        hs.iter().for_each(|h| targets(&h.body, &mut see));
        let _ = done;
        for p in names.chunks(2) {
            let (s, c) = (p[0], p[1] as u32);
            self.kill(&format!("L{s}"));
            env.narrow.retain(|k, _| k != &format!("L{s}") && !k.starts_with(&format!("L{s}.")));
            match env.vars[s] {
                Some(x) if x != u32::MAX => {
                    if !self.c.merge(x, c) {
                        self.unsup(Span::default(), "a variable changes type inside `try`");
                    }
                    env.vars[s] = Some(self.c.root(x));
                }
                Some(_) => {}
                None => {
                    env.vars[s] = Some(self.c.root(c));
                    if self.insts[self.fx.inst].maybe.insert(s as u32) {
                        self.c.changed = true;
                    }
                }
            }
        }
        env.dead = false;
        env
    }

    fn with(&mut self, items: &[(Expr, Option<Expr>)], b: &[Stmt], out: &mut Vec<St>) {
        let mut files = vec![];
        for (e, t) in items {
            let v = self.expr(e, None);
            if self.c.r(&v.t) != Ty::File {
                if self.c.known(&v.t) {
                    self.unsup(e.span, "`with` on this kind of object is not compiled");
                }
                let v = match self.c.r(&v.t) {
                    Ty::Class(c) if self.cs.method(c, "__enter__").is_some() => self.method(v, "__enter__", vec![], vec![], e.span, e as *const Expr as usize),
                    Ty::Class(_) => {
                        let s = self.show(&v.t);
                        self.err("E437", e.span, format!("`{s}` cannot be used with `with`: it has no `__enter__` and `__exit__`"));
                        val(E::Null, Ty::Any)
                    }
                    Ty::Var(_) | Ty::Bot => val(E::Null, Ty::Bot),
                    _ => val(E::Null, Ty::Any),
                };
                if let Some(t) = t {
                    self.assign(t, v, out);
                }
                continue;
            }
            let v = self.freeze(v, out);
            files.push(v.e.clone());
            if let Some(t) = t {
                self.assign(t, v, out);
            }
        }
        // Files are written straight through, so there is nothing to undo.
        let x = self.block(b);
        out.extend(x);
    }

    // ------------------------------------------------------------ match

    fn match_stmt(&mut self, e: &Expr, cs: &[Case], out: &mut Vec<St>) {
        let v = self.expr(e, None);
        let v = self.freeze(v, out);
        let key = match self.path(e) {
            Some(k) if !matches!(v.t, Ty::Any) => k,
            _ => "M".to_string(),
        };
        let done = self.local(Rep::I);
        out.push(St::Let(done, E::I(0)));
        let mut envs = vec![];
        let mut subject = v;
        let mut gone = vec![];
        let mut spent = false;
        for c in cs {
            if self.fx.env.dead {
                break;
            }
            let start = self.fx.env.clone();
            let mut st = vec![];
            let hit = self.local(Rep::I);
            st.push(St::Let(hit, E::I(0)));
            let mut binds = vec![];
            let mut inner = self.pat(&c.pat, subject.clone(), &mut binds, c.span);
            for (n, v) in binds {
                let mut b = vec![];
                self.assign(n, v, &mut b);
                inner.binds.extend(b);
            }
            if let (Some(t), true) = (&inner.narrow, key != "M") {
                self.fx.env.narrow.insert(key.clone(), t.clone());
            }
            let mut body = inner.binds;
            let sure = matches!(inner.test, E::I(1)) && c.guard.is_none();
            let mut on = vec![St::Let(done, E::I(1))];
            let g = c.guard.as_ref().map(|g| {
                let e = self.cond(g);
                self.assume(g, true);
                e
            });
            let b = self.block(&c.body);
            on.extend(b);
            match g {
                Some(g) => body.push(St::If(g, on, vec![])),
                None => body.extend(on),
            }
            envs.push(std::mem::take(&mut self.fx.env));
            st.push(St::If(inner.test, body, vec![]));
            out.push(St::If(E::Not(bx(E::L(done))), st, vec![]));
            self.fx.env = start;
            if sure {
                self.fx.env.dead = true;
            } else if c.guard.is_none() {
                gone.extend(inner.full);
                spent |= inner.all;
                if let Some(t) = inner.rest {
                    subject.t = t.clone();
                    if key != "M" {
                        self.fx.env.narrow.insert(key.clone(), t);
                    }
                }
            }
        }
        // Every kind of value is handled. A bare base class would be a surprise, so check for one.
        if let (Ty::Class(c), false) = (self.c.r(&subject.t), gone.is_empty()) {
            let leaves: Vec<u32> = self.descend(c).into_iter().filter(|d| self.cs.v[*d as usize].subclasses.is_empty()).collect();
            spent |= leaves.iter().all(|d| gone.iter().any(|g| self.cs.is_sub(*d, *g)));
        }
        if spent && !self.fx.env.dead {
            out.push(St::If(E::Not(bx(E::L(done))), vec![St::Deopt], vec![]));
            self.fx.env.dead = true;
        }
        let mut env = std::mem::take(&mut self.fx.env);
        for e in envs {
            env = self.join(env, e);
        }
        env.narrow.remove("M");
        self.fx.env = env;
    }

    fn pat<'p>(&mut self, p: &'p Pat, v: Val, binds: &mut Vec<(&'p Expr, Val)>, sp: Span) -> PatOut {
        let t = self.c.r(&v.t);
        let yes = |test: E| PatOut { test, binds: vec![], narrow: None, rest: None, full: None, all: false };
        match p {
            Pat::Wild => yes(E::I(1)),
            Pat::Bind(e) => {
                binds.push((e, v));
                yes(E::I(1))
            }
            Pat::As(p, e) => {
                let mut o = self.pat(p, v.clone(), binds, sp);
                let v = match &o.narrow {
                    Some(t) if matches!(self.c.r(&v.t), Ty::Union(_) | Ty::Any) => self.unwrap(v.e, &t.clone(), false),
                    Some(t) => val(v.e, t.clone()),
                    None => v,
                };
                binds.push((e, v));
                o.rest = None;
                o
            }
            Pat::Lit(e) | Pat::Value(e) => {
                let none = matches!(e.k, EK::None);
                let w = self.expr(e, None);
                let c = self.compare(CmpOp::Eq, v, w, e.span);
                let mut o = yes(c);
                if none {
                    o.narrow = Some(Ty::None);
                    o.rest = Some(self.c.without(&t, |x| *x == Ty::None));
                }
                o
            }
            Pat::Or(ps) => {
                let mut test = E::I(0);
                let mut rest = Some(t);
                let mut all: Option<Ty> = None;
                let mut nar = true;
                for q in ps {
                    let n = binds.len();
                    let mut w = v.clone();
                    if let Some(t) = &rest {
                        w.t = t.clone();
                    }
                    let o = self.pat(q, w, binds, sp);
                    if binds.len() > n || !o.binds.is_empty() {
                        self.unsup(sp, "an `|` pattern binds names");
                    }
                    test = or(test, o.test);
                    if let Some(r) = o.rest {
                        rest = Some(r)
                    }
                    match (o.narrow, &all) {
                        (Some(x), None) => all = Some(x),
                        (Some(x), Some(y)) => {
                            let y = y.clone();
                            all = Some(self.c.join(&y, &x))
                        }
                        _ => nar = false,
                    }
                }
                PatOut { test, binds: vec![], narrow: all.filter(|_| nar), rest, full: None, all: false }
            }
            Pat::Class(c, pos, named) => {
                let Some(want) = self.type_test(c) else {
                    self.unsup(c.span, "this class pattern is not compiled");
                    return yes(E::I(0));
                };
                let test = self.instance_test(&v, &want, c.span);
                let (nt, rest) = match &t {
                    Ty::Union(u) => {
                        let k: Vec<Ty> = u.iter().filter(|x| self.tests(x, &want)).cloned().collect();
                        let r: Vec<Ty> = u.iter().filter(|x| !self.tests(x, &want)).cloned().collect();
                        let mk = |k: Vec<Ty>| match k.len() {
                            0 => None,
                            1 => Some(k[0].clone()),
                            _ => Some(Ty::Union(Rc::new(k))),
                        };
                        (mk(k), mk(r))
                    }
                    Ty::Class(_) => match &want[..] {
                        [Test::Ty(k @ Ty::Class(_))] => (Some(k.clone()), None),
                        _ => (None, None),
                    },
                    _ => (None, None),
                };
                let bare = pos.is_empty() && named.is_empty();
                let full = match (&t, &want[..]) {
                    (Ty::Class(_), [Test::Ty(Ty::Class(k))]) => Some(*k),
                    _ => None,
                };
                let spent = matches!(t, Ty::Union(_)) && rest.is_none();
                let mut out = PatOut { test, binds: vec![], narrow: nt.clone(), rest: None, full: None, all: false };
                if bare {
                    (out.rest, out.full, out.all) = (rest.clone(), full, spent);
                }
                let inner = match &nt {
                    Some(t) if matches!(self.c.r(&v.t), Ty::Union(_) | Ty::Any) => self.unwrap(v.e.clone(), &t.clone(), false),
                    Some(t) => val(v.e.clone(), t.clone()),
                    None => v.clone(),
                };
                if pos.is_empty() && named.is_empty() {
                    return out;
                }
                let k = match self.c.r(&inner.t) {
                    Ty::Class(k) => k,
                    _ if pos.len() == 1 && named.is_empty() => {
                        // `int(n)`: the value itself
                        let o = self.pat(&pos[0], inner, binds, sp);
                        out.test = and(out.test, o.test);
                        out.binds.extend(o.binds);
                        return out;
                    }
                    Ty::Var(_) | Ty::Bot => return out,
                    _ => {
                        self.unsup(sp, "this class pattern is not compiled");
                        return out;
                    }
                };
                let names = self.cs.match_args(k);
                let mut parts: Vec<(Rc<str>, &Pat)> = vec![];
                for (i, p) in pos.iter().enumerate() {
                    match names.get(i) {
                        Some(n) => parts.push((n.clone(), p)),
                        None => self.err("E406", sp, format!("`{}` has only {} positional fields", self.cs.v[k as usize].name, names.len())),
                    }
                }
                parts.extend(named.iter().map(|(n, p)| (n.clone(), p)));
                let mut all = true;
                for (n, p) in parts {
                    let Some(i) = self.cs.field(k, &n) else {
                        self.err("E407", sp, format!("`{}` has no field `{n}`", self.cs.v[k as usize].name));
                        continue;
                    };
                    let ft = self.fields[k as usize][i].clone();
                    let r = self.rep(&ft);
                    let f = val(E::Load(bx(inner.e.clone()), 8 + 8 * i as i32, r), ft);
                    let o = self.pat(p, f, binds, sp);
                    all &= matches!(o.test, E::I(1));
                    out.test = and(out.test, o.test);
                    out.binds.extend(o.binds);
                }
                if all {
                    (out.rest, out.full, out.all) = (rest, full, spent);
                }
                out
            }
            Pat::Seq(ps, star) => {
                let (v, t) = match &t {
                    Ty::Union(u) => {
                        let k: Vec<Ty> = u.iter().filter(|x| matches!(x, Ty::List(..) | Ty::Tuple(_))).cloned().collect();
                        if k.len() != 1 {
                            self.unsup(sp, "this sequence pattern is not compiled");
                            return yes(E::I(0));
                        }
                        self.unsup(sp, "a sequence pattern on a mixed value is not compiled");
                        (v, k[0].clone())
                    }
                    _ => (v, t),
                };
                let mut out = yes(E::I(1));
                match &t {
                    Ty::Tuple(ts) => {
                        if star.is_some() {
                            self.unsup(sp, "a starred tuple pattern is not compiled");
                            return out;
                        }
                        if ts.len() != ps.len() {
                            return yes(E::I(0));
                        }
                        for (i, (p, t)) in ps.iter().zip(ts.iter()).enumerate() {
                            let r = self.rep(t);
                            let x = val(E::Load(bx(v.e.clone()), 8 + 8 * i as i32, r), t.clone());
                            let o = self.pat(p, x, binds, sp);
                            out.test = and(out.test, o.test);
                            out.binds.extend(o.binds);
                        }
                    }
                    Ty::List(el, k) => {
                        let n = ps.len() as i64;
                        let len = E::ListLen(bx(v.e.clone()));
                        out.test = match star {
                            None => E::CmpI(Cc::Eq, bx(len), bx(E::I(n))),
                            Some(_) => E::CmpI(Cc::Ge, bx(len), bx(E::I(n - 1))),
                        };
                        for (i, p) in ps.iter().enumerate() {
                            if let Pat::Star(b) = p {
                                if let Some(b) = b {
                                    let after = n - 1 - i as i64;
                                    let lt = Ty::List(el.clone(), LK::List);
                                    let id = self.tid(&lt);
                                    let _ = k;
                                    let e = rt("list_mid", vec![v.e.clone(), E::I(i as i64), E::I(after), E::I(id as i64)]);
                                    binds.push((b, val(e, lt)));
                                }
                                continue;
                            }
                            let ix = match star {
                                Some(s) if i > *s => i as i64 - n,
                                _ => i as i64,
                            };
                            let r = self.rep(el);
                            let x = val(E::ListGet(bx(v.e.clone()), bx(E::I(ix)), r, ix >= 0), (**el).clone());
                            let o = self.pat(p, x, binds, sp);
                            out.test = and(out.test, o.test);
                            out.binds.extend(o.binds);
                        }
                    }
                    Ty::Var(_) | Ty::Bot => {}
                    _ => return yes(E::I(0)),
                }
                out
            }
            Pat::Star(_) => yes(E::I(1)),
            Pat::Map(v2) => {
                let Ty::Dict(k, dv, _) = &t else {
                    if self.c.known(&t) {
                        self.unsup(sp, "a mapping pattern on this value is not compiled");
                    }
                    return yes(E::I(0));
                };
                let mut out = yes(E::I(1));
                for (ke, p) in v2 {
                    let kv = self.expr(ke, None);
                    let kb = self.slot(kv, k, ke.span);
                    out.test = and(out.test, rt("dict_has", vec![v.e.clone(), kb.clone()]));
                    let x = val(self.from_bits(rt("dict_at", vec![v.e.clone(), kb]), dv), (**dv).clone());
                    let o = self.pat(p, x, binds, sp);
                    out.test = and(out.test, o.test);
                    out.binds.extend(o.binds);
                }
                out
            }
        }
    }

    // ------------------------------------------------------------ assignment

    /// Declared or known type of an assignment target, to steer literals.
    fn target_ty(&mut self, t: &Expr) -> Option<Ty> {
        match &t.k {
            EK::Attr(..) => {
                let k = self.path(t)?;
                let old = self.fx.env.narrow.remove(&k);
                let r = self.peek(t);
                if let Some(o) = old {
                    self.fx.env.narrow.insert(k, o);
                }
                r
            }
            EK::Index(o, _) => match self.peek(o)? {
                Ty::List(t, _) | Ty::Dict(_, t, _) => Some(self.c.r(&t)),
                _ => None,
            },
            _ => None,
        }
        .filter(|t| self.c.known(t))
    }

    pub fn assign(&mut self, t: &Expr, v: Val, out: &mut Vec<St>) {
        match &t.k {
            EK::Name(n, r) => {
                let addr = t as *const Expr as usize;
                match r.get() {
                    Res::Local(s) => self.set_slot(s, n, addr, v, t.span, out),
                    Res::Global(g) if self.local_global(g) => self.set_slot(self.fx.nslots + g, n, addr, v, t.span, out),
                    Res::Global(g) => {
                        let key = format!("G{g}");
                        self.kill(&key);
                        let c = self.globals[g as usize].clone();
                        let vt = self.c.r(&v.t);
                        let e = self.coerce(v, &c, t.span);
                        out.push(St::SetG(g, e));
                        if self.c.known(&vt) && matches!(self.c.r(&c), Ty::Union(_)) && !self.c.eqv(&vt, &c) {
                            self.fx.env.narrow.insert(key, vt);
                        }
                    }
                    Res::Free(k) => {
                        let key = format!("F{k}");
                        self.kill(&key);
                        let c = self.insts[self.fx.inst].caps.get(k as usize).cloned().unwrap_or(Ty::Bot);
                        let vt = self.c.r(&v.t);
                        let e = self.coerce(v, &c, t.span);
                        let env = self.fx.envl.unwrap();
                        let b = E::Load(bx(E::L(env)), 16 + 8 * k as i32, Rep::P);
                        out.push(St::Store(b, 8, e));
                        if self.c.known(&vt) && matches!(self.c.r(&c), Ty::Union(_)) && !self.c.eqv(&vt, &c) {
                            self.fx.env.narrow.insert(key, vt);
                        }
                    }
                    Res::Func(_) | Res::Class(_) => {}
                    _ => self.unsup(t.span, "it assigns to a builtin name"),
                }
            }
            EK::Tuple(ts) | EK::List(ts) => self.unpack(ts, v, t.span, out),
            EK::Attr(o, n) => {
                if let Some(Res::Class(c)) = self.res(o) {
                    if let Some((k, i)) = self.cs.static_var(c, n) {
                        let (ty, g) = self.statics[k as usize][i].clone();
                        let e = self.coerce(v, &ty, t.span);
                        out.push(St::SetG(g, e));
                        return;
                    }
                }
                let v = self.hold_pure(v, out);
                let ov = self.expr(o, None);
                let c = match self.c.r(&ov.t) {
                    Ty::Class(c) => c,
                    Ty::Var(_) | Ty::Bot => return,
                    u @ Ty::Union(_) if self.c.has_none(&u) => match self.c.without(&u, |x| *x == Ty::None) {
                        Ty::Class(c) => {
                            self.maybe_none(o, n);
                            c
                        }
                        _ => return self.unsup(t.span, "it sets an attribute on a mixed value"),
                    },
                    Ty::Union(_) | Ty::Any => return self.unsup(t.span, "it sets an attribute on a mixed value"),
                    x => {
                        let x = self.show(&x);
                        return self.err("E408", t.span, format!("cannot set `{n}` on {x}"));
                    }
                };
                let Some(i) = self.cs.field(c, n) else {
                    if self.cs.static_var(c, n).is_some() {
                        return self.unsup(t.span, "it hides a class variable with an instance one");
                    }
                    if self.cs.method(c, n).is_some_and(|m| m.1 == MKind::Property) {
                        return self.err("E304", t.span, format!("property `{n}` cannot be assigned"));
                    }
                    let k = &self.cs.v[c as usize];
                    let near = crate::resolve::closest(n, k.fields.iter().map(|x| &**x));
                    let mut d = Diag::err("E407", t.span, format!("`{}` has no field `{n}`", k.name));
                    if let Some(x) = near {
                        d = d.hint(format!("did you mean `{x}`?"));
                    }
                    return self.push(d);
                };
                if self.cs.v[c as usize].frozen {
                    let c = self.cs.v[c as usize].name.clone();
                    self.err("E409", t.span, format!("`{c}` is frozen, so `{n}` cannot change"));
                }
                let ft = self.fields[c as usize][i].clone();
                let vt = self.c.r(&v.t);
                let e = self.coerce(v, &ft, t.span);
                out.push(St::Store(ov.e, 8 + 8 * i as i32, e));
                // Any path through a field of this name may now be out of date.
                let dot = format!(".{n}");
                self.fx.env.narrow.retain(|k, _| !(k.ends_with(&dot) || k.contains(&format!("{dot}."))));
                if let Some(p) = self.path(t) {
                    if self.c.known(&vt) && matches!(self.c.r(&ft), Ty::Union(_)) && !self.c.eqv(&vt, &ft) {
                        self.fx.env.narrow.insert(p, vt);
                    }
                }
            }
            EK::Index(o, i) => {
                let v = self.hold_pure(v, out);
                let ov = self.expr(o, None);
                match self.c.r(&ov.t) {
                    Ty::List(el, LK::List | LK::Deque) => {
                        let ix = self.expr(i, None);
                        let nn = self.is_nonneg(&ix.e);
                        let ix = self.index_int(ix, i.span);
                        let e = self.slot(v, &el, t.span);
                        out.push(St::ListSet(ov.e, ix, e, nn));
                    }
                    Ty::Dict(k, dv, _) => {
                        let kv = self.expr(i, Some(&k));
                        self.key_ok(&kv.t, i.span);
                        let kb = self.slot(kv, &k, i.span);
                        let e = self.slot(v, &dv, t.span);
                        out.push(St::Do(rt("dict_set", vec![ov.e, kb, e])));
                    }
                    Ty::Class(_) => {
                        let ix = self.expr(i, None);
                        let r = self.method(ov, "__setitem__", vec![ix, v], vec![], t.span, t as *const _ as usize);
                        out.push(St::Do(r.e));
                    }
                    Ty::Var(_) | Ty::Bot => {
                        self.expr(i, None);
                    }
                    Ty::Any | Ty::Union(_) => self.unsup(t.span, "it changes a mixed value"),
                    x => {
                        let x = self.show(&x);
                        let d = Diag::err("E410", t.span, format!("{x} cannot be changed in place"));
                        let d = if x == "str" { d.hint("build a list of characters and join it") } else { d };
                        self.push(d)
                    }
                }
            }
            EK::Slice(o, a, b, c) => {
                let ov = self.expr(o, None);
                let (x, y, z) = (self.bound(a), self.bound(b), self.bound(c));
                let Ty::List(el, _) = self.c.r(&ov.t) else {
                    if self.c.known(&ov.t) {
                        self.unsup(t.span, "it assigns to a slice of a non-list");
                    }
                    return;
                };
                let l = self.to_list(v, &el, t.span, t as *const _ as usize);
                out.push(St::Do(if c.is_some() { rt("list_set_step", vec![ov.e, x, y, z, l]) } else { rt("list_set_slice", vec![ov.e, x, y, l]) }));
            }
            EK::Star(_) => self.unsup(t.span, "a starred target is not compiled here"),
            _ => self.unsup(t.span, "this assignment is not compiled"),
        }
    }

    pub fn hold_pure(&mut self, v: Val, out: &mut Vec<St>) -> Val {
        self.hold(v, out)
    }

    fn unpack(&mut self, ts: &[Expr], v: Val, sp: Span, out: &mut Vec<St>) {
        let v = self.freeze(v, out);
        let star = ts.iter().position(|t| matches!(t.k, EK::Star(_)));
        match self.c.r(&v.t) {
            Ty::Tuple(tys) => {
                if star.is_none() && tys.len() != ts.len() {
                    let (a, b) = (tys.len(), ts.len());
                    return self.err("E411", sp, format!("{b} names on the left but {a} values on the right"));
                }
                let load = |me: &Self, i: usize| val(E::Load(bx(v.e.clone()), 8 + 8 * i as i32, me.rep(&tys[i])), tys[i].clone());
                match star {
                    None => {
                        for (i, t) in ts.iter().enumerate() {
                            let x = load(self, i);
                            self.assign(t, x, out);
                        }
                    }
                    Some(s) if tys.len() + 1 >= ts.len() => {
                        let after = ts.len() - 1 - s;
                        for (i, t) in ts.iter().enumerate() {
                            if i == s {
                                let EK::Star(t) = &t.k else { unreachable!() };
                                let el = self.site(t as *const _ as usize, 9);
                                let mid: Vec<Val> = (s..tys.len() - after).map(|j| load(self, j)).collect();
                                for m in &mid {
                                    self.flow(&m.t, &el, sp);
                                }
                                let lt = list(el.clone());
                                let id = self.tid(&lt);
                                let e = self.build_list(mid, &el, id, sp);
                                self.assign(t, val(e, lt), out);
                            } else {
                                let j = if i < s { i } else { tys.len() - (ts.len() - i) };
                                let x = load(self, j);
                                self.assign(t, x, out);
                            }
                        }
                    }
                    _ => self.err("E411", sp, "not enough values to unpack"),
                }
            }
            Ty::List(el, k) => {
                let n = ts.len() as i64;
                let how = star.is_some() as i64 | ((k == LK::Iter) as i64) << 1;
                let r = self.rep(&el);
                out.push(St::Do(rt("unpack", vec![v.e.clone(), E::I(n - star.is_some() as i64), E::I(how)])));
                for (i, t) in ts.iter().enumerate() {
                    if let EK::Star(t) = &t.k {
                        let lt = Ty::List(el.clone(), LK::List);
                        let id = self.tid(&lt);
                        let e = rt("list_mid", vec![v.e.clone(), E::I(i as i64), E::I(n - 1 - i as i64), E::I(id as i64)]);
                        self.assign(t, val(e, lt), out);
                        continue;
                    }
                    let ix = match star {
                        Some(s) if i > s => E::BinI(IOp::AddW, bx(E::ListLen(bx(v.e.clone()))), bx(E::I(i as i64 - n))),
                        _ => E::I(i as i64),
                    };
                    let x = val(E::ListGetU(bx(v.e.clone()), bx(ix), r), (*el).clone());
                    self.assign(t, x, out);
                }
            }
            Ty::Str => {
                let l = rt("str_list", vec![v.e]);
                self.unpack(ts, val(l, Ty::List(Rc::new(Ty::Str), LK::Iter)), sp, out)
            }
            Ty::Var(_) | Ty::Bot => {
                out.push(St::Do(v.e));
                for t in ts {
                    let t = if let EK::Star(t) = &t.k { t } else { t };
                    self.assign(t, val(E::Null, Ty::Bot), out);
                }
            }
            Ty::Any | Ty::Union(_) => {
                self.unsup(sp, "it unpacks a mixed value");
                for t in ts {
                    let t = if let EK::Star(t) = &t.k { t } else { t };
                    self.assign(t, val(E::Null, Ty::Any), out);
                }
            }
            Ty::Set(..) | Ty::Dict(..) => self.unsup(sp, "it unpacks an unordered collection"),
            Ty::Class(c) if self.cs.v[c as usize].named_tuple => {
                let v = self.fields_tuple(v, c);
                self.unpack(ts, v, sp, out)
            }
            t => {
                let t = self.show(&t);
                self.err("E412", sp, format!("cannot unpack {t}"))
            }
        }
    }

    fn aug(&mut self, t: &Expr, op: Op, v: &Expr, sp: Span, out: &mut Vec<St>) {
        // In-place list, set and dict updates keep the same object.
        let tt = self.peek_any(t);
        match (&tt, op) {
            (Some(Ty::List(el, LK::List | LK::Deque)), Op::Add) => {
                let el = el.clone();
                let o = self.expr(t, None);
                let o = self.hold(o, out);
                self.extend(o, v, &el, out);
                return;
            }
            (Some(Ty::Set(el, false)), Op::BitOr | Op::BitAnd | Op::Sub | Op::BitXor) => {
                let _ = el;
                let o = self.expr(t, None);
                let w = self.expr(v, None);
                self.flow(&w.t, &o.t, v.span);
                out.push(St::Do(rt("set_upd", vec![E::I(op as i64), o.e, w.e])));
                return;
            }
            (Some(Ty::Dict(..)), Op::BitOr) => {
                let o = self.expr(t, None);
                let w = self.expr(v, None);
                self.c.unify(&w.t, &o.t);
                out.push(St::Do(rt("dict_upd", vec![o.e, w.e])));
                return;
            }
            _ => {}
        }
        match &t.k {
            EK::Index(o, i) => {
                let ov = self.expr(o, None);
                let ov = self.hold(ov, out);
                match self.c.r(&ov.t) {
                    Ty::List(el, _) => {
                        let ix = self.expr(i, None);
                        let nn = self.is_nonneg(&ix.e);
                        let ix = self.index_int(ix, i.span);
                        let ix = self.temp(ix, Rep::I, out);
                        let cur = val(E::ListGet(bx(ov.e.clone()), bx(ix.clone()), self.rep(&el), nn), (*el).clone());
                        let cur = self.hold(cur, out);
                        let w = self.expr(v, None);
                        let r = self.bin(op, cur, w, sp, t as *const _ as usize);
                        let e = self.slot(r, &el, sp);
                        // The list may have moved or shrunk while the right side ran.
                        out.push(St::ListSet(ov.e, ix, e, nn));
                    }
                    Ty::Dict(k, dv, _) => {
                        let kv = self.expr(i, Some(&k));
                        self.key_ok(&kv.t, i.span);
                        let kb = self.slot(kv, &k, i.span);
                        let kb = self.temp(kb, Rep::I, out);
                        let r = self.rep(&dv);
                        if pure(v) {
                            let p = self.local(Rep::P);
                            out.push(St::Let(p, rt("dict_ref", vec![ov.e.clone(), kb.clone()])));
                            let cur = val(E::Load(bx(E::L(p)), 0, r), (*dv).clone());
                            let w = self.expr(v, None);
                            let x = self.bin(op, cur, w, sp, t as *const _ as usize);
                            let e = self.coerce(x, &dv, sp);
                            if matches!(self.rep(&dv), Rep::I | Rep::F) {
                                out.push(St::Store(E::L(p), 0, e));
                                return;
                            }
                            // Building the new value may collect garbage or resize nothing: entries stay put.
                            out.push(St::Store(E::L(p), 0, e));
                            return;
                        }
                        let cur = val(self.from_bits(rt("dict_at", vec![ov.e.clone(), kb.clone()]), &dv), (*dv).clone());
                        let cur = self.hold(cur, out);
                        let w = self.expr(v, None);
                        let x = self.bin(op, cur, w, sp, t as *const _ as usize);
                        let e = self.slot(x, &dv, sp);
                        out.push(St::Do(rt("dict_set", vec![ov.e, kb, e])));
                    }
                    Ty::Class(_) => {
                        let ix = self.expr(i, None);
                        let ix = self.hold(ix, out);
                        let a = t as *const _ as usize;
                        let cur = self.method(ov.clone(), "__getitem__", vec![ix.clone()], vec![], sp, a);
                        let w = self.expr(v, None);
                        let x = self.bin(op, cur, w, sp, a + 1);
                        let r = self.method(ov, "__setitem__", vec![ix, x], vec![], sp, a + 2);
                        out.push(St::Do(r.e));
                    }
                    Ty::Var(_) | Ty::Bot => {
                        self.expr(i, None);
                        self.expr(v, None);
                    }
                    _ => self.unsup(sp, "it changes a mixed value"),
                }
            }
            EK::Attr(o, n) if !matches!(self.res(o), Some(Res::Class(_))) && (self.path(t).is_none() || !matches!(o.k, EK::Name(..))) => {
                let _ = n;
                // Evaluate the object once.
                let ov = self.expr(o, None);
                let ov = self.hold(ov, out);
                let c = match self.c.r(&ov.t) {
                    Ty::Class(c) => c,
                    Ty::Var(_) | Ty::Bot => return,
                    _ => return self.unsup(sp, "it changes a mixed value"),
                };
                let Some(i) = self.cs.field(c, n) else {
                    let cur = self.expr(t, None);
                    let w = self.expr(v, None);
                    let x = self.bin(op, cur, w, sp, t as *const _ as usize);
                    return self.assign(t, x, out);
                };
                let ft = self.fields[c as usize][i].clone();
                let r = self.rep(&ft);
                let cur = val(E::Load(bx(ov.e.clone()), 8 + 8 * i as i32, r), ft.clone());
                let cur = self.hold(cur, out);
                let w = self.expr(v, None);
                let x = self.bin(op, cur, w, sp, t as *const _ as usize);
                let e = self.coerce(x, &ft, sp);
                out.push(St::Store(ov.e, 8 + 8 * i as i32, e));
            }
            _ => {
                let cur = self.expr(t, None);
                if cur.t == Ty::Bot {
                    self.expr(v, None);
                    return;
                }
                let w = self.expr(v, None);
                let x = self.bin(op, cur, w, sp, t as *const _ as usize);
                self.assign(t, x, out);
            }
        }
    }
    /// Type of a target, looking through one index.
    pub fn peek_str(&mut self, t: &Expr) -> bool {
        self.peek_any(t) == Some(Ty::Str)
    }
    fn peek_any(&mut self, t: &Expr) -> Option<Ty> {
        if let EK::Index(o, i) = &t.k {
            return match self.peek_any(o)? {
                Ty::List(t, _) | Ty::Dict(_, t, _) => Some(self.c.r(&t)),
                Ty::Tuple(v) => match i.k {
                    EK::Int(i) if (i as usize) < v.len() => Some(self.c.r(&v[i as usize])),
                    _ => None,
                },
                _ => None,
            };
        }
        self.peek(t)
    }

    /// `xs += iterable`
    pub fn extend(&mut self, xs: Val, it: &Expr, el: &Ty, out: &mut Vec<St>) {
        let direct = matches!(it.k, EK::Name(..) | EK::Attr(..) | EK::Call(..) | EK::Index(..) | EK::Slice(..) | EK::Bin(..));
        if direct {
            let v = self.expr(it, None);
            if let Ty::List(e2, _) = self.c.r(&v.t) {
                if self.c.unify(el, &e2) || self.same_rep(&e2, el) && self.c.flow(&e2, el) == Fit::Yes {
                    out.push(St::Do(rt("list_extend", vec![xs.e, v.e])));
                    return;
                }
            }
            let i = self.iter_val(v, it.span, it as *const _ as usize, out);
            self.fill(xs, i, el, it.span, out);
            return;
        }
        let i = self.iter(it, out);
        self.fill(xs, i, el, it.span, out);
    }
    /// Push everything an iterator yields.
    pub fn fill(&mut self, xs: Val, it: It, el: &Ty, sp: Span, out: &mut Vec<St>) {
        let id = self.loop_id();
        let mut body = it.head;
        let v = self.item_val(it.item, &mut body);
        let e = self.slot(v, el, sp);
        let body = guard(body, it.guards, vec![St::Push(xs.e, e)]);
        out.push(St::Loop(id, it.cond, body, it.step));
    }

    // ------------------------------------------------------------ iteration

    /// Turn an iterable expression into loop parts without building intermediate lists.
    pub fn iter(&mut self, e: &Expr, out: &mut Vec<St>) -> It {
        let m = self.m;
        let addr = e as *const Expr as usize;
        if let Some(Res::Class(c)) = self.res(e) {
            if self.cs.v[c as usize].is_enum {
                let v = self.members(c);
                return self.iter_val(v, e.span, addr, out);
            }
        }
        if let EK::Call(f, a, kw) = &e.k {
            let star = a.iter().any(|x| matches!(x.k, EK::Star(_)));
            if let (Some(b @ ("range" | "enumerate" | "zip" | "reversed" | "map" | "filter")), false) = (m.builtin(f), star) {
                return self.iter_call(b, a, kw, e.span, addr, out);
            }
            if let (EK::Attr(o, n), true) = (&f.k, a.is_empty() && kw.is_empty()) {
                if matches!(&**n, "items" | "keys" | "values") && self.res(f).is_none() {
                    let v = self.expr(o, None);
                    if let Ty::Dict(..) = self.c.r(&v.t) {
                        return self.dict_iter(v, n, out);
                    }
                    let r = self.method(v, n, vec![], vec![], e.span, addr);
                    return self.iter_val(r, e.span, addr, out);
                }
            }
        }
        if let EK::Comp(CompKind::Gen, x, _, fs) = &e.k {
            if fs.len() == 1 {
                let mut it = self.iter(&fs[0].iter, out);
                let mut st = vec![];
                let item = std::mem::take(&mut it.item);
                self.bind_item(&fs[0].target, item, &mut st);
                let keep = self.fx.env.narrow.clone();
                for c in &fs[0].ifs {
                    let t = self.cond(c);
                    match it.guards.last_mut() {
                        Some(g) => g.1.extend(std::mem::take(&mut st)),
                        None => it.head.extend(std::mem::take(&mut st)),
                    }
                    it.guards.push((t, vec![]));
                    self.assume(c, true);
                }
                let v = self.expr(x, None);
                let v = self.freeze(v, &mut st);
                self.fx.env.narrow = keep;
                match it.guards.last_mut() {
                    Some(g) => g.1.extend(st),
                    None => it.head.extend(st),
                }
                it.item = Item::Val(v);
                it.plain = false;
                return it;
            }
        }
        if let EK::Tuple(v) | EK::List(v) | EK::Set(v) = &e.k {
            // A literal to loop over: its items only need one common type.
            if !v.is_empty() && !v.iter().any(|x| matches!(x.k, EK::Star(_))) && !matches!(e.k, EK::Set(_)) {
                let el = self.site(addr, 6);
                let vs: Vec<Val> = v.iter().map(|x| self.expr(x, None)).collect();
                for x in &vs {
                    self.flow(&x.t, &el, e.span);
                }
                let lt = list(el.clone());
                let id = self.tid(&lt);
                let l = self.build_list(vs, &el, id, e.span);
                return self.iter_val(val(l, lt), e.span, addr, out);
            }
        }
        let v = self.expr(e, None);
        self.iter_val(v, e.span, addr, out)
    }

    /// Every member of an enum, in order.
    pub fn members(&mut self, c: u32) -> Val {
        let o = self.of(c, Span::default());
        let vs = self.statics[c as usize].iter().map(|s| val(E::G(s.1), o.clone())).collect();
        let t = vtuple(o.clone());
        let id = self.tid(&t);
        val(self.build_list(vs, &o, id, Span::default()), t)
    }

    /// Loop parts of `range`, `enumerate`, `zip`, `reversed`, `map` and `filter`.
    pub fn iter_call(&mut self, b: &str, a: &[Expr], kw: &[(Rc<str>, Expr)], sp: Span, addr: usize, out: &mut Vec<St>) -> It {
        let m = self.m;
        match Some(b) {
            Some("range") if !a.is_empty() && a.len() <= 3 && kw.is_empty() => {
                let vs: Vec<E> = a
                    .iter()
                    .map(|x| {
                        let v = self.expr(x, None);
                        let e = self.index_int(v, x.span);
                        self.temp(e, Rep::I, out)
                    })
                    .collect();
                return self.range(vs, out);
            }
            Some("enumerate") if !a.is_empty() => {
                let st = match a.get(1).or(kw.first().map(|k| &k.1)) {
                    Some(x) => {
                        let v = self.expr(x, None);
                        self.coerce(v, &Ty::Int, x.span)
                    }
                    None => E::I(0),
                };
                let nn = matches!(st, E::I(i) if i >= 0);
                let c = self.local(Rep::I);
                out.push(St::Let(c, st));
                let mut it = self.iter(&a[0], out);
                if nn {
                    self.fx.nonneg.insert(c);
                }
                // Count every element, even ones a filter drops later.
                let k = self.local(Rep::I);
                if nn {
                    self.fx.nonneg.insert(k);
                }
                let bump = vec![St::Let(k, E::L(c)), St::Let(c, E::BinI(IOp::AddW, bx(E::L(c)), bx(E::I(1))))];
                match it.guards.last_mut() {
                    Some(g) => g.1.extend(bump),
                    None => it.head.extend(bump),
                }
                it.item = Item::Tup(vec![Item::Val(val(E::L(k), Ty::Int)), it.item]);
                return it;
            }
            Some("zip") if !a.is_empty() && kw.is_empty() && !a.iter().any(|x| matches!(x.k, EK::Star(_))) => {
                let mut o = It::default();
                let mut items = vec![];
                for x in a {
                    let mut it = self.iter(x, out);
                    if !it.guards.is_empty() || !it.plain {
                        // Not a simple cursor: make it a list first.
                        let t = self.site(x as *const _ as usize, 7);
                        let l = self.collect(it, &t, x.span, out);
                        it = self.iter_val(l, x.span, x as *const _ as usize, out);
                    }
                    o.cond = match (o.cond.take(), it.cond) {
                        (None, c) => c,
                        (Some(a), Some(b)) => Some(E::BinI(IOp::And, bx(a), bx(b))),
                        (a, None) => a,
                    };
                    o.head.extend(it.head);
                    o.step.extend(it.step);
                    items.push(it.item);
                }
                o.item = Item::Tup(items);
                o.plain = true;
                return o;
            }
            Some("reversed") if a.len() == 1 => {
                if let EK::Call(g, b, _) = &a[0].k {
                    if m.builtin(g) == Some("range") && !b.is_empty() {
                        let vs: Vec<E> = b
                            .iter()
                            .map(|x| {
                                let v = self.expr(x, None);
                                let e = self.index_int(v, x.span);
                                self.temp(e, Rep::I, out)
                            })
                            .collect();
                        let (s, e, st) = match vs.len() {
                            1 => (E::I(0), vs[0].clone(), E::I(1)),
                            2 => (vs[0].clone(), vs[1].clone(), E::I(1)),
                            _ => (vs[0].clone(), vs[1].clone(), vs[2].clone()),
                        };
                        if let E::I(1) = st {
                            let i = self.local(Rep::I);
                            out.push(St::Let(i, E::BinI(IOp::Sub, bx(e), bx(E::I(1)))));
                            if self.is_nonneg(&s) {
                                self.fx.nonneg.insert(i);
                            }
                            let x = self.local(Rep::I);
                            if self.is_nonneg(&s) {
                                self.fx.nonneg.insert(x);
                            }
                            return It {
                                cond: Some(E::CmpI(Cc::Ge, bx(E::L(i)), bx(s))),
                                head: vec![St::Let(x, E::L(i))],
                                guards: vec![],
                                item: Item::Val(val(E::L(x), Ty::Int)),
                                step: vec![St::Let(i, E::BinI(IOp::SubW, bx(E::L(i)), bx(E::I(1))))],
                                plain: true,
                                len: None,
                            };
                        }
                    }
                }
                let v = self.expr(&a[0], None);
                let v = self.as_list(v, a[0].span, addr, out);
                let v = self.hold(v, out);
                let Ty::List(el, _) = self.c.r(&v.t) else { return It::default() };
                let i = self.local(Rep::I);
                out.push(St::Let(i, E::BinI(IOp::SubW, bx(E::ListLen(bx(v.e.clone()))), bx(E::I(1)))));
                let x = self.local(self.rep(&el));
                let r = self.rep(&el);
                return It {
                    cond: Some(E::CmpI(Cc::Ge, bx(E::L(i)), bx(E::I(0)))),
                    head: vec![St::Let(x, E::ListGet(bx(v.e), bx(E::L(i)), r, true))],
                    guards: vec![],
                    item: Item::Val(val(E::L(x), (*el).clone())),
                    step: vec![St::Let(i, E::BinI(IOp::SubW, bx(E::L(i)), bx(E::I(1))))],
                    plain: true,
                    len: None,
                };
            }
            Some("map" | "filter") if a.len() >= 2 && kw.is_empty() => {
                let map = b == "map";
                if map || a.len() == 2 {
                    let truthy = matches!(a[0].k, EK::None);
                    let c = if truthy { None } else { Some(self.callee(&a[0], a.len() - 1, out)) };
                    let mut it = if a.len() == 2 {
                        self.iter(&a[1], out)
                    } else {
                        self.iter_call("zip", &a[1..], &[], sp, addr, out)
                    };
                    let mut st = vec![];
                    let item = std::mem::take(&mut it.item);
                    if map {
                        let args = match item {
                            Item::Tup(v) if a.len() > 2 => v.into_iter().map(|i| self.item_val(i, &mut st)).collect(),
                            i => vec![self.item_val(i, &mut st)],
                        };
                        let Some(c) = c else { return It::default() };
                        let v = self.call_vals(&c, args, vec![], sp, addr);
                        let v = self.freeze(v, &mut st);
                        it.item = Item::Val(v);
                        match it.guards.last_mut() {
                            Some(g) => g.1.extend(st),
                            None => it.head.extend(st),
                        }
                    } else {
                        let v = self.item_val(item, &mut st);
                        let v = self.freeze(v, &mut st);
                        let t = match c {
                            Some(c) => self.call_vals(&c, vec![v.clone()], vec![], sp, addr),
                            None => v.clone(),
                        };
                        let t = self.truth(t, sp);
                        match it.guards.last_mut() {
                            Some(g) => g.1.extend(st),
                            None => it.head.extend(st),
                        }
                        it.guards.push((t, vec![]));
                        it.item = Item::Val(v);
                    }
                    it.plain = false;
                    return it;
                }
            }
            _ => {}
        }
        self.unsup(sp, "this loop source is not compiled");
        It::default()
    }

    pub fn range(&mut self, v: Vec<E>, out: &mut Vec<St>) -> It {
        let (s, e, st) = match v.len() {
            1 => (E::I(0), v[0].clone(), E::I(1)),
            2 => (v[0].clone(), v[1].clone(), E::I(1)),
            _ => (v[0].clone(), v[1].clone(), v[2].clone()),
        };
        // The bound may be a variable the body changes.
        let e = match e {
            E::L(_) => {
                let l = self.local(Rep::I);
                out.push(St::Let(l, e));
                E::L(l)
            }
            e => e,
        };
        let i = self.local(Rep::I);
        let x = self.local(Rep::I);
        let up = matches!(st, E::I(k) if k > 0);
        let nn = up && self.is_nonneg(&s) || matches!(st, E::I(k) if k < 0) && self.is_nonneg(&e);
        out.push(St::Let(i, s));
        if nn {
            self.fx.nonneg.insert(x);
        }
        let (cond, step) = match st {
            E::I(0) => {
                out.push(St::Deopt);
                (E::I(0), vec![])
            }
            E::I(k) => (
                E::CmpI(if k > 0 { Cc::Lt } else { Cc::Gt }, bx(E::L(i)), bx(e)),
                vec![St::Let(i, E::BinI(if k.abs() == 1 { IOp::AddW } else { IOp::Add }, bx(E::L(i)), bx(E::I(k))))],
            ),
            st => {
                let k = self.local(Rep::I);
                out.push(St::Let(k, st));
                out.push(St::If(E::L(k), vec![], vec![St::Deopt]));
                let up = E::CmpI(Cc::Gt, bx(E::L(k)), bx(E::I(0)));
                (
                    E::If(bx(up), bx(E::CmpI(Cc::Lt, bx(E::L(i)), bx(e.clone()))), bx(E::CmpI(Cc::Gt, bx(E::L(i)), bx(e)))),
                    vec![St::Let(i, E::BinI(IOp::Add, bx(E::L(i)), bx(E::L(k))))],
                )
            }
        };
        It {
            cond: Some(cond),
            head: vec![St::Let(x, E::L(i))],
            guards: vec![],
            item: Item::Val(val(E::L(x), Ty::Int)),
            step,
            plain: true,
            len: None,
        }
    }

    fn dict_iter(&mut self, v: Val, what: &str, out: &mut Vec<St>) -> It {
        let Ty::Dict(k, dv, _) = self.c.r(&v.t) else { unreachable!() };
        let v = self.freeze(v, out);
        let i = self.local(Rep::I);
        out.push(St::Let(i, rt("dict_next", vec![v.e.clone(), E::I(-1)])));
        let mut head = vec![];
        let mut get = |me: &mut Self, off: i64, t: &Ty| {
            let r = me.rep(t);
            let l = me.local(r);
            head.push(St::Let(l, me.from_bits(rt("dict_entry", vec![v.e.clone(), E::L(i), E::I(off)]), t)));
            Item::Val(val(E::L(l), t.clone()))
        };
        let item = match what {
            "keys" => get(self, 0, &k),
            "values" => get(self, 1, &dv),
            _ => Item::Tup(vec![get(self, 0, &k), get(self, 1, &dv)]),
        };
        It {
            cond: Some(E::CmpI(Cc::Ge, bx(E::L(i)), bx(E::I(0)))),
            head,
            guards: vec![],
            item,
            step: vec![St::Let(i, rt("dict_next", vec![v.e, E::L(i)]))],
            plain: true,
            len: None,
        }
    }

    pub fn iter_val(&mut self, v: Val, sp: Span, addr: usize, out: &mut Vec<St>) -> It {
        match self.c.r(&v.t) {
            Ty::Dict(..) => self.dict_iter(v, "keys", out),
            Ty::Set(k, _) => {
                let mut w = v;
                w.t = Ty::Dict(k, Rc::new(Ty::None), DKind::Plain);
                self.dict_iter(w, "keys", out)
            }
            Ty::List(el, _) => {
                let v = self.freeze(v, out);
                let i = self.local(Rep::I);
                out.push(St::Let(i, E::I(0)));
                let r = self.rep(&el);
                let x = self.local(r);
                It {
                    cond: Some(E::CmpI(Cc::Lt, bx(E::L(i)), bx(E::ListLen(bx(v.e.clone()))))),
                    head: vec![St::Let(x, E::ListGetU(bx(v.e.clone()), bx(E::L(i)), r))],
                    guards: vec![],
                    item: Item::Val(val(E::L(x), (*el).clone())),
                    step: vec![St::Let(i, E::BinI(IOp::AddW, bx(E::L(i)), bx(E::I(1))))],
                    plain: true,
                    len: Some(E::ListLen(bx(v.e))),
                }
            }
            Ty::Str => {
                let v = self.freeze(v, out);
                let p = self.local(Rep::I);
                out.push(St::Let(p, E::I(0)));
                let x = self.local(Rep::P);
                // `p` is a byte offset, so this stays linear for non-ASCII text.
                It {
                    cond: Some(E::CmpI(Cc::Lt, bx(E::L(p)), bx(E::Load(bx(v.e.clone()), 8, Rep::I)))),
                    head: vec![St::Let(x, rt("char_at", vec![v.e, E::L(p)]))],
                    guards: vec![],
                    item: Item::Val(val(E::L(x), Ty::Str)),
                    step: vec![St::Let(p, E::BinI(IOp::AddW, bx(E::L(p)), bx(E::Load(bx(E::L(x)), 8, Rep::I))))],
                    plain: true,
                    len: None,
                }
            }
            Ty::Tuple(ts) => {
                let el = self.site(addr, 5);
                for t in ts.iter() {
                    self.flow(t, &el, sp);
                }
                let lt = vtuple(el);
                let e = self.conv(v, &lt, sp);
                self.iter_val(val(e, lt), sp, addr, out)
            }
            Ty::File => {
                let l = rt("file_lines", vec![v.e]);
                self.iter_val(val(l, list(Ty::Str)), sp, addr, out)
            }
            Ty::Class(c) if self.cs.v[c as usize].named_tuple => {
                let v = self.fields_tuple(v, c);
                self.iter_val(v, sp, addr, out)
            }
            Ty::Class(c) => {
                if self.cs.method(c, "__iter__").is_some() {
                    let r = self.method(v, "__iter__", vec![], vec![], sp, addr);
                    if let Ty::Class(_) = self.c.r(&r.t) {
                        self.unsup(sp, "a custom iterator is not compiled");
                        let x = self.method(r, "__next__", vec![], vec![], sp, addr);
                        return It { item: Item::Val(val(E::Null, x.t)), cond: Some(E::I(0)), ..Default::default() };
                    }
                    return self.iter_val(r, sp, addr, out);
                }
                if self.cs.method(c, "__getitem__").is_some() {
                    self.unsup(sp, "iterating through `__getitem__` is not compiled");
                } else {
                    let n = self.cs.v[c as usize].name.clone();
                    self.err("E413", sp, format!("`{n}` is not iterable"));
                }
                It::default()
            }
            Ty::Var(_) | Ty::Bot => {
                out.push(St::Do(v.e));
                It { item: Item::Val(val(E::Null, Ty::Bot)), cond: Some(E::I(0)), ..Default::default() }
            }
            Ty::Any | Ty::Union(_) => {
                let t = self.c.r(&v.t);
                if self.c.has_none(&t) {
                    let o = self.c.without(&t, |x| *x == Ty::None);
                    if !matches!(o, Ty::Union(_)) {
                        self.push(Diag::warn("W401", sp, "this may be None").hint("check for None first"));
                        let e = self.conv(v, &o, sp);
                        return self.iter_val(val(e, o), sp, addr, out);
                    }
                }
                if t == Ty::Any {
                    let l = rt("dyn_iter", vec![v.e]);
                    return self.iter_val(val(l, Ty::List(Rc::new(Ty::Any), LK::List)), sp, addr, out);
                }
                self.unsup(sp, "it loops over a mixed value");
                It { item: Item::Val(val(E::Null, Ty::Any)), cond: Some(E::I(0)), ..Default::default() }
            }
            t => {
                let t = self.show(&t);
                self.err("E413", sp, format!("{t} is not iterable"));
                It::default()
            }
        }
    }

    /// Bind a loop variable or tuple of them.
    pub fn bind_item(&mut self, t: &Expr, it: Item, out: &mut Vec<St>) {
        match (it, &t.k) {
            (Item::Tup(v), EK::Tuple(ts) | EK::List(ts)) if v.len() == ts.len() && !ts.iter().any(|t| matches!(t.k, EK::Star(_))) => {
                for (i, t) in v.into_iter().zip(ts) {
                    self.bind_item(t, i, out);
                }
            }
            (i, _) => {
                let v = self.item_val(i, out);
                // Facts about loop counters survive the copy into the named variable.
                let nn = matches!(v.e, E::L(l) if self.fx.nonneg.contains(&l));
                self.assign(t, v, out);
                if let (true, Some(St::Let(l, _))) = (nn, out.last()) {
                    self.fx.nonneg.insert(*l);
                }
            }
        }
    }
    pub fn item_val(&mut self, i: Item, out: &mut Vec<St>) -> Val {
        match i {
            Item::Val(v) => v,
            Item::Tup(v) => {
                let vs: Vec<Val> = v.into_iter().map(|i| self.item_val(i, out)).collect();
                self.make_tuple(vs)
            }
        }
    }
    pub fn make_tuple(&mut self, vs: Vec<Val>) -> Val {
        let t = tuple(vs.iter().map(|v| self.c.r(&v.t)).collect());
        let id = self.tid(&t);
        let es = vs.into_iter().map(|v| self.bits(v.e, &v.t)).collect();
        val(E::Obj(id, es), t)
    }
    /// Is this index known to be zero or more?
    pub fn is_nonneg(&self, e: &E) -> bool {
        match e {
            E::I(i) => *i >= 0,
            E::L(l) => self.fx.nonneg.contains(l),
            E::ListLen(_) => true,
            E::BinI(IOp::Add | IOp::AddW, a, b) => self.is_nonneg(a) && self.is_nonneg(b),
            E::BinI(IOp::Mod | IOp::And, _, b) => matches!(**b, E::I(i) if i > 0),
            E::BinI(IOp::Div | IOp::Shr, a, b) => self.is_nonneg(a) && matches!(**b, E::I(i) if i > 0),
            _ => false,
        }
    }
    pub fn index_int(&mut self, v: Val, sp: Span) -> E {
        match self.c.r(&v.t) {
            Ty::Int | Ty::Bool | Ty::Var(_) | Ty::Bot => v.e,
            Ty::Num => rt("num_index", vec![v.e]),
            Ty::Any | Ty::Union(_) => rt("dyn_int", vec![v.e]),
            t => {
                let t = self.show(&t);
                let mut d = Diag::err("E414", sp, format!("needs an int here, got {t}"));
                if t == "float" {
                    d = d.hint("use `//` for whole-number division, or wrap it in `int(...)`");
                }
                self.push(d);
                v.e
            }
        }
    }

    /// Gather an iterator into a new list with element cell `el`.
    pub fn collect(&mut self, it: It, el: &Ty, sp: Span, out: &mut Vec<St>) -> Val {
        let lt = list(el.clone());
        let l = self.local(Rep::P);
        let at = out.len();
        out.push(St::Do(E::Null));
        let n = it.len.clone().unwrap_or(E::I(0));
        self.fill(val(E::L(l), lt.clone()), it, el, sp, out);
        let id = self.tid(&lt);
        out[at] = St::Let(l, rt("list_new", vec![E::I(id as i64), n]));
        val(E::L(l), lt)
    }
    pub fn to_list(&mut self, v: Val, el: &Ty, sp: Span, addr: usize) -> E {
        if let Ty::List(e, _) = self.c.r(&v.t) {
            if self.c.unify(&e, el) {
                return v.e;
            }
        }
        let mut st = vec![];
        let it = self.iter_val(v, sp, addr, &mut st);
        let l = self.collect(it, el, sp, &mut st);
        block(st, l.e)
    }
    /// Any iterable as something indexable.
    pub fn as_list(&mut self, v: Val, sp: Span, addr: usize, out: &mut Vec<St>) -> Val {
        match self.c.r(&v.t) {
            Ty::List(..) => v,
            Ty::Str => val(rt("str_list", vec![v.e]), list(Ty::Str)),
            Ty::Var(_) | Ty::Bot => v,
            _ => {
                let it = self.iter_val(v, sp, addr, out);
                let el = self.site(addr, 8);
                self.collect(it, &el, sp, out)
            }
        }
    }
    /// A named tuple as the plain tuple it also is.
    pub fn fields_tuple(&mut self, v: Val, c: u32) -> Val {
        let l = self.local(Rep::P);
        let ts = self.fields[c as usize].clone();
        let vs = ts.iter().enumerate().map(|(i, t)| {
            let r = self.rep(t);
            val(E::Load(bx(E::L(l)), 8 + 8 * i as i32, r), self.c.r(t))
        });
        let vs: Vec<Val> = vs.collect();
        let t = self.make_tuple(vs);
        val(block(vec![St::Let(l, v.e)], t.e), t.t)
    }
    pub fn key_ok(&mut self, t: &Ty, sp: Span) {
        let t = self.c.r(t);
        let bad = match &t {
            Ty::List(_, LK::List | LK::Deque) | Ty::Dict(..) | Ty::Set(_, false) => true,
            Ty::Class(c) => {
                let k = &self.cs.v[*c as usize];
                k.dataclass && !k.frozen || self.cs.method(*c, "__eq__").is_some() && self.cs.method(*c, "__hash__").is_none()
            }
            Ty::Tuple(v) => {
                let v = v.clone();
                v.iter().for_each(|t| self.key_ok(t, sp));
                false
            }
            _ => false,
        };
        if bad {
            let s = self.show(&t);
            let mut d = Diag::err("E415", sp, format!("{s} cannot be a dict key or set item because it can change"));
            if s.starts_with("list") {
                d = d.hint("use a tuple: `tuple(x)`");
            }
            self.push(d);
        }
    }
    pub fn maybe_none(&mut self, o: &Expr, n: &str) {
        self.push(
            Diag::warn("W401", o.span, format!("this may be None, which has no `{n}`")).hint("check for None first"),
        );
    }
    /// Optional slice bound; a missing one is `i64::MIN`.
    pub fn bound(&mut self, e: &Option<Box<Expr>>) -> E {
        match e {
            None => E::I(i64::MIN),
            Some(e) => {
                let v = self.expr(e, None);
                if self.c.r(&v.t) == Ty::None {
                    return E::I(i64::MIN);
                }
                self.index_int(v, e.span)
            }
        }
    }

    // ------------------------------------------------------------ closures

    /// Nested functions that are bound exactly once, by slot.
    pub fn def_slots(&mut self, f: &Rc<Func>) -> Rc<HashMap<u32, Rc<Func>>> {
        if let Some(m) = self.defs.get(&f.id) {
            return m.clone();
        }
        let mut count: HashMap<Rc<str>, u32> = HashMap::new();
        for p in &f.params {
            *count.entry(p.name.clone()).or_default() += 1;
        }
        for (n, c) in crate::resolve::bind_counts(&f.body) {
            *count.entry(n).or_default() += c;
        }
        let mut m = HashMap::new();
        crate::resolve::each_def(&f.body, &mut |g, n| {
            if let EK::Name(nm, r) = &n.k {
                if let (Res::Local(s), Some(1)) = (r.get(), count.get(nm)) {
                    m.insert(s, g.clone());
                }
            }
        });
        let m = Rc::new(m);
        self.defs.insert(f.id, m.clone());
        m
    }

    /// If a name always means one nested function: the instance that owns it, and the function.
    pub fn known_def(&mut self, r: Res) -> Option<(usize, Rc<Func>)> {
        let mut inst = self.fx.inst;
        let mut r = r;
        loop {
            let Kind::User(f) = self.insts[inst].kind.clone() else { return None };
            match r {
                Res::Local(s) => return self.def_slots(&f).get(&s).map(|g| (inst, g.clone())),
                Res::Free(k) => {
                    r = *f.scope.borrow().captures.get(k as usize)?;
                    inst = self.insts[inst].parent?;
                }
                _ => return None,
            }
        }
    }

    /// Instance of a nested function taking `arity` arguments.
    pub fn nested(&mut self, parent: usize, f: &Rc<Func>, arity: usize) -> usize {
        if let Some(v) = self.by_func.get(&f.id) {
            for i in v {
                if self.insts[*i].parent == Some(parent) && self.insts[*i].params.len() == arity {
                    return *i;
                }
            }
        }
        let mut ps = vec![];
        for p in &f.params[..arity.min(f.params.len())] {
            let t = self.c.fresh();
            ps.push(if p.star { vtuple(t) } else { t });
        }
        let i = self.new_inst(Kind::User(f.clone()), f.name.to_string(), vec![], ps, None, Some(parent));
        self.by_func.entry(f.id).or_default().push(i);
        i
    }

    fn capture(&mut self, r: Res) -> (E, Ty, bool) {
        match r {
            Res::Local(s) if self.is_boxed(s) => {
                let t = self.slot_cell(self.fx.inst, s);
                (E::L(self.slot_box(s)), t, true)
            }
            Res::Local(s) => {
                let v = self.get_slot(s, "", Span::default());
                (self.bits(v.e, &v.t), v.t, false)
            }
            Res::Free(k) => {
                let t = self.insts[self.fx.inst].caps.get(k as usize).cloned().unwrap_or(Ty::Bot);
                let e = E::Load(bx(E::L(self.fx.envl.unwrap())), 16 + 8 * k as i32, Rep::I);
                (e, t, true)
            }
            _ => (E::Null, Ty::Bot, false),
        }
    }

    /// Create the closure object for a nested function or lambda.
    pub fn closure(&mut self, f: &Rc<Func>, want: Option<&Ty>) -> Val {
        let me = self.fx.inst;
        let required = f.params.iter().filter(|p| p.default.is_none() && !p.star).count();
        let i = self.nested(me, f, if f.params.iter().any(|p| p.star) { f.params.len() } else { required });
        let caps = f.scope.borrow().captures.clone();
        let mut es = vec![];
        let mut tys = vec![];
        for r in caps {
            let (e, t, shared) = self.capture(r);
            es.push(e);
            tys.push((t, shared));
        }
        for p in &f.params {
            if let Some(d) = &p.default {
                let v = self.expr(d, None);
                es.push(self.bits(v.e, &v.t));
                tys.push((v.t, false));
            }
        }
        // Copied captures get a cell per closure; shared ones use the variable's own cell.
        let mut cells = vec![];
        for (k, (t, shared)) in tys.into_iter().enumerate() {
            if shared {
                cells.push(t);
            } else {
                let c = self.site(Rc::as_ptr(f) as usize, 20 + k as u8);
                let t = self.c.r(&t);
                self.c.flow(&t, &c);
                if !self.same_rep(&t, &c) || self.rep(&t) != self.rep(&c) {
                    self.unsup(f.span, "a captured value changes type");
                }
                cells.push(c);
            }
        }
        for i in self.by_func[&f.id].clone() {
            if self.insts[i].parent == Some(me) {
                self.insts[i].caps = cells.clone();
            }
        }
        let ps = self.insts[i].params.clone();
        for (p, t) in f.params.iter().zip(&ps) {
            if let Some(a) = &p.ann {
                let w = self.ann_at(a, a as *const Expr as usize);
                if !p.star {
                    self.pin(t, &w);
                }
            }
        }
        if let Some(Ty::Fn(w)) = want.map(|t| self.c.r(t)) {
            for (a, b) in w.0.iter().zip(&ps) {
                self.c.flow(a, b);
            }
        }
        let ret = self.insts[i].ret.clone();
        let ty = match self.insts[me].cells.get(&(Rc::as_ptr(f) as usize, 19)) {
            Some(t) => t.clone(),
            None => {
                let t = Ty::Fn(Rc::new((ps, ret)));
                self.insts[me].cells.insert((Rc::as_ptr(f) as usize, 19), t.clone());
                t
            }
        };
        self.visit(i);
        val(E::Closure(i as u32, es), ty)
    }

    // Narrow doors for the other modules.
    pub fn read_slot(&mut self, s: u32, n: &str, sp: Span) -> Val {
        self.get_slot(s, n, sp)
    }
    pub fn nslots(&self) -> u32 {
        self.fx.nslots
    }
    pub fn free_boxed(&self, k: u32) -> bool {
        self.fx.free_boxed.get(k as usize).copied().unwrap_or(true)
    }
    pub fn boxed_slot(&self, s: u32) -> bool {
        self.is_boxed(s)
    }
    pub fn slot_cell_local(&mut self, s: u32) -> u32 {
        self.slot_box(s)
    }
    pub fn dict_parts(&mut self, v: Val, what: &str, out: &mut Vec<St>) -> It {
        self.dict_iter(v, what, out)
    }
    pub fn wrapped(&self, me: usize, addr: usize) -> Option<usize> {
        self.wraps.get(&(me, addr)).copied()
    }
    pub fn new_wrap(&mut self, c: Callee, me: usize, addr: usize, arity: usize) -> usize {
        let ps = (0..arity).map(|_| self.c.fresh()).collect();
        let i = self.new_inst(Kind::Wrap(c), "<function>".into(), vec![], ps, None, Some(me));
        self.wraps.insert((me, addr), i);
        i
    }
    pub fn set_wrap(&mut self, i: usize, c: Callee) {
        self.insts[i].kind = Kind::Wrap(c);
    }
    pub fn wrap_ty(&mut self, me: usize, addr: usize, i: usize) -> Ty {
        if let Some(t) = self.insts[me].cells.get(&(addr, 18)) {
            return t.clone();
        }
        let t = Ty::Fn(Rc::new((self.insts[i].params.clone(), self.insts[i].ret.clone())));
        self.insts[me].cells.insert((addr, 18), t.clone());
        t
    }
    pub fn self_val(&mut self) -> Val {
        self.get_slot(0, "self", Span::default())
    }
    pub fn siblings(&self, f: &Rc<Func>, parent: usize) -> Option<Vec<Ty>> {
        let v = self.by_func.get(&f.id)?;
        v.iter().find(|i| self.insts[**i].parent == Some(parent) && !self.insts[**i].caps.is_empty()).map(|i| self.insts[*i].caps.clone())
    }

    /// Class attributes nobody's `class` statement will set: the library's.
    fn init_statics(&mut self, out: &mut Vec<St>) {
        for c in 0..self.cs.v.len() {
            let Some(d) = self.cs.v[c].decl.clone() else {
                self.class_statics(c, out);
                continue;
            };
            if d.span.s >= self.m.user_len || !self.at_top(&d) {
                self.class_statics(c, out);
            }
        }
    }
    /// Whether the `class` statement is at the top level of the file, or inside one that is.
    fn at_top(&self, d: &Rc<Class>) -> bool {
        fn holds(c: &Rc<Class>, id: u32) -> bool {
            c.id == id || c.inner.iter().any(|c| holds(c, id))
        }
        self.m.body.iter().any(|s| matches!(&s.k, SK::Class(c) if holds(c, d.id)))
    }
    /// Run a class body: its inner classes, then its own attributes.
    fn class_body(&mut self, d: &Rc<Class>, out: &mut Vec<St>) {
        for i in &d.inner {
            self.class_body(i, out);
        }
        if let Some(c) = self.cs.v.iter().position(|k| k.decl.as_ref().is_some_and(|k| k.id == d.id)) {
            self.class_statics(c, out);
        }
    }
    fn class_statics(&mut self, c: usize, out: &mut Vec<St>) {
        {
            let k = &self.cs.v[c];
            let mut auto = 0;
            for (i, (n, e)) in k.statics.iter().enumerate() {
                let (t, g) = self.statics[c][i].clone();
                if k.is_enum {
                    let is_auto = matches!(&e.k, EK::Call(f, ..) if matches!(self.m.builtin(f), Some("auto")));
                    let v = if is_auto { val(E::I(auto + 1), Ty::Int) } else { self.expr(e, None) };
                    if let E::I(i) = v.e {
                        auto = i;
                    }
                    let ft = self.fields[c][1].clone();
                    let e2 = self.slot(v, &ft, e.span);
                    self.flow(&Ty::Class(c as u32), &t, e.span);
                    out.push(St::SetG(g, E::Obj(T_CLASS0 + c as u32, vec![E::S(n.clone()), e2])));
                } else {
                    let v = self.expr(e, Some(&t));
                    let e2 = self.coerce(v, &t, e.span);
                    out.push(St::SetG(g, e2));
                }
            }
        }
    }
}

// ---------------------------------------------------------------- helpers

#[derive(Clone, Debug)]
pub enum Test {
    /// `int`, which also covers bool
    Int,
    List,
    Dict,
    Set,
    Tuple,
    Ty(Ty),
}

/// Does this body return a value anywhere?
fn returns(b: &[Stmt]) -> bool {
    b.iter().any(|s| match &s.k {
        SK::Return(v) => v.is_some(),
        SK::If(_, a, b) | SK::While(_, a, b) | SK::For(_, _, a, b) => returns(a) || returns(b),
        SK::Try(a, h, b, c) => returns(a) || h.iter().any(|h| returns(&h.body)) || returns(b) || returns(c),
        SK::With(_, a) => returns(a),
        SK::Match(_, c) => c.iter().any(|c| returns(&c.body)),
        _ => false,
    })
}

struct PatOut {
    test: E,
    binds: Vec<St>,
    /// Subject type when it matches, and when it does not.
    narrow: Option<Ty>,
    rest: Option<Ty>,
    /// This class can no longer be the subject's.
    full: Option<u32>,
    /// Nothing is left to match.
    all: bool,
}

#[derive(Clone, Debug)]
pub enum Item {
    Val(Val),
    Tup(Vec<Item>),
}
impl Default for Item {
    fn default() -> Item {
        Item::Val(val(E::Null, Ty::Bot))
    }
}
/// The parts of a loop over something.
#[derive(Default)]
pub struct It {
    pub cond: Option<E>,
    /// Runs first in every iteration.
    pub head: Vec<St>,
    /// Filters, each with what to run once it has passed.
    pub guards: Vec<(E, Vec<St>)>,
    pub item: Item,
    pub step: Vec<St>,
    /// No side effects until `head` runs, so it can advance in lock step with others.
    pub plain: bool,
    pub len: Option<E>,
}

pub fn guard(mut head: Vec<St>, guards: Vec<(E, Vec<St>)>, body: Vec<St>) -> Vec<St> {
    let mut b = body;
    for (g, mut st) in guards.into_iter().rev() {
        st.extend(b);
        b = vec![St::If(g, st, vec![])];
    }
    head.extend(b);
    head
}
pub fn block(st: Vec<St>, e: E) -> E {
    if st.is_empty() {
        e
    } else {
        E::Block(st, bx(e))
    }
}
pub fn and(a: E, b: E) -> E {
    match (&a, &b) {
        (E::I(1), _) => b,
        (_, E::I(1)) => a,
        (E::I(0), _) => a,
        _ => E::If(bx(a), bx(b), bx(E::I(0))),
    }
}
pub fn or(a: E, b: E) -> E {
    match (&a, &b) {
        (E::I(0), _) => b,
        (_, E::I(0)) => a,
        (E::I(1), _) => a,
        _ => E::If(bx(a), bx(E::I(1)), bx(b)),
    }
}
/// Cannot run user code or touch a dict.
pub fn pure(e: &Expr) -> bool {
    match &e.k {
        EK::Int(_) | EK::Float(_) | EK::Bool(_) | EK::Str(_) | EK::Name(..) => true,
        EK::Bin(_, a, b) => pure(a) && pure(b),
        EK::Un(_, a) => pure(a),
        _ => false,
    }
}

pub fn is_classmethod(f: &Func) -> bool {
    f.decorators.iter().any(|d| matches!(&d.k, EK::Name(n, _) if &**n == "classmethod"))
}
