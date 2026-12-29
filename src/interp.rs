//! Reference engine: a direct, exact implementation of the semantics. It handles integers of any
//! size, knows every variable's value when something fails, and is the yardstick the native
//! compiler is tested against.
use crate::ast::*;
use crate::classes::*;
use crate::host;
use crate::num::*;
use crate::prelude;
use crate::value::*;
use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{One, Pow, Signed, ToPrimitive, Zero};
use std::cell::{Cell, RefCell};
use std::cmp::Ordering;
use std::collections::{HashMap, VecDeque};
use std::rc::Rc;

pub struct Frame {
    pub l: Vec<V>,
    free: Rc<Vec<V>>,
    f: Rc<Func>,
}

pub struct Tr {
    pub func: Rc<str>,
    pub span: Span,
    pub locals: Vec<(Rc<str>, String)>,
}
pub struct ExcI {
    pub obj: V,
    pub span: Span,
    pub trace: Vec<Tr>,
}
pub enum Stop {
    Exc(Box<ExcI>),
    Exit(i32),
    /// Step budget used up.
    Budget,
}
pub type R<T> = Result<T, Stop>;

enum Flow {
    Next,
    Break,
    Continue,
    Return(V),
}

pub struct Interp {
    pub m: Rc<Module>,
    pub cs: Rc<Classes>,
    pub g: Vec<V>,
    funcs: Vec<V>,
    classes: Vec<V>,
    builtins: Vec<V>,
    statics: Vec<Vec<V>>,
    memo: HashMap<u32, Dict>,
    pub steps: u64,
    pub max_steps: u64,
    depth: usize,
    pub max_depth: usize,
    tries: usize,
    handling: Vec<V>,
    rng: Mt,
}

thread_local! { static CUR: Cell<*mut Interp> = const { Cell::new(std::ptr::null_mut()) }; }
fn cur() -> Option<&'static mut Interp> {
    CUR.with(|c| unsafe { c.get().as_mut() })
}

/// Equality for dict keys, where errors cannot propagate.
pub fn key_eq(a: &V, b: &V) -> bool {
    match cur() {
        Some(i) => i.eq(a, b, Span::default()).unwrap_or(false),
        None => false,
    }
}
pub fn obj_hash(v: &V) -> i64 {
    let (V::Obj(o), Some(i)) = (v, cur()) else { return 0 };
    if let Some((f, ..)) = i.cs.method(o.class, "__hash__") {
        return match i.call_user(&f, &Rc::new(vec![]), vec![v.clone()], vec![], Span::default()) {
            Ok(V::Int(h)) => h,
            _ => 0,
        };
    }
    if i.cs.v[o.class as usize].dataclass {
        return hash_i64(&tuple(o.f.borrow().clone()));
    }
    Rc::as_ptr(o) as *const u8 as i64 >> 4
}

const NOSPAN: Span = Span { s: 0, e: 0 };

impl Interp {
    pub fn new(m: Rc<Module>, cs: Rc<Classes>) -> Interp {
        let fv = |f: FnV| V::Fn(Rc::new(f));
        let none = Rc::new(vec![]);
        Interp {
            g: vec![V::Undef; m.globals.len()],
            funcs: m.funcs.iter().map(|f| fv(FnV::User { f: f.clone(), free: none.clone(), bound: None, defs: none.clone() })).collect(),
            classes: (0..cs.v.len() as u32).map(|i| fv(FnV::Class(i))).collect(),
            builtins: m
                .builtins
                .iter()
                .map(|b| {
                    if prelude::exc_base(b).is_some() {
                        fv(FnV::Class(cs.exc(b)))
                    } else {
                        fv(FnV::Builtin(b.clone()))
                    }
                })
                .collect(),
            statics: vec![],
            memo: HashMap::new(),
            steps: 0,
            max_steps: u64::MAX,
            depth: 0,
            max_depth: 1000,
            tries: 0,
            handling: vec![],
            rng: Mt::new(0x5eed),
            m,
            cs,
        }
    }

    /// Run the top-level code.
    pub fn run_main(&mut self) -> R<()> {
        self.enter();
        let main = self.m.main.clone();
        let n = main.scope.borrow().locals.len();
        let mut fr = Frame { l: vec![V::Undef; n], free: Rc::new(vec![]), f: main.clone() };
        self.init_statics(&mut fr)?;
        match self.block(&main.body, &mut fr) {
            Ok(_) => Ok(()),
            Err(e) => Err(self.traced(e, &fr)),
        }
    }
    pub fn enter(&mut self) {
        CUR.with(|c| c.set(self as *mut _));
    }
    fn init_statics(&mut self, fr: &mut Frame) -> R<()> {
        let cs = self.cs.clone();
        for (ci, c) in cs.v.iter().enumerate() {
            self.statics.push(vec![V::Undef; c.statics.len()]);
            let mut auto = 0;
            for (i, (n, e)) in c.statics.iter().enumerate() {
                let is_auto = matches!(&e.k, EK::Call(f, a, _) if a.is_empty() && matches!(&f.k, EK::Name(n, _) if &**n == "auto"));
                let v = if is_auto { V::Int(auto + 1) } else { self.eval(e, fr)? };
                if let V::Int(i) = v {
                    auto = i;
                }
                self.statics[ci][i] = if c.is_enum {
                    V::Obj(Rc::new(ObjO { class: ci as u32, f: RefCell::new(vec![s(&**n), v]) }))
                } else {
                    v
                };
            }
        }
        Ok(())
    }

    // -------------------------------------------------------------- errors

    pub fn err<T>(&mut self, name: &str, msg: impl Into<String>, span: Span) -> R<T> {
        let class = self.cs.exc(name);
        let obj = V::Obj(Rc::new(ObjO { class, f: RefCell::new(vec![tuple(vec![s(msg.into())])]) }));
        Err(self.raise(obj, span))
    }
    fn host_err<T>(&mut self, e: String, span: Span) -> R<T> {
        let (n, m) = e.split_once(':').unwrap_or(("OSError", &e));
        self.err(n, m, span)
    }
    fn raise(&mut self, obj: V, span: Span) -> Stop {
        Stop::Exc(Box::new(ExcI { obj, span, trace: vec![] }))
    }
    /// Record where a frame was when an error nobody catches passed through it.
    fn traced(&mut self, e: Stop, fr: &Frame) -> Stop {
        if self.tries > 0 {
            return e;
        }
        let Stop::Exc(mut x) = e else { return e };
        if x.trace.len() < 6 {
            let mut locals = vec![];
            let mut add = |me: &mut Self, n: &Rc<str>, v: &V| {
                let v = match v {
                    V::Cell(c) => c.borrow().clone(),
                    v => v.clone(),
                };
                if matches!(v, V::Undef | V::Fn(_)) || locals.len() >= 12 {
                    return;
                }
                let r = me.short(&v);
                locals.push((n.clone(), r));
            };
            if fr.f.id == u32::MAX {
                let m = self.m.clone();
                for (i, n) in m.globals.iter().enumerate() {
                    let v = self.g[i].clone();
                    add(self, n, &v)
                }
            } else {
                let sc = fr.f.scope.borrow();
                for (n, v) in sc.locals.iter().zip(&fr.l) {
                    add(self, n, v)
                }
                for (n, v) in sc.free_names.iter().zip(fr.free.iter()) {
                    add(self, n, v)
                }
            }
            let span = x.trace.last().map_or(x.span, |_| x.span);
            x.trace.push(Tr { func: fr.f.name.clone(), span, locals });
        }
        Stop::Exc(x)
    }
    /// A repr cut to one readable line.
    pub fn short(&mut self, v: &V) -> String {
        let r = match v {
            V::List(l) if l.v.borrow().len() > 40 => {
                let n = l.v.borrow().len();
                let head: Vec<V> = l.v.borrow().iter().take(8).cloned().collect();
                let h = self.repr(&list(head), NOSPAN).unwrap_or_default();
                return format!("{}, ...] ({n} items)", h.trim_end_matches(']'));
            }
            _ => self.repr(v, NOSPAN).unwrap_or_else(|_| "?".into()),
        };
        if r.chars().count() > 90 {
            r.chars().take(87).collect::<String>() + "..."
        } else {
            r
        }
    }
    pub fn exc_text(&mut self, obj: &V) -> (String, String) {
        match obj {
            V::Obj(o) => {
                let n = self.cs.v[o.class as usize].name.to_string();
                let m = self.str(obj, NOSPAN).unwrap_or_default();
                (n, m)
            }
            _ => ("Exception".into(), String::new()),
        }
    }

    // ---------------------------------------------------------- statements

    fn block(&mut self, b: &[Stmt], fr: &mut Frame) -> R<Flow> {
        for s in b {
            match self.stmt(s, fr)? {
                Flow::Next => {}
                f => return Ok(f),
            }
        }
        Ok(Flow::Next)
    }

    fn tick(&mut self) -> R<()> {
        self.steps += 1;
        if self.steps > self.max_steps {
            return Err(Stop::Budget);
        }
        Ok(())
    }

    fn stmt(&mut self, st: &Stmt, fr: &mut Frame) -> R<Flow> {
        self.tick()?;
        match &st.k {
            SK::Expr(e) => {
                self.eval(e, fr)?;
            }
            SK::Assign(ts, v) => {
                let v = self.eval(v, fr)?;
                for t in ts {
                    self.assign(t, v.clone(), fr)?;
                }
            }
            SK::Aug(t, op, v) => self.aug(t, *op, v, fr)?,
            SK::Ann(t, a, v) => {
                if let Some(v) = v {
                    let mut x = self.eval(v, fr)?;
                    if let (V::Int(i), EK::Name(n, _)) = (&x, &a.k) {
                        if &**n == "float" {
                            x = V::Float(*i as f64);
                        }
                    }
                    self.assign(t, x, fr)?;
                }
            }
            SK::If(c, a, b) => {
                let c = self.eval(c, fr)?;
                return if self.truthy(&c, st.span)? { self.block(a, fr) } else { self.block(b, fr) };
            }
            SK::While(c, a, b) => {
                loop {
                    let v = self.eval(c, fr)?;
                    if !self.truthy(&v, c.span)? {
                        return self.block(b, fr);
                    }
                    self.tick()?;
                    match self.block(a, fr)? {
                        Flow::Break => break,
                        Flow::Return(v) => return Ok(Flow::Return(v)),
                        _ => {}
                    }
                }
            }
            SK::For(t, i, a, b) => {
                let it = self.eval(i, fr)?;
                let mut n = 0i64;
                let mut items: Option<std::vec::IntoIter<V>> = None;
                let size = match &it {
                    V::Dict(d) => d.d.borrow().len(),
                    V::Set(d) => d.d.borrow().len(),
                    _ => 0,
                };
                loop {
                    let x = match &it {
                        V::Range(s, st, c) => {
                            if n >= *c {
                                break;
                            }
                            V::Int(s + n * st)
                        }
                        V::List(l) => match l.v.borrow().get(n as usize) {
                            Some(x) => x.clone(),
                            None => break,
                        },
                        _ => {
                            if items.is_none() {
                                items = Some(self.iter(&it, i.span)?.into_iter());
                            }
                            let now = match &it {
                                V::Dict(d) => d.d.borrow().len(),
                                V::Set(d) => d.d.borrow().len(),
                                _ => 0,
                            };
                            if now != size {
                                let k = if matches!(it, V::Set(_)) { "Set" } else { "dictionary" };
                                return self.err("RuntimeError", format!("{k} changed size during iteration"), i.span);
                            }
                            match items.as_mut().unwrap().next() {
                                Some(x) => x,
                                None => break,
                            }
                        }
                    };
                    n += 1;
                    self.tick()?;
                    self.assign(t, x, fr)?;
                    match self.block(a, fr)? {
                        Flow::Break => return Ok(Flow::Next),
                        Flow::Return(v) => return Ok(Flow::Return(v)),
                        _ => {}
                    }
                }
                return self.block(b, fr);
            }
            SK::Def(f, n) => {
                if let EK::Name(_, r) = &n.k {
                    if r.get() == Res::Unresolved {
                        return Ok(Flow::Next);
                    }
                }
                let v = self.closure(f, fr)?;
                let v = if f.decorators.is_empty() { v } else { V::Fn(Rc::new(FnV::Memo(v, RefCell::default()))) };
                self.assign(n, v, fr)?;
            }
            SK::Return(v) => {
                let v = match v {
                    Some(e) => self.eval(e, fr)?,
                    None => V::None,
                };
                return Ok(Flow::Return(v));
            }
            SK::Raise(e) => {
                let v = match e {
                    Some(e) => self.eval(e, fr)?,
                    None => match self.handling.last() {
                        Some(v) => v.clone(),
                        None => return self.err("RuntimeError", "No active exception to reraise", st.span),
                    },
                };
                let v = match &v {
                    V::Fn(f) if matches!(**f, FnV::Class(_)) => self.call(&v, vec![], vec![], st.span)?,
                    _ => v,
                };
                return Err(self.raise(v, st.span));
            }
            SK::Try(b, hs, e, f) => {
                self.tries += !hs.is_empty() as usize;
                let r = self.block(b, fr);
                self.tries -= !hs.is_empty() as usize;
                let r = match r {
                    Ok(Flow::Next) => self.block(e, fr),
                    Err(Stop::Exc(x)) => self.handle(x, hs, fr),
                    r => r,
                };
                if !f.is_empty() {
                    match self.block(f, fr)? {
                        Flow::Next => {}
                        fl => return Ok(fl),
                    }
                }
                return r;
            }
            SK::With(items, b) => {
                let mut open = vec![];
                for (e, t) in items {
                    let v = self.eval(e, fr)?;
                    let x = match &v {
                        V::Obj(o) if self.cs.method(o.class, "__enter__").is_some() => {
                            self.method(&v, "__enter__", vec![], vec![], e.span)?
                        }
                        _ => v.clone(),
                    };
                    if let Some(t) = t {
                        self.assign(t, x, fr)?;
                    }
                    open.push(v);
                }
                let r = self.block(b, fr);
                for v in open.into_iter().rev() {
                    if let V::Obj(o) = &v {
                        if self.cs.method(o.class, "__exit__").is_some() {
                            self.method(&v, "__exit__", vec![V::None, V::None, V::None], vec![], st.span)?;
                        }
                    }
                }
                return r;
            }
            SK::Assert(c, m) => {
                let v = self.eval(c, fr)?;
                if !self.truthy(&v, c.span)? {
                    let msg = match m {
                        Some(m) => {
                            let v = self.eval(m, fr)?;
                            self.str(&v, m.span)?
                        }
                        None => String::new(),
                    };
                    return self.err("AssertionError", msg, c.span);
                }
            }
            SK::Match(e, cs) => {
                let v = self.eval(e, fr)?;
                for c in cs {
                    if self.pat(&c.pat, &v, fr, c.span)? {
                        if let Some(g) = &c.guard {
                            let g = self.eval(g, fr)?;
                            if !self.truthy(&g, c.span)? {
                                continue;
                            }
                        }
                        return self.block(&c.body, fr);
                    }
                }
            }
            SK::Break => return Ok(Flow::Break),
            SK::Continue => return Ok(Flow::Continue),
            SK::Del(v) => {
                for e in v {
                    match &e.k {
                        EK::Index(a, i) => {
                            let (a, i) = (self.eval(a, fr)?, self.eval(i, fr)?);
                            match &a {
                                V::Dict(d) => {
                                    let r = d.d.borrow_mut().remove(&i);
                                    if r.is_none() {
                                        return self.key_error(&i, e.span);
                                    }
                                }
                                V::List(l) => {
                                    let n = l.v.borrow().len();
                                    let k = self.index(&i, n, "list", e.span)?;
                                    l.v.borrow_mut().remove(k);
                                }
                                _ => return self.err("TypeError", "object doesn't support item deletion", e.span),
                            }
                        }
                        EK::Slice(a, x, y, z) => {
                            let a = self.eval(a, fr)?;
                            if let V::List(l) = &a {
                                let n = l.v.borrow().len();
                                let (s, st, c) = self.slice(x, y, z, n, fr)?;
                                let kill: std::collections::HashSet<i64> = (0..c).map(|k| s + k * st).collect();
                                let mut i = -1;
                                l.v.borrow_mut().retain(|_| {
                                    i += 1;
                                    !kill.contains(&i)
                                });
                            }
                        }
                        _ => self.assign(e, V::Undef, fr)?,
                    }
                }
            }
            _ => {}
        }
        Ok(Flow::Next)
    }

    fn handle(&mut self, x: Box<ExcI>, hs: &[Handler], fr: &mut Frame) -> R<Flow> {
        let V::Obj(o) = &x.obj else { return Err(Stop::Exc(x)) };
        for h in hs {
            let mut hit = h.types.is_empty();
            for t in &h.types {
                if let V::Fn(f) = self.eval(t, fr)? {
                    if let FnV::Class(c) = *f {
                        hit |= self.cs.is_sub(o.class, c);
                    }
                }
            }
            if hit {
                if let Some(n) = &h.name {
                    self.assign(n, x.obj.clone(), fr)?;
                }
                self.handling.push(x.obj.clone());
                let r = self.block(&h.body, fr);
                self.handling.pop();
                return r;
            }
        }
        Err(Stop::Exc(x))
    }

    fn closure(&mut self, f: &Rc<Func>, fr: &mut Frame) -> R<V> {
        let mut defs = vec![];
        if f.params.iter().any(|p| p.default.is_some()) {
            for p in &f.params {
                defs.push(match &p.default {
                    Some(d) => self.eval(d, fr)?,
                    None => V::Undef,
                });
            }
        }
        let sc = f.scope.borrow();
        let free = sc
            .captures
            .iter()
            .zip(&sc.free_boxed)
            .map(|(c, boxed)| match c {
                Res::Local(i) => {
                    let s = &mut fr.l[*i as usize];
                    if *boxed && !matches!(s, V::Cell(_)) {
                        *s = V::Cell(Rc::new(RefCell::new(s.clone())));
                    }
                    s.clone()
                }
                Res::Free(i) => fr.free[*i as usize].clone(),
                _ => V::Undef,
            })
            .collect();
        Ok(V::Fn(Rc::new(FnV::User { f: f.clone(), free: Rc::new(free), bound: None, defs: Rc::new(defs) })))
    }

    fn assign(&mut self, t: &Expr, v: V, fr: &mut Frame) -> R<()> {
        match &t.k {
            EK::Name(_, r) => match r.get() {
                Res::Local(i) => match &mut fr.l[i as usize] {
                    V::Cell(c) => *c.borrow_mut() = v,
                    s => *s = v,
                },
                Res::Free(i) => {
                    if let V::Cell(c) = &fr.free[i as usize] {
                        *c.borrow_mut() = v
                    }
                }
                Res::Global(i) => self.g[i as usize] = v,
                _ => {}
            },
            EK::Tuple(ts) | EK::List(ts) => {
                let mut xs = self.iter(&v, t.span)?;
                if let Some(si) = ts.iter().position(|x| matches!(x.k, EK::Star(_))) {
                    if xs.len() + 1 < ts.len() {
                        let m = format!("not enough values to unpack (expected at least {}, got {})", ts.len() - 1, xs.len());
                        return self.err("ValueError", m, t.span);
                    }
                    let tail = xs.split_off(xs.len() - (ts.len() - 1 - si));
                    let mid = xs.split_off(si);
                    for (t, x) in ts.iter().zip(xs) {
                        self.assign(t, x, fr)?;
                    }
                    if let EK::Star(n) = &ts[si].k {
                        self.assign(n, list(mid), fr)?;
                    }
                    for (t, x) in ts[si + 1..].iter().zip(tail) {
                        self.assign(t, x, fr)?;
                    }
                    return Ok(());
                }
                if xs.len() != ts.len() {
                    let m = if xs.len() > ts.len() {
                        format!("too many values to unpack (expected {})", ts.len())
                    } else {
                        format!("not enough values to unpack (expected {}, got {})", ts.len(), xs.len())
                    };
                    return self.err("ValueError", m, t.span);
                }
                for (t, x) in ts.iter().zip(xs) {
                    self.assign(t, x, fr)?;
                }
            }
            EK::Index(a, i) => {
                let a = self.eval(a, fr)?;
                let i = self.eval(i, fr)?;
                self.set_item(&a, i, v, t.span)?;
            }
            EK::Slice(a, x, y, z) => {
                let a = self.eval(a, fr)?;
                let V::List(l) = &a else { return self.err("TypeError", "object does not support slice assignment", t.span) };
                let xs = self.iter(&v, t.span)?;
                let n = l.v.borrow().len();
                let (s, st, c) = self.slice(x, y, z, n, fr)?;
                let mut lv = l.v.borrow_mut();
                if st == 1 {
                    let tail = lv.split_off(s as usize);
                    lv.extend(xs);
                    lv.extend(tail.into_iter().skip(c as usize));
                } else {
                    if xs.len() as i64 != c {
                        drop(lv);
                        let m = format!("attempt to assign sequence of size {} to extended slice of size {c}", xs.len());
                        return self.err("ValueError", m, t.span);
                    }
                    for (k, x) in xs.into_iter().enumerate() {
                        lv[(s + k as i64 * st) as usize] = x;
                    }
                }
            }
            EK::Attr(o, n) => {
                let ov = self.eval(o, fr)?;
                self.set_attr(&ov, n, v, t.span)?;
            }
            _ => {}
        }
        Ok(())
    }
    fn set_attr(&mut self, ov: &V, n: &str, v: V, span: Span) -> R<()> {
        match ov {
            V::Obj(o) => {
                if self.cs.v[o.class as usize].frozen {
                    return self.err("AttributeError", format!("cannot assign to field '{n}'"), span);
                }
                if let Some(i) = self.cs.field(o.class, n) {
                    o.f.borrow_mut()[i] = v;
                    return Ok(());
                }
            }
            V::Fn(f) => {
                if let FnV::Class(c) = **f {
                    if let Some((c, i)) = self.cs.static_var(c, n) {
                        self.statics[c as usize][i] = v;
                        return Ok(());
                    }
                }
            }
            _ => {}
        }
        let ty = self.type_name(ov);
        self.err("AttributeError", format!("'{ty}' object has no attribute '{n}'"), span)
    }
    fn set_item(&mut self, a: &V, i: V, v: V, span: Span) -> R<()> {
        match a {
            V::List(l) => {
                let n = l.v.borrow().len();
                let k = self.index(&i, n, "list assignment", span)?;
                l.v.borrow_mut()[k] = v;
                Ok(())
            }
            V::Dict(d) => {
                self.hashable(&i, span)?;
                d.d.borrow_mut().insert(i, v);
                Ok(())
            }
            V::Obj(_) => self.method(a, "__setitem__", vec![i, v], vec![], span).map(|_| ()),
            _ => {
                let t = self.type_name(a);
                self.err("TypeError", format!("'{t}' object does not support item assignment"), span)
            }
        }
    }

    fn aug(&mut self, t: &Expr, op: Op, v: &Expr, fr: &mut Frame) -> R<()> {
        let sp = t.span.to(v.span);
        // Evaluate the target's pieces once.
        let (base, key) = match &t.k {
            EK::Index(a, i) => (Some(self.eval(a, fr)?), Some(self.eval(i, fr)?)),
            EK::Attr(a, _) if self.m.res(t).is_none() => (Some(self.eval(a, fr)?), None),
            _ => (None, None),
        };
        let old = match (&t.k, &base, &key) {
            (_, Some(a), Some(i)) => self.get_item(a, i, t.span)?,
            (EK::Attr(_, n), Some(a), _) => self.attr(a, n, t.span)?,
            _ => self.eval(t, fr)?,
        };
        let r = self.eval(v, fr)?;
        let new = match (&old, op) {
            (V::List(l), Op::Add) => {
                let xs = self.iter(&r, v.span)?;
                l.v.borrow_mut().extend(xs);
                old.clone()
            }
            (V::Set(a), Op::BitOr | Op::BitAnd | Op::Sub | Op::BitXor) if !a.frozen => {
                let n = self.bin(op, &old, &r, sp)?;
                if let V::Set(n) = n {
                    let d = n.d.borrow().clone();
                    *a.d.borrow_mut() = d;
                }
                old.clone()
            }
            (V::Dict(a), Op::BitOr) => {
                self.dict_update(a, &r, sp)?;
                old.clone()
            }
            (V::Obj(o), _) => {
                let nm = format!("__i{}", &dunder(op)[2..]);
                if self.cs.method(o.class, &nm).is_some() {
                    self.method(&old, &nm, vec![r], vec![], sp)?
                } else {
                    self.bin(op, &old, &r, sp)?
                }
            }
            _ => self.bin(op, &old, &r, sp)?,
        };
        match (&t.k, base, key) {
            (_, Some(a), Some(i)) => self.set_item(&a, i, new, t.span),
            (EK::Attr(_, n), Some(a), _) => self.set_attr(&a, n, new, t.span),
            _ => self.assign(t, new, fr),
        }
    }

    fn pat(&mut self, p: &Pat, v: &V, fr: &mut Frame, sp: Span) -> R<bool> {
        Ok(match p {
            Pat::Wild => true,
            Pat::Star(_) => true,
            Pat::Bind(e) => {
                self.assign(e, v.clone(), fr)?;
                true
            }
            Pat::Lit(e) | Pat::Value(e) => {
                let x = self.eval(e, fr)?;
                match x {
                    V::None | V::Bool(_) => same(&x, v),
                    _ => self.eq(&x, v, sp)?,
                }
            }
            Pat::Or(ps) => {
                for p in ps {
                    if self.pat(p, v, fr, sp)? {
                        return Ok(true);
                    }
                }
                false
            }
            Pat::As(p, e) => {
                if !self.pat(p, v, fr, sp)? {
                    return Ok(false);
                }
                self.assign(e, v.clone(), fr)?;
                true
            }
            Pat::Seq(ps, star) => {
                let xs: Vec<V> = match v {
                    V::List(l) => l.v.borrow().iter().cloned().collect(),
                    V::Tuple(t) => t.to_vec(),
                    _ => return Ok(false),
                };
                match star {
                    None => {
                        if xs.len() != ps.len() {
                            return Ok(false);
                        }
                        for (p, x) in ps.iter().zip(&xs) {
                            if !self.pat(p, x, fr, sp)? {
                                return Ok(false);
                            }
                        }
                    }
                    Some(si) => {
                        let after = ps.len() - 1 - si;
                        if xs.len() < ps.len() - 1 {
                            return Ok(false);
                        }
                        for (p, x) in ps[..*si].iter().zip(&xs) {
                            if !self.pat(p, x, fr, sp)? {
                                return Ok(false);
                            }
                        }
                        for (p, x) in ps[si + 1..].iter().zip(&xs[xs.len() - after..]) {
                            if !self.pat(p, x, fr, sp)? {
                                return Ok(false);
                            }
                        }
                        if let Pat::Star(Some(n)) = &ps[*si] {
                            self.assign(n, list(xs[*si..xs.len() - after].to_vec()), fr)?;
                        }
                    }
                }
                true
            }
            Pat::Class(c, pos, kw) => {
                let cv = self.eval(c, fr)?;
                if !self.is_instance(v, &cv, sp)? {
                    return Ok(false);
                }
                if let V::Obj(o) = v {
                    let names: Vec<Rc<str>> = self.cs.v[o.class as usize].init_fields.iter().map(|f| f.name.clone()).collect();
                    for (p, n) in pos.iter().zip(&names) {
                        let x = self.attr(v, n, sp)?;
                        if !self.pat(p, &x, fr, sp)? {
                            return Ok(false);
                        }
                    }
                    for (n, p) in kw {
                        let x = self.attr(v, n, sp)?;
                        if !self.pat(p, &x, fr, sp)? {
                            return Ok(false);
                        }
                    }
                } else if let Some(p) = pos.first() {
                    return self.pat(p, v, fr, sp);
                }
                true
            }
            Pat::Map(ps) => {
                let V::Dict(d) = v else { return Ok(false) };
                for (k, p) in ps {
                    let k = self.eval(k, fr)?;
                    let x = d.d.borrow().get(&k).cloned();
                    match x {
                        Some(x) => {
                            if !self.pat(p, &x, fr, sp)? {
                                return Ok(false);
                            }
                        }
                        None => return Ok(false),
                    }
                }
                true
            }
        })
    }

    // --------------------------------------------------------- expressions

    fn load(&mut self, r: Res, n: &str, fr: &Frame, sp: Span) -> R<V> {
        let v = match r {
            Res::Local(i) => &fr.l[i as usize],
            Res::Free(i) => &fr.free[i as usize],
            Res::Global(i) => &self.g[i as usize],
            Res::Func(i) => &self.funcs[i as usize],
            Res::Class(i) => &self.classes[i as usize],
            Res::Builtin(i) => &self.builtins[i as usize],
            _ => &V::Undef,
        };
        let v = match v {
            V::Cell(c) => c.borrow().clone(),
            v => v.clone(),
        };
        if let V::Undef = v {
            return self.err("NameError", format!("`{n}` is used before it is given a value"), sp);
        }
        if let (Res::Builtin(_), V::Fn(f)) = (r, &v) {
            if let FnV::Builtin(b) = &**f {
                if let Some(c) = self.constant(b) {
                    return Ok(c);
                }
            }
        }
        Ok(v)
    }
    fn constant(&mut self, b: &str) -> Option<V> {
        Some(match b {
            "math.pi" => V::Float(std::f64::consts::PI),
            "math.e" => V::Float(std::f64::consts::E),
            "math.tau" => V::Float(std::f64::consts::TAU),
            "math.inf" => V::Float(f64::INFINITY),
            "math.nan" => V::Float(f64::NAN),
            "sys.maxsize" => V::Int(i64::MAX),
            "sys.argv" => list(host::with(|h| h.argv.clone()).into_iter().map(s).collect::<Vec<_>>()),
            "sys.stdin" => {
                let t = host::with(|h| h.read_all());
                V::File(Rc::new(FileO { path: "<stdin>".into(), mode: b'r', text: RefCell::new(t), pos: Cell::new(0) }))
            }
            "__name__" => s("__main__"),
            _ if b.starts_with("string.") => s(string_const(b)?),
            _ => return None,
        })
    }

    pub fn eval(&mut self, e: &Expr, fr: &mut Frame) -> R<V> {
        Ok(match &e.k {
            EK::Name(n, r) => return self.load(r.get(), n, fr, e.span),
            EK::Int(i) => V::Int(*i),
            EK::Float(f) => V::Float(*f),
            EK::Str(x) => s(&**x),
            EK::Bool(b) => V::Bool(*b),
            EK::None | EK::Ellipsis => V::None,
            EK::BigInt(b) => big(b.parse().unwrap()),
            EK::Bin(op, a, b) => {
                let a = self.eval(a, fr)?;
                let b = self.eval(b, fr)?;
                return self.bin(*op, &a, &b, e.span);
            }
            EK::Un(op, a) => {
                let v = self.eval(a, fr)?;
                return self.un(*op, v, e.span);
            }
            EK::And(v) | EK::Or(v) => {
                let want = matches!(e.k, EK::Or(_));
                for (i, x) in v.iter().enumerate() {
                    let r = self.eval(x, fr)?;
                    if i + 1 == v.len() || self.truthy(&r, x.span)? == want {
                        return Ok(r);
                    }
                }
                V::None
            }
            EK::Cmp(a, v) => {
                let mut l = self.eval(a, fr)?;
                for (op, b) in v {
                    let r = self.eval(b, fr)?;
                    if !self.cmp(*op, &l, &r, e.span)? {
                        return Ok(V::Bool(false));
                    }
                    l = r;
                }
                V::Bool(true)
            }
            EK::IfExp(c, a, b) => {
                let c = self.eval(c, fr)?;
                return if self.truthy(&c, e.span)? { self.eval(a, fr) } else { self.eval(b, fr) };
            }
            EK::Index(a, i) => {
                let av = self.eval(a, fr)?;
                let i = self.eval(i, fr)?;
                return self.get_item(&av, &i, e.span);
            }
            EK::Slice(a, x, y, z) => {
                let a = self.eval(a, fr)?;
                let n = match &a {
                    V::Str(s) => s.len(),
                    V::List(l) => l.v.borrow().len(),
                    V::Tuple(t) => t.len(),
                    V::Range(_, _, n) => *n as usize,
                    _ => {
                        let t = self.type_name(&a);
                        return self.err("TypeError", format!("'{t}' object is not sliceable"), e.span);
                    }
                };
                let (st, step, c) = self.slice(x, y, z, n, fr)?;
                let ix = (0..c).map(|k| (st + k * step) as usize);
                match &a {
                    V::Str(t) if t.ascii && step == 1 => s(&t.s[st as usize..(st + c) as usize]),
                    V::Str(t) => {
                        let ch: Vec<char> = t.s.chars().collect();
                        s(ix.map(|i| ch[i]).collect::<String>())
                    }
                    V::List(l) => {
                        let l = l.v.borrow();
                        list(ix.map(|i| l[i].clone()).collect::<Vec<_>>())
                    }
                    V::Tuple(t) => tuple(ix.map(|i| t[i].clone()).collect()),
                    V::Range(a, s, _) => V::Range(a + st * s, s * step, c),
                    _ => V::None,
                }
            }
            EK::List(v) => list(self.items(v, fr)?),
            EK::Tuple(v) => tuple(self.items(v, fr)?),
            EK::Set(v) => {
                let mut d = Dict::default();
                for x in self.items(v, fr)? {
                    self.hashable(&x, e.span)?;
                    d.insert(x, V::None);
                }
                set(d)
            }
            EK::Dict(v) => {
                let mut d = Dict::default();
                for (k, x) in v {
                    match k {
                        Some(k) => {
                            let k = self.eval(k, fr)?;
                            self.hashable(&k, e.span)?;
                            let x = self.eval(x, fr)?;
                            d.insert(k, x);
                        }
                        None => {
                            if let V::Dict(o) = self.eval(x, fr)? {
                                o.d.borrow().iter().for_each(|(k, v)| d.insert(k.clone(), v.clone()))
                            }
                        }
                    }
                }
                dict(d)
            }
            EK::FStr(ps) => s(self.fstr(ps, fr)?),
            EK::Comp(kind, a, b, fs) => {
                let mut out = vec![];
                let mut d = Dict::default();
                self.comp(fs, 0, fr, &mut |me, fr| {
                    let x = me.eval(a, fr)?;
                    match kind {
                        CompKind::List | CompKind::Gen => out.push(x),
                        _ => {
                            me.hashable(&x, a.span)?;
                            let v = match b {
                                Some(b) => me.eval(b, fr)?,
                                None => V::None,
                            };
                            d.insert(x, v)
                        }
                    }
                    Ok(true)
                })?;
                match kind {
                    CompKind::List => list(out),
                    CompKind::Gen => V::Iter(Rc::new(RefCell::new(out.into_iter()))),
                    CompKind::Set => set(d),
                    CompKind::Dict => dict(d),
                }
            }
            EK::Lambda(f) => self.closure(f, fr)?,
            EK::Walrus(t, v) => {
                let v = self.eval(v, fr)?;
                self.assign(t, v.clone(), fr)?;
                v
            }
            EK::Attr(a, n) => {
                if let Some(r) = self.m.res(e) {
                    return self.load(r, n, fr, e.span);
                }
                let v = self.eval(a, fr)?;
                return self.attr(&v, n, e.span);
            }
            EK::Call(f, args, kw) => return self.call_expr(e, f, args, kw, fr),
            EK::Star(_) => return self.err("TypeError", "can't use starred expression here", e.span),
        })
    }

    fn items(&mut self, v: &[Expr], fr: &mut Frame) -> R<Vec<V>> {
        let mut o = Vec::with_capacity(v.len());
        for x in v {
            if let EK::Star(i) = &x.k {
                let i = self.eval(i, fr)?;
                o.extend(self.iter(&i, x.span)?);
            } else {
                o.push(self.eval(x, fr)?);
            }
        }
        Ok(o)
    }

    /// Run a comprehension, calling `f` for each element until it returns false.
    fn comp(&mut self, fs: &[CompFor], k: usize, fr: &mut Frame, f: &mut dyn FnMut(&mut Self, &mut Frame) -> R<bool>) -> R<bool> {
        if k == fs.len() {
            return f(self, fr);
        }
        let c = &fs[k];
        let it = self.eval(&c.iter, fr)?;
        let mut n = 0;
        let mut items = None;
        loop {
            let x = if let V::Range(s, st, cnt) = it {
                if n >= cnt {
                    break;
                }
                n += 1;
                V::Int(s + (n - 1) * st)
            } else {
                if items.is_none() {
                    items = Some(self.iter(&it, c.iter.span)?.into_iter());
                }
                match items.as_mut().unwrap().next() {
                    Some(x) => x,
                    None => break,
                }
            };
            self.tick()?;
            // A fresh cell per iteration is not Python: closures share the variable.
            self.assign(&c.target, x, fr)?;
            let mut ok = true;
            for i in &c.ifs {
                let v = self.eval(i, fr)?;
                if !self.truthy(&v, i.span)? {
                    ok = false;
                    break;
                }
            }
            if ok && !self.comp(fs, k + 1, fr, f)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn fstr(&mut self, ps: &[FPart], fr: &mut Frame) -> R<String> {
        let mut o = String::new();
        for p in ps {
            match p {
                FPart::Lit(l) => o.push_str(l),
                FPart::Val(e, conv, spec, dbg) => {
                    let v = self.eval(e, fr)?;
                    if let Some(d) = dbg {
                        o.push_str(d);
                    }
                    let v = match conv {
                        'r' => s(self.repr(&v, e.span)?),
                        's' => s(self.str(&v, e.span)?),
                        _ if dbg.is_some() && spec.is_none() => s(self.repr(&v, e.span)?),
                        _ => v,
                    };
                    let sp = match spec {
                        Some(x) => self.fstr(x, fr)?,
                        None => String::new(),
                    };
                    o.push_str(&self.format(&v, &sp, e.span)?);
                }
            }
        }
        Ok(o)
    }
    fn format(&mut self, v: &V, spec: &str, sp: Span) -> R<String> {
        if spec.is_empty() {
            return self.str(v, sp);
        }
        let r = parse_spec(spec).and_then(|f| match v {
            V::Int(i) => fmt_int(&f, &BigInt::from(*i)),
            V::Big(b) => fmt_int(&f, b),
            V::Bool(b) if f.ty != '\0' => fmt_int(&f, &BigInt::from(*b as i64)),
            V::Float(x) => fmt_float(&f, *x),
            V::Str(s) => fmt_str(&f, &s.s),
            V::Bool(b) => fmt_int(&f, &BigInt::from(*b as i64)),
            _ => Err("unsupported format string passed to __format__".into()),
        });
        match r {
            Ok(s) => Ok(s),
            Err(m) => self.err(if m.starts_with("unsup") { "TypeError" } else { "ValueError" }, m, sp),
        }
    }

    fn slice(&mut self, x: &Option<Box<Expr>>, y: &Option<Box<Expr>>, z: &Option<Box<Expr>>, n: usize, fr: &mut Frame) -> R<(i64, i64, i64)> {
        let mut g = |me: &mut Self, e: &Option<Box<Expr>>| -> R<Option<i64>> {
            Ok(match e {
                None => None,
                Some(e) => match me.eval(e, fr)? {
                    V::Int(i) => Some(i),
                    V::Bool(b) => Some(b as i64),
                    V::None => None,
                    V::Big(b) => Some(if b.is_negative() { i64::MIN } else { i64::MAX }),
                    _ => return me.err("TypeError", "slice indices must be integers or None", e.span),
                },
            })
        };
        let (a, b, c) = (g(self, x)?, g(self, y)?, g(self, z)?);
        let st = c.unwrap_or(1);
        if st == 0 {
            return self.err("ValueError", "slice step cannot be zero", z.as_ref().unwrap().span);
        }
        Ok(slice_ix(n as i64, a, b, st))
    }
    fn index(&mut self, i: &V, n: usize, what: &str, sp: Span) -> R<usize> {
        let k = match i {
            V::Int(i) => *i,
            V::Bool(b) => *b as i64,
            V::Big(_) => return self.err("IndexError", "cannot fit 'int' into an index-sized integer", sp),
            _ => {
                let t = self.type_name(i);
                let w = what.split(' ').next().unwrap();
                return self.err("TypeError", format!("{w} indices must be integers or slices, not {t}"), sp);
            }
        };
        let j = if k < 0 { k + n as i64 } else { k };
        if j < 0 || j >= n as i64 {
            return self.err("IndexError", format!("{what} index out of range"), sp);
        }
        Ok(j as usize)
    }
    fn key_error<T>(&mut self, k: &V, sp: Span) -> R<T> {
        let class = self.cs.exc("KeyError");
        let obj = V::Obj(Rc::new(ObjO { class, f: RefCell::new(vec![tuple(vec![k.clone()])]) }));
        Err(self.raise(obj, sp))
    }
    fn hashable(&mut self, k: &V, sp: Span) -> R<()> {
        let bad = match k {
            V::List(_) | V::Dict(_) => true,
            V::Set(s) => !s.frozen,
            V::Tuple(t) => {
                for x in t.iter() {
                    self.hashable(x, sp)?;
                }
                false
            }
            V::Obj(o) => {
                let c = &self.cs.v[o.class as usize];
                (c.dataclass && !c.frozen || self.cs.method(o.class, "__eq__").is_some())
                    && self.cs.method(o.class, "__hash__").is_none()
                    && !c.is_enum
            }
            _ => false,
        };
        if bad {
            let t = self.type_name(k);
            return self.err("TypeError", format!("unhashable type: '{t}'"), sp);
        }
        Ok(())
    }
    pub fn get_item(&mut self, a: &V, i: &V, sp: Span) -> R<V> {
        match a {
            V::List(l) => {
                let n = l.v.borrow().len();
                let what = if l.deque { "deque" } else { "list" };
                let k = self.index(i, n, what, sp)?;
                let v = l.v.borrow()[k].clone();
                Ok(v)
            }
            V::Str(t) => {
                let k = self.index(i, t.len(), "string", sp)?;
                Ok(s(t.at(k).to_string()))
            }
            V::Tuple(t) => {
                let k = self.index(i, t.len(), "tuple", sp)?;
                Ok(t[k].clone())
            }
            V::Dict(d) => {
                let v = d.d.borrow().get(i).cloned();
                if let Some(v) = v {
                    return Ok(v);
                }
                self.hashable(i, sp)?;
                match d.kind {
                    DK::Counter => Ok(V::Int(0)),
                    DK::Default if !matches!(d.factory, V::None) => {
                        let v = self.call(&d.factory.clone(), vec![], vec![], sp)?;
                        d.d.borrow_mut().insert(i.clone(), v.clone());
                        Ok(v)
                    }
                    _ => self.key_error(i, sp),
                }
            }
            V::Range(s, st, n) => {
                let k = self.index(i, *n as usize, "range object", sp)?;
                Ok(V::Int(s + k as i64 * st))
            }
            V::Obj(_) => self.method(a, "__getitem__", vec![i.clone()], vec![], sp),
            V::Fn(f) => {
                if let FnV::Class(c) = **f {
                    if let (true, V::Str(n)) = (self.cs.v[c as usize].is_enum, i) {
                        if let Some((c, k)) = self.cs.static_var(c, &n.s) {
                            return Ok(self.statics[c as usize][k].clone());
                        }
                        return self.key_error(i, sp);
                    }
                }
                self.err("TypeError", "object is not subscriptable", sp)
            }
            _ => {
                let t = self.type_name(a);
                self.err("TypeError", format!("'{t}' object is not subscriptable"), sp)
            }
        }
    }

    pub fn attr(&mut self, v: &V, n: &str, sp: Span) -> R<V> {
        match v {
            V::Obj(o) => {
                if let Some(i) = self.cs.field(o.class, n) {
                    let x = o.f.borrow()[i].clone();
                    if !matches!(x, V::Undef) {
                        return Ok(x);
                    }
                }
                if let Some((f, k, c)) = self.cs.method(o.class, n) {
                    let bound = match k {
                        MKind::Static => None,
                        MKind::Class => Some(self.classes[c as usize].clone()),
                        MKind::Property => return self.call_user(&f, &Rc::new(vec![]), vec![v.clone()], vec![], sp),
                        MKind::Normal => Some(v.clone()),
                    };
                    return Ok(V::Fn(Rc::new(FnV::User { f, free: Rc::new(vec![]), bound, defs: Rc::new(vec![]) })));
                }
                if let Some((c, i)) = self.cs.static_var(o.class, n) {
                    return Ok(self.statics[c as usize][i].clone());
                }
                if n == "__class__" {
                    return Ok(self.classes[o.class as usize].clone());
                }
            }
            V::Fn(f) => {
                if n == "__name__" {
                    return Ok(s(match &**f {
                        FnV::Class(c) => self.cs.v[*c as usize].name.to_string(),
                        FnV::User { f, .. } => f.name.to_string(),
                        FnV::Builtin(b) => b.to_string(),
                        FnV::Method(_, n) => n.to_string(),
                        _ => "function".into(),
                    }));
                }
                if let FnV::Class(c) = **f {
                    if let Some((c, i)) = self.cs.static_var(c, n) {
                        return Ok(self.statics[c as usize][i].clone());
                    }
                    if let Some((f, k, _)) = self.cs.method(c, n) {
                        let bound = (k == MKind::Class).then(|| v.clone());
                        return Ok(V::Fn(Rc::new(FnV::User { f, free: Rc::new(vec![]), bound, defs: Rc::new(vec![]) })));
                    }
                }
                if matches!(&**f, FnV::Builtin(_)) {
                    return Ok(V::Fn(Rc::new(FnV::Builtin(format!(".{n}").into()))));
                }
            }
            _ => return Ok(V::Fn(Rc::new(FnV::Method(v.clone(), n.into())))),
        }
        let t = self.type_name(v);
        self.err("AttributeError", format!("'{t}' object has no attribute '{n}'"), sp)
    }

    pub fn type_name(&self, v: &V) -> String {
        match v {
            V::None => "NoneType",
            V::Bool(_) => "bool",
            V::Int(_) | V::Big(_) => "int",
            V::Float(_) => "float",
            V::Str(_) => "str",
            V::List(l) => {
                if l.deque {
                    "deque"
                } else {
                    "list"
                }
            }
            V::Tuple(_) => "tuple",
            V::Dict(d) => match d.kind {
                DK::Plain => "dict",
                DK::Default => "defaultdict",
                DK::Counter => "Counter",
            },
            V::Set(s) => {
                if s.frozen {
                    "frozenset"
                } else {
                    "set"
                }
            }
            V::Range(..) => "range",
            V::Obj(o) => return self.cs.v[o.class as usize].name.to_string(),
            V::Fn(f) => match &**f {
                FnV::Class(_) => "type",
                FnV::Builtin(_) => "builtin_function_or_method",
                _ => "function",
            },
            V::Iter(_) => "generator",
            V::File(_) => "file",
            V::Undef | V::Cell(_) => "undefined",
        }
        .into()
    }

    // --------------------------------------------------------------- calls

    fn call_expr(&mut self, e: &Expr, f: &Expr, args: &[Expr], kw: &[(Rc<str>, Expr)], fr: &mut Frame) -> R<V> {
        // Forms that need the expression, not its value.
        if let Some(b) = self.m.clone().builtin(f) {
            if let ("any" | "all" | "next", Some(Expr { k: EK::Comp(CompKind::Gen, a, _, fs), .. })) = (b, args.first()) {
                let mut hit = None;
                self.comp(fs, 0, fr, &mut |me, fr| {
                    let v = me.eval(a, fr)?;
                    let stop = match b {
                        "any" => me.truthy(&v, a.span)?,
                        "all" => !me.truthy(&v, a.span)?,
                        _ => true,
                    };
                    if stop {
                        hit = Some(v)
                    }
                    Ok(!stop)
                })?;
                return Ok(match (b, hit) {
                    ("any", h) => V::Bool(h.is_some()),
                    ("all", h) => V::Bool(h.is_none()),
                    (_, Some(v)) => v,
                    _ => match args.get(1) {
                        Some(d) => return self.eval(d, fr),
                        None => return self.err("StopIteration", "", e.span),
                    },
                });
            }
        }
        if let EK::Attr(o, n) = &f.k {
            // super().method(...)
            if let EK::Call(sf, ..) = &o.k {
                if self.m.builtin(sf) == Some("super") {
                    let me = match fr.l.first() {
                        Some(V::Cell(c)) => c.borrow().clone(),
                        Some(v) => v.clone(),
                        None => V::None,
                    };
                    let cls = self.cs.owner.get(&fr.f.id).copied().unwrap_or(0);
                    let base = self.cs.v[cls as usize].base;
                    let a = self.items(args, fr)?;
                    let k = self.kwargs(kw, fr)?;
                    if let Some(b) = base {
                        if let Some((f, ..)) = self.cs.method(b, n) {
                            let mut v = vec![me];
                            v.extend(a);
                            return self.call_user(&f, &Rc::new(vec![]), v, k, e.span);
                        }
                        if &**n == "__init__" {
                            self.default_init(b, &me, a, k, e.span)?;
                            return Ok(V::None);
                        }
                        if &**n == "__str__" || &**n == "__repr__" {
                            return Ok(s(self.exc_str(&me, e.span)?));
                        }
                    }
                    if &**n == "__init__" {
                        return Ok(V::None);
                    }
                    return self.err("AttributeError", format!("'super' object has no attribute '{n}'"), e.span);
                }
            }
            if self.m.res(f).is_none() {
                let ov = self.eval(o, fr)?;
                let a = self.items(args, fr)?;
                let k = self.kwargs(kw, fr)?;
                return self.method(&ov, n, a, k, e.span);
            }
        }
        let fv = self.eval(f, fr)?;
        let a = self.items(args, fr)?;
        let k = self.kwargs(kw, fr)?;
        self.call(&fv, a, k, e.span)
    }
    fn kwargs(&mut self, kw: &[(Rc<str>, Expr)], fr: &mut Frame) -> R<Vec<(Rc<str>, V)>> {
        kw.iter().map(|(n, e)| Ok((n.clone(), self.eval(e, fr)?))).collect()
    }

    pub fn call(&mut self, f: &V, args: Vec<V>, kw: Vec<(Rc<str>, V)>, sp: Span) -> R<V> {
        let V::Fn(fv) = f else {
            if let V::Obj(_) = f {
                return self.method(f, "__call__", args, kw, sp);
            }
            let t = self.type_name(f);
            return self.err("TypeError", format!("'{t}' object is not callable"), sp);
        };
        match &**fv {
            FnV::User { f, free, bound, defs } => {
                let args = match bound {
                    Some(b) => {
                        let mut v = vec![b.clone()];
                        v.extend(args);
                        v
                    }
                    None => args,
                };
                if !f.decorators.is_empty() && bound.is_none() && self.is_memo(f) {
                    let key = tuple(args.clone());
                    self.hashable(&key, sp)?;
                    if let Some(v) = self.memo.get(&f.id).and_then(|m| m.get(&key)) {
                        return Ok(v.clone());
                    }
                    let v = self.call_with(f, free, defs, args, kw, sp)?;
                    self.memo.entry(f.id).or_default().insert(key, v.clone());
                    return Ok(v);
                }
                self.call_with(f, free, defs, args, kw, sp)
            }
            FnV::Memo(g, m) => {
                let key = tuple(args.clone());
                self.hashable(&key, sp)?;
                if let Some(v) = m.borrow().get(&key) {
                    return Ok(v.clone());
                }
                let FnV::User { f, free, defs, .. } = (match g {
                    V::Fn(g) => &**g,
                    _ => unreachable!(),
                }) else {
                    unreachable!()
                };
                let v = self.call_with(f, free, defs, args, kw, sp)?;
                m.borrow_mut().insert(key, v.clone());
                Ok(v)
            }
            FnV::Class(c) => self.construct(*c, args, kw, sp),
            FnV::Builtin(b) => {
                let b = b.clone();
                if let Some(m) = b.strip_prefix('.') {
                    let mut a = args;
                    if a.is_empty() {
                        return self.err("TypeError", "method needs an argument", sp);
                    }
                    let recv = a.remove(0);
                    return self.method(&recv, m, a, kw, sp);
                }
                self.builtin(&b, args, kw, sp)
            }
            FnV::Method(r, n) => self.method(r, n, args, kw, sp),
            FnV::CmpKey(_) => Ok(V::None),
        }
    }
    fn is_memo(&self, f: &Func) -> bool {
        fn nm(d: &Expr) -> &str {
            match &d.k {
                EK::Name(n, _) | EK::Attr(_, n) => n,
                EK::Call(f, ..) => nm(f),
                _ => "",
            }
        }
        f.decorators.iter().any(|d| matches!(nm(d), "cache" | "lru_cache"))
    }

    pub fn call_user(&mut self, f: &Rc<Func>, free: &Rc<Vec<V>>, args: Vec<V>, kw: Vec<(Rc<str>, V)>, sp: Span) -> R<V> {
        self.call_with(f, free, &[], args, kw, sp)
    }
    fn call_with(&mut self, f: &Rc<Func>, free: &Rc<Vec<V>>, defs: &[V], args: Vec<V>, kw: Vec<(Rc<str>, V)>, sp: Span) -> R<V> {
        self.tick()?;
        if self.depth >= self.max_depth {
            return self.err("RecursionError", "maximum recursion depth exceeded", sp);
        }
        let nl = f.scope.borrow().locals.len();
        let mut fr = Frame { l: Vec::with_capacity(nl), free: free.clone(), f: f.clone() };
        let np = f.params.len();
        let star = f.params.iter().position(|p| p.star);
        let npos = star.unwrap_or(f.params.iter().position(|p| p.kwonly).unwrap_or(np));
        let na = args.len();
        if na > npos && star.is_none() {
            let m = format!("{}() takes {npos} positional argument{} but {na} {} given", f.name, if npos == 1 { "" } else { "s" }, if na == 1 { "was" } else { "were" });
            return self.err("TypeError", m, sp);
        }
        let mut it = args.into_iter();
        fr.l.extend(it.by_ref().take(npos));
        fr.l.resize(nl.max(np), V::Undef);
        if let Some(i) = star {
            fr.l[i] = tuple(it.collect());
        }
        for (n, v) in kw {
            match f.params.iter().position(|p| p.name == n && !p.star) {
                Some(i) if matches!(fr.l[i], V::Undef) => fr.l[i] = v,
                Some(_) => return self.err("TypeError", format!("{}() got multiple values for argument '{n}'", f.name), sp),
                None => return self.err("TypeError", format!("{}() got an unexpected keyword argument '{n}'", f.name), sp),
            }
        }
        for (i, p) in f.params.iter().enumerate() {
            if let V::Undef = fr.l[i] {
                match &p.default {
                    Some(_) if !defs.is_empty() => fr.l[i] = defs[i].clone(),
                    Some(d) => {
                        // Defaults are evaluated in the defining scope; only constants and globals reach here.
                        let mut outer = Frame { l: vec![], free: Rc::new(vec![]), f: f.clone() };
                        fr.l[i] = self.eval(d, &mut outer)?
                    }
                    None if p.star => fr.l[i] = tuple(vec![]),
                    None => {
                        return self.err("TypeError", format!("{}() missing 1 required positional argument: '{}'", f.name, p.name), sp)
                    }
                }
            }
            if let (V::Int(k), Some(Expr { k: EK::Name(n, _), .. })) = (&fr.l[i], &p.ann) {
                if &**n == "float" {
                    fr.l[i] = V::Float(*k as f64);
                }
            }
        }
        self.depth += 1;
        let r = self.block(&f.body, &mut fr);
        self.depth -= 1;
        match r {
            Ok(Flow::Return(v)) => {
                if let (V::Int(k), Some(Expr { k: EK::Name(n, _), .. })) = (&v, &f.ret) {
                    if &**n == "float" {
                        return Ok(V::Float(*k as f64));
                    }
                }
                Ok(v)
            }
            Ok(_) => Ok(V::None),
            Err(e) => {
                let mut e = self.traced(e, &fr);
                if let Stop::Exc(x) = &mut e {
                    // the next frame up failed at this call
                    if self.tries == 0 {
                        x.span = sp;
                    }
                }
                Err(e)
            }
        }
    }

    fn construct(&mut self, c: u32, args: Vec<V>, kw: Vec<(Rc<str>, V)>, sp: Span) -> R<V> {
        let cs = self.cs.clone();
        let ci = &cs.v[c as usize];
        if ci.is_enum {
            for v in self.statics[c as usize].clone() {
                let x = self.attr(&v, "value", sp)?;
                if self.eq(&x, &args[0], sp)? {
                    return Ok(v);
                }
            }
            let r = self.repr(&args[0], sp)?;
            return self.err("ValueError", format!("{r} is not a valid {}", ci.name), sp);
        }
        let o = V::Obj(Rc::new(ObjO { class: c, f: RefCell::new(vec![V::Undef; ci.fields.len()]) }));
        if let Some((f, ..)) = cs.method(c, "__init__") {
            if ci.is_exc {
                self.set_attr(&o, "args", tuple(args.clone()), sp)?;
            }
            let mut v = vec![o.clone()];
            v.extend(args);
            self.call_user(&f, &Rc::new(vec![]), v, kw, sp)?;
        } else {
            self.default_init(c, &o, args, kw, sp)?;
        }
        Ok(o)
    }
    /// Constructor behaviour of a class without `__init__`.
    fn default_init(&mut self, c: u32, o: &V, args: Vec<V>, kw: Vec<(Rc<str>, V)>, sp: Span) -> R<()> {
        let cs = self.cs.clone();
        let ci = &cs.v[c as usize];
        let V::Obj(obj) = o else { return Ok(()) };
        if let Some((f, ..)) = cs.method(c, "__init__") {
            let mut v = vec![o.clone()];
            v.extend(args);
            return self.call_user(&f, &Rc::new(vec![]), v, kw, sp).map(|_| ());
        }
        if ci.is_exc {
            obj.f.borrow_mut()[0] = tuple(args);
            return Ok(());
        }
        if !ci.dataclass {
            if !args.is_empty() || !kw.is_empty() {
                return self.err("TypeError", format!("{}() takes no arguments", ci.name), sp);
            }
            return Ok(());
        }
        let nf = ci.init_fields.len();
        if args.len() > nf {
            let m = format!("{}.__init__() takes {} positional arguments but {} were given", ci.name, nf + 1, args.len() + 1);
            return self.err("TypeError", m, sp);
        }
        let mut vals: Vec<Option<V>> = args.into_iter().map(Some).collect();
        vals.resize(nf, None);
        for (n, v) in kw {
            match ci.init_fields.iter().position(|f| f.name == n) {
                Some(i) => vals[i] = Some(v),
                None => {
                    return self.err("TypeError", format!("{}.__init__() got an unexpected keyword argument '{n}'", ci.name), sp)
                }
            }
        }
        for (f, v) in ci.init_fields.iter().zip(vals) {
            let v = match (v, &f.default) {
                (Some(v), _) => v,
                (None, Some(d)) => {
                    let mut fr = Frame { l: vec![], free: Rc::new(vec![]), f: self.m.main.clone() };
                    if let Some(x) = default_factory(d) {
                        let g = self.eval(x, &mut fr)?;
                        self.call(&g, vec![], vec![], sp)?
                    } else {
                        self.eval(field_default(d).unwrap_or(d), &mut fr)?
                    }
                }
                _ => {
                    return self.err("TypeError", format!("{}.__init__() missing 1 required positional argument: '{}'", ci.name, f.name), sp)
                }
            };
            let v = match (&v, &f.ann) {
                (V::Int(k), Some(Expr { k: EK::Name(n, _), .. })) if &**n == "float" => V::Float(*k as f64),
                _ => v,
            };
            let i = cs.field(c, &f.name).unwrap();
            obj.f.borrow_mut()[i] = v;
        }
        if let Some((f, ..)) = cs.method(c, "__post_init__") {
            self.call_user(&f, &Rc::new(vec![]), vec![o.clone()], vec![], sp)?;
        }
        Ok(())
    }

    // ----------------------------------------------------------- operators

    pub fn truthy(&mut self, v: &V, sp: Span) -> R<bool> {
        Ok(match v {
            V::None | V::Undef => false,
            V::Bool(b) => *b,
            V::Int(i) => *i != 0,
            V::Float(f) => *f != 0.0,
            V::Str(s) => !s.s.is_empty(),
            V::List(l) => !l.v.borrow().is_empty(),
            V::Tuple(t) => !t.is_empty(),
            V::Dict(d) => d.d.borrow().len() > 0,
            V::Set(d) => d.d.borrow().len() > 0,
            V::Range(_, _, n) => *n > 0,
            V::Obj(o) => {
                if self.cs.method(o.class, "__bool__").is_some() {
                    let r = self.method(v, "__bool__", vec![], vec![], sp)?;
                    return self.truthy(&r, sp);
                }
                if self.cs.method(o.class, "__len__").is_some() {
                    let r = self.method(v, "__len__", vec![], vec![], sp)?;
                    return self.truthy(&r, sp);
                }
                true
            }
            _ => true,
        })
    }

    fn un(&mut self, op: UnOp, v: V, sp: Span) -> R<V> {
        if op == UnOp::Not {
            return Ok(V::Bool(!self.truthy(&v, sp)?));
        }
        let v = if let V::Bool(b) = v { V::Int(b as i64) } else { v };
        Ok(match (op, &v) {
            (UnOp::Neg, V::Int(i)) => i.checked_neg().map(V::Int).unwrap_or_else(|| big(-BigInt::from(*i))),
            (UnOp::Neg, V::Big(b)) => big(-(**b).clone()),
            (UnOp::Neg, V::Float(f)) => V::Float(-f),
            (UnOp::Pos, V::Int(_) | V::Big(_) | V::Float(_)) => v,
            (UnOp::Inv, V::Int(i)) => V::Int(!i),
            (UnOp::Inv, V::Big(b)) => big(-(**b).clone() - 1),
            (UnOp::Neg, V::Obj(_)) => return self.method(&v, "__neg__", vec![], vec![], sp),
            _ => {
                let t = self.type_name(&v);
                let o = match op {
                    UnOp::Neg => "-",
                    UnOp::Pos => "+",
                    _ => "~",
                };
                return self.err("TypeError", format!("bad operand type for unary {o}: '{t}'"), sp);
            }
        })
    }

    pub fn bin(&mut self, op: Op, a: &V, b: &V, sp: Span) -> R<V> {
        use V::*;
        match (a, b) {
            (Int(x), Int(y)) => return self.int_op(op, *x, *y, sp),
            (Float(x), Float(y)) => return self.float_op(op, *x, *y, sp),
            (Float(x), Int(y)) => return self.float_op(op, *x, *y as f64, sp),
            (Int(x), Float(y)) => return self.float_op(op, *x as f64, *y, sp),
            (Bool(x), Bool(y)) if matches!(op, Op::BitAnd | Op::BitOr | Op::BitXor) => {
                return Ok(Bool(match op {
                    Op::BitAnd => x & y,
                    Op::BitOr => x | y,
                    _ => x ^ y,
                }))
            }
            (Bool(x), _) if matches!(b, Int(_) | Float(_) | Bool(_) | Big(_)) => return self.bin(op, &Int(*x as i64), b, sp),
            (_, Bool(y)) if matches!(a, Int(_) | Float(_) | Big(_)) => return self.bin(op, a, &Int(*y as i64), sp),
            (Big(_), Int(_) | Big(_)) | (Int(_), Big(_)) => {
                let (x, y) = (to_big(a), to_big(b));
                return self.big_op(op, x, y, sp);
            }
            (Big(x), Float(y)) => return self.float_op(op, big_to_f64(x), *y, sp),
            (Float(x), Big(y)) => return self.float_op(op, *x, big_to_f64(y), sp),
            (Str(x), Str(y)) if op == Op::Add => {
                let mut o = String::with_capacity(x.s.len() + y.s.len());
                o.push_str(&x.s);
                o.push_str(&y.s);
                return Ok(s(o));
            }
            (Str(x), Int(n)) | (Int(n), Str(x)) if op == Op::Mul => return Ok(s(x.s.repeat((*n).max(0) as usize))),
            (Str(x), _) if op == Op::Mod => return self.percent(&x.s, b, sp),
            (List(x), List(y)) if op == Op::Add => {
                let mut v = x.v.borrow().clone();
                v.extend(y.v.borrow().iter().cloned());
                return Ok(list(v));
            }
            (Tuple(x), Tuple(y)) if op == Op::Add => {
                return Ok(tuple(x.iter().chain(y.iter()).cloned().collect()));
            }
            (List(x), Int(n)) | (Int(n), List(x)) if op == Op::Mul => {
                let x = x.v.borrow();
                let mut v = VecDeque::with_capacity(x.len() * (*n).max(0) as usize);
                for _ in 0..*n {
                    v.extend(x.iter().cloned())
                }
                return Ok(list(v));
            }
            (Tuple(x), Int(n)) | (Int(n), Tuple(x)) if op == Op::Mul => {
                return Ok(tuple((0..*n).flat_map(|_| x.iter().cloned()).collect()))
            }
            (Set(x), Set(y)) => {
                let (p, q) = (x.d.borrow(), y.d.borrow());
                let mut d = value_dict();
                match op {
                    Op::BitOr => p.iter().chain(q.iter()).for_each(|(k, _)| d.insert(k.clone(), None)),
                    Op::BitAnd => p.iter().filter(|(k, _)| q.has(k)).for_each(|(k, _)| d.insert(k.clone(), None)),
                    Op::Sub => p.iter().filter(|(k, _)| !q.has(k)).for_each(|(k, _)| d.insert(k.clone(), None)),
                    Op::BitXor => {
                        p.iter().filter(|(k, _)| !q.has(k)).for_each(|(k, _)| d.insert(k.clone(), None));
                        q.iter().filter(|(k, _)| !p.has(k)).for_each(|(k, _)| d.insert(k.clone(), None));
                    }
                    _ => return self.bad_op(op, a, b, sp),
                }
                return Ok(Set(Rc::new(SetO { d: RefCell::new(d), frozen: x.frozen })));
            }
            (Dict(x), Dict(y)) if op == Op::BitOr => {
                let mut d = x.d.borrow().clone();
                y.d.borrow().iter().for_each(|(k, v)| d.insert(k.clone(), v.clone()));
                return Ok(dict(d));
            }
            (Dict(x), Dict(y)) if x.kind == DK::Counter && y.kind == DK::Counter && matches!(op, Op::Add | Op::Sub) => {
                let mut d = value_dict();
                let keys: Vec<V> = x.d.borrow().keys().into_iter().chain(y.d.borrow().keys()).collect();
                for k in keys {
                    let g = |m: &DictO| m.d.borrow().get(&k).cloned().unwrap_or(Int(0));
                    let v = self.bin(op, &g(x), &g(y), sp)?;
                    if matches!(v, Int(i) if i > 0) {
                        d.insert(k, v);
                    }
                }
                return Ok(Dict(Rc::new(DictO { d: RefCell::new(d), kind: DK::Counter, factory: None })));
            }
            (Obj(o), _) if self.cs.method(o.class, dunder(op)).is_some() => {
                return self.method(a, dunder(op), vec![b.clone()], vec![], sp)
            }
            (_, Obj(o)) => {
                let r = format!("__r{}", &dunder(op)[2..]);
                if self.cs.method(o.class, &r).is_some() {
                    return self.method(b, &r, vec![a.clone()], vec![], sp);
                }
            }
            _ => {}
        }
        self.bad_op(op, a, b, sp)
    }
    fn bad_op<T>(&mut self, op: Op, a: &V, b: &V, sp: Span) -> R<T> {
        let (x, y) = (self.type_name(a), self.type_name(b));
        let m = if op == Op::Add && x == "str" {
            format!("can only concatenate str (not \"{y}\") to str")
        } else {
            let o = if op == Op::Pow { "** or pow()" } else { op.sym() };
            format!("unsupported operand type(s) for {o}: '{x}' and '{y}'")
        };
        self.err("TypeError", m, sp)
    }

    fn int_op(&mut self, op: Op, a: i64, b: i64, sp: Span) -> R<V> {
        let r = match op {
            Op::Add => a.checked_add(b),
            Op::Sub => a.checked_sub(b),
            Op::Mul => a.checked_mul(b),
            Op::FloorDiv | Op::Mod | Op::Div if b == 0 => {
                return self.err("ZeroDivisionError", "division by zero", sp);
            }
            Op::Div => return Ok(V::Float(true_div(a, b))),
            Op::FloorDiv => idiv(a, b),
            Op::Mod => Some(imod(a, b)),
            Op::BitAnd => Some(a & b),
            Op::BitOr => Some(a | b),
            Op::BitXor => Some(a ^ b),
            Op::Shl | Op::Shr if b < 0 => return self.err("ValueError", "negative shift count", sp),
            Op::Shr => Some(a >> b.min(63)),
            Op::Shl => (b < 63 && (a << b) >> b == a).then(|| a << b),
            Op::Pow => {
                if b < 0 {
                    if a == 0 {
                        return self.err("ZeroDivisionError", "zero to a negative power", sp);
                    }
                    return Ok(V::Float((a as f64).powf(b as f64)));
                }
                u32::try_from(b).ok().and_then(|e| a.checked_pow(e))
            }
        };
        match r {
            Some(v) => Ok(V::Int(v)),
            None => self.big_op(op, a.into(), b.into(), sp),
        }
    }
    fn big_op(&mut self, op: Op, a: BigInt, b: BigInt, sp: Span) -> R<V> {
        Ok(big(match op {
            Op::Add => a + b,
            Op::Sub => a - b,
            Op::Mul => a * b,
            Op::Div | Op::FloorDiv | Op::Mod if b.is_zero() => {
                return self.err("ZeroDivisionError", "division by zero", sp);
            }
            Op::Div => return Ok(V::Float(big_div(&a, &b))),
            Op::FloorDiv => a.div_floor(&b),
            Op::Mod => a.mod_floor(&b),
            Op::BitAnd => a & b,
            Op::BitOr => a | b,
            Op::BitXor => a ^ b,
            Op::Shl | Op::Shr => {
                let Some(n) = b.to_usize().filter(|n| *n < 1 << 32) else {
                    return self.err("OverflowError", "too many digits in integer", sp);
                };
                if op == Op::Shl {
                    a << n
                } else {
                    a >> n
                }
            }
            Op::Pow => {
                if b.is_negative() {
                    return Ok(V::Float(big_to_f64(&a).powf(big_to_f64(&b))));
                }
                let n = b.to_u64().unwrap_or(u64::MAX);
                if a.bits().saturating_mul(n) > 1 << 32 && !a.is_one() && !a.is_zero() {
                    return self.err("OverflowError", "integer result is too large", sp);
                }
                a.pow(n)
            }
        }))
    }
    fn float_op(&mut self, op: Op, a: f64, b: f64, sp: Span) -> R<V> {
        Ok(V::Float(match op {
            Op::Add => a + b,
            Op::Sub => a - b,
            Op::Mul => a * b,
            Op::Div | Op::FloorDiv | Op::Mod if b == 0.0 => {
                return self.err("ZeroDivisionError", "division by zero", sp);
            }
            Op::Div => a / b,
            Op::FloorDiv => ffloordiv(a, b),
            Op::Mod => fmod(a, b),
            Op::Pow => {
                if a == 0.0 && b < 0.0 {
                    return self.err("ZeroDivisionError", "zero to a negative power", sp);
                }
                if a < 0.0 && b.fract() != 0.0 && b.is_finite() {
                    return self.err("ValueError", "a negative number to a fractional power is complex, which is not supported", sp);
                }
                let r = a.powf(b);
                if r.is_infinite() && a.is_finite() && b.is_finite() {
                    return self.err("OverflowError", "(34, 'Numerical result out of range')", sp);
                }
                r
            }
            _ => return self.bad_op(op, &V::Float(a), &V::Float(b), sp),
        }))
    }
    /// `"%d %s" % x`
    fn percent(&mut self, f: &str, v: &V, sp: Span) -> R<V> {
        let args = match v {
            V::Tuple(t) => t.to_vec(),
            v => vec![v.clone()],
        };
        let mut it = args.into_iter();
        let mut o = String::new();
        let mut c = f.chars().peekable();
        while let Some(x) = c.next() {
            if x != '%' {
                o.push(x);
                continue;
            }
            if c.peek() == Some(&'%') {
                c.next();
                o.push('%');
                continue;
            }
            let mut spec = String::new();
            let mut left = false;
            while let Some(k) = c.peek().copied() {
                if k == '-' {
                    left = true;
                } else if k.is_ascii_digit() || matches!(k, '.' | '+' | ' ' | '#') {
                    spec.push(k)
                } else {
                    break;
                }
                c.next();
            }
            let t = c.next().unwrap_or('s');
            let Some(a) = it.next() else { return self.err("TypeError", "not enough arguments for format string", sp) };
            let al = if left { "<" } else { ">" };
            let r = match t {
                's' | 'r' => {
                    let t = if t == 'r' { self.repr(&a, sp)? } else { self.str(&a, sp)? };
                    self.format(&s(t), &format!("{al}{spec}"), sp)?
                }
                'd' | 'i' => {
                    let a = self.builtin("int", vec![a], vec![], sp)?;
                    let z = if spec.starts_with('0') { "" } else { al };
                    self.format(&a, &format!("{z}{spec}d"), sp)?
                }
                _ => {
                    let z = if spec.starts_with('0') || spec.starts_with('+') { "" } else { al };
                    self.format(&a, &format!("{z}{spec}{t}"), sp)?
                }
            };
            o.push_str(&r);
        }
        Ok(s(o))
    }

    pub fn eq(&mut self, a: &V, b: &V, sp: Span) -> R<bool> {
        Ok(match (a, b) {
            (V::Int(x), V::Int(y)) => x == y,
            (V::Str(x), V::Str(y)) => x.s == y.s,
            (V::None, V::None) => true,
            (V::Bool(x), _) if !matches!(b, V::Bool(_)) => return self.eq(&V::Int(*x as i64), b, sp),
            (_, V::Bool(y)) if !matches!(a, V::Bool(_)) => return self.eq(a, &V::Int(*y as i64), sp),
            (V::Bool(x), V::Bool(y)) => x == y,
            (V::Float(x), V::Float(y)) => x == y,
            (V::Float(x), V::Int(y)) | (V::Int(y), V::Float(x)) => cmp_if(*y, *x) == Some(Ordering::Equal),
            (V::Big(x), V::Big(y)) => x == y,
            (V::Big(x), V::Float(y)) | (V::Float(y), V::Big(x)) => big_to_f64(x) == *y,
            (V::List(x), V::List(y)) => {
                if Rc::ptr_eq(x, y) {
                    return Ok(true);
                }
                if x.v.borrow().len() != y.v.borrow().len() {
                    return Ok(false);
                }
                let (x, y) = (x.v.borrow().clone(), y.v.borrow().clone());
                for (p, q) in x.iter().zip(&y) {
                    if !same(p, q) && !self.eq(p, q, sp)? {
                        return Ok(false);
                    }
                }
                true
            }
            (V::Tuple(x), V::Tuple(y)) => {
                if x.len() != y.len() {
                    return Ok(false);
                }
                for (p, q) in x.iter().zip(y.iter()) {
                    if !same(p, q) && !self.eq(p, q, sp)? {
                        return Ok(false);
                    }
                }
                true
            }
            (V::Dict(x), V::Dict(y)) => {
                if x.d.borrow().len() != y.d.borrow().len() {
                    return Ok(false);
                }
                let es: Vec<(V, V)> = x.d.borrow().iter().cloned().collect();
                for (k, v) in es {
                    let o = y.d.borrow().get(&k).cloned();
                    match o {
                        Some(o) if self.eq(&v, &o, sp)? => {}
                        _ => return Ok(false),
                    }
                }
                true
            }
            (V::Set(x), V::Set(y)) => {
                let (x, y) = (x.d.borrow(), y.d.borrow());
                x.len() == y.len() && x.iter().all(|(k, _)| y.has(k))
            }
            (V::Range(a, s, n), V::Range(b, t, m)) => n == m && (*n == 0 || (a == b && (*n == 1 || s == t))),
            (V::Obj(x), _) => {
                if self.cs.method(x.class, "__eq__").is_some() {
                    let r = self.method(a, "__eq__", vec![b.clone()], vec![], sp)?;
                    return self.truthy(&r, sp);
                }
                match b {
                    V::Obj(y) if Rc::ptr_eq(x, y) => true,
                    V::Obj(y) if x.class == y.class && self.cs.v[x.class as usize].dataclass => {
                        let (p, q) = (tuple(x.f.borrow().clone()), tuple(y.f.borrow().clone()));
                        return self.eq(&p, &q, sp);
                    }
                    V::Obj(y) if self.cs.method(y.class, "__eq__").is_some() && x.class != y.class => {
                        let r = self.method(b, "__eq__", vec![a.clone()], vec![], sp)?;
                        return self.truthy(&r, sp);
                    }
                    _ => false,
                }
            }
            _ => same(a, b),
        })
    }

    /// Ordering for `<` and friends; `None` when NaN is involved.
    pub fn order(&mut self, a: &V, b: &V, op: &str, sp: Span) -> R<Option<Ordering>> {
        Ok(match (a, b) {
            (V::Int(x), V::Int(y)) => Some(x.cmp(y)),
            (V::Str(x), V::Str(y)) => Some(x.s.cmp(&y.s)),
            (V::Bool(x), _) if !matches!(b, V::Bool(_)) => return self.order(&V::Int(*x as i64), b, op, sp),
            (_, V::Bool(y)) if !matches!(a, V::Bool(_)) => return self.order(a, &V::Int(*y as i64), op, sp),
            (V::Bool(x), V::Bool(y)) => Some(x.cmp(y)),
            (V::Float(x), V::Float(y)) => x.partial_cmp(y),
            (V::Int(x), V::Float(y)) => cmp_if(*x, *y),
            (V::Float(x), V::Int(y)) => cmp_if(*y, *x).map(|o| o.reverse()),
            (V::Big(_) | V::Int(_), V::Big(_) | V::Int(_)) => Some(to_big(a).cmp(&to_big(b))),
            (V::Big(x), V::Float(y)) => big_to_f64(x).partial_cmp(y),
            (V::Float(x), V::Big(y)) => x.partial_cmp(&big_to_f64(y)),
            (V::List(x), V::List(y)) => {
                let (x, y): (Vec<V>, Vec<V>) = (x.v.borrow().iter().cloned().collect(), y.v.borrow().iter().cloned().collect());
                return self.order_seq(&x, &y, op, sp);
            }
            (V::Tuple(x), V::Tuple(y)) => return self.order_seq(x, y, op, sp),
            (V::Set(x), V::Set(y)) => {
                let (x, y) = (x.d.borrow(), y.d.borrow());
                let sub = x.iter().all(|(k, _)| y.has(k));
                let sup = y.iter().all(|(k, _)| x.has(k));
                match (sub, sup) {
                    (true, true) => Some(Ordering::Equal),
                    (true, _) => Some(Ordering::Less),
                    (_, true) => Some(Ordering::Greater),
                    _ => None,
                }
            }
            (V::Obj(x), V::Obj(y)) if self.cs.v[x.class as usize].ordered && x.class == y.class => {
                let (p, q) = (x.f.borrow().clone(), y.f.borrow().clone());
                return self.order_seq(&p, &q, op, sp);
            }
            (V::Obj(x), _) => {
                let c = x.class;
                let ask = |me: &mut Self, m: &str, l: &V, r: &V| -> R<Option<bool>> {
                    let has = matches!(l, V::Obj(o) if me.cs.method(o.class, m).is_some());
                    if !has {
                        return Ok(None);
                    }
                    let v = me.method(l, m, vec![r.clone()], vec![], sp)?;
                    Ok(Some(me.truthy(&v, sp)?))
                };
                let _ = c;
                match op {
                    "<" | ">" => {
                        let (d, r) = if op == "<" { ("__lt__", "__gt__") } else { ("__gt__", "__lt__") };
                        let yes = if op == "<" { Ordering::Less } else { Ordering::Greater };
                        if let Some(t) = ask(self, d, a, b)? {
                            return Ok(Some(if t { yes } else { yes.reverse() }));
                        }
                        if let Some(t) = ask(self, r, b, a)? {
                            return Ok(Some(if t { yes } else { yes.reverse() }));
                        }
                    }
                    _ => {
                        let (d, r) = if op == "<=" { ("__le__", "__ge__") } else { ("__ge__", "__le__") };
                        let no = if op == "<=" { Ordering::Greater } else { Ordering::Less };
                        if let Some(t) = ask(self, d, a, b)? {
                            return Ok(Some(if t { Ordering::Equal } else { no }));
                        }
                        if let Some(t) = ask(self, r, b, a)? {
                            return Ok(Some(if t { Ordering::Equal } else { no }));
                        }
                        // total_ordering
                        if let Some(t) = ask(self, "__lt__", a, b)? {
                            if t {
                                return Ok(Some(Ordering::Less));
                            }
                            return Ok(Some(if self.eq(a, b, sp)? { Ordering::Equal } else { Ordering::Greater }));
                        }
                    }
                }
                return self.bad_cmp(a, b, op, sp);
            }
            _ => return self.bad_cmp(a, b, op, sp),
        })
    }
    fn bad_cmp<T>(&mut self, a: &V, b: &V, op: &str, sp: Span) -> R<T> {
        let (x, y) = (self.type_name(a), self.type_name(b));
        self.err("TypeError", format!("'{op}' not supported between instances of '{x}' and '{y}'"), sp)
    }
    fn order_seq(&mut self, x: &[V], y: &[V], op: &str, sp: Span) -> R<Option<Ordering>> {
        for (p, q) in x.iter().zip(y) {
            if !self.eq(p, q, sp)? {
                return self.order(p, q, op, sp);
            }
        }
        Ok(Some(x.len().cmp(&y.len())))
    }
    fn cmp(&mut self, op: CmpOp, a: &V, b: &V, sp: Span) -> R<bool> {
        Ok(match op {
            CmpOp::Eq => self.eq(a, b, sp)?,
            CmpOp::Ne => {
                if let V::Obj(o) = a {
                    if self.cs.method(o.class, "__ne__").is_some() {
                        let r = self.method(a, "__ne__", vec![b.clone()], vec![], sp)?;
                        return self.truthy(&r, sp);
                    }
                }
                !self.eq(a, b, sp)?
            }
            CmpOp::Is => same(a, b),
            CmpOp::IsNot => !same(a, b),
            CmpOp::In => self.contains(b, a, sp)?,
            CmpOp::NotIn => !self.contains(b, a, sp)?,
            _ => {
                let o = self.order(a, b, op.sym(), sp)?;
                match (o, op) {
                    (None, _) => false,
                    (Some(o), CmpOp::Lt) => o == Ordering::Less,
                    (Some(o), CmpOp::Le) => o != Ordering::Greater,
                    (Some(o), CmpOp::Gt) => o == Ordering::Greater,
                    (Some(o), _) => o != Ordering::Less,
                }
            }
        })
    }
    fn contains(&mut self, c: &V, x: &V, sp: Span) -> R<bool> {
        Ok(match c {
            V::Str(t) => match x {
                V::Str(x) => t.s.contains(&*x.s),
                _ => {
                    let ty = self.type_name(x);
                    return self.err("TypeError", format!("'in <string>' requires string as left operand, not {ty}"), sp);
                }
            },
            V::Dict(d) => {
                self.hashable(x, sp)?;
                let r = d.d.borrow().has(x);
                r
            }
            V::Set(d) => {
                self.hashable(x, sp)?;
                let r = d.d.borrow().has(x);
                r
            }
            V::Range(s, st, n) => match x {
                V::Int(i) => {
                    let d = i - s;
                    d % st == 0 && (0..*n).contains(&(d / st))
                }
                _ => false,
            },
            V::Obj(o) if self.cs.method(o.class, "__contains__").is_some() => {
                let r = self.method(c, "__contains__", vec![x.clone()], vec![], sp)?;
                return self.truthy(&r, sp);
            }
            _ => {
                for y in self.iter(c, sp)? {
                    if same(&y, x) || self.eq(&y, x, sp)? {
                        return Ok(true);
                    }
                }
                false
            }
        })
    }

    /// Everything an iterable yields.
    pub fn iter(&mut self, v: &V, sp: Span) -> R<Vec<V>> {
        Ok(match v {
            V::List(l) => l.v.borrow().iter().cloned().collect(),
            V::Tuple(t) => t.to_vec(),
            V::Str(t) => t.s.chars().map(|c| s(c.to_string())).collect(),
            V::Dict(d) => d.d.borrow().keys(),
            V::Set(d) => d.d.borrow().keys(),
            V::Range(s, st, n) => {
                self.steps += *n as u64;
                if self.steps > self.max_steps {
                    return Err(Stop::Budget);
                }
                (0..*n).map(|i| V::Int(s + i * st)).collect()
            }
            V::Iter(i) => i.borrow_mut().by_ref().collect(),
            V::File(f) => {
                let t = f.text.borrow();
                let r = t[f.pos.get()..].split_inclusive('\n').map(s).collect();
                f.pos.set(t.len());
                r
            }
            V::Fn(f) => {
                if let FnV::Class(c) = **f {
                    if self.cs.v[c as usize].is_enum {
                        return Ok(self.statics[c as usize].clone());
                    }
                }
                return self.err("TypeError", "'type' object is not iterable", sp);
            }
            V::Obj(o) if self.cs.method(o.class, "__iter__").is_some() => {
                let it = self.method(v, "__iter__", vec![], vec![], sp)?;
                if let V::Obj(o2) = &it {
                    if self.cs.method(o2.class, "__next__").is_some() {
                        let mut out = vec![];
                        loop {
                            self.tries += 1;
                            let r = self.method(&it, "__next__", vec![], vec![], sp);
                            self.tries -= 1;
                            match r {
                                Ok(v) => out.push(v),
                                Err(Stop::Exc(x)) if self.exc_text(&x.obj).0 == "StopIteration" => return Ok(out),
                                Err(e) => return Err(e),
                            }
                        }
                    }
                }
                return self.iter(&it, sp);
            }
            _ => {
                let t = self.type_name(v);
                return self.err("TypeError", format!("'{t}' object is not iterable"), sp);
            }
        })
    }

    fn is_instance(&mut self, v: &V, t: &V, sp: Span) -> R<bool> {
        match t {
            V::Tuple(ts) => {
                for t in ts.iter() {
                    if self.is_instance(v, t, sp)? {
                        return Ok(true);
                    }
                }
                Ok(false)
            }
            V::None => Ok(matches!(v, V::None)),
            V::Fn(f) => Ok(match &**f {
                FnV::Class(c) => matches!(v, V::Obj(o) if self.cs.is_sub(o.class, *c)),
                FnV::Builtin(b) => match &**b {
                    "int" => matches!(v, V::Int(_) | V::Big(_) | V::Bool(_)),
                    "dict" => matches!(v, V::Dict(_)),
                    "list" => matches!(v, V::List(l) if !l.deque),
                    "object" => true,
                    b => self.type_name(v) == b.rsplit('.').next().unwrap(),
                },
                _ => false,
            }),
            _ => self.err("TypeError", "isinstance() arg 2 must be a type, a tuple of types, or a union", sp),
        }
    }

    // -------------------------------------------------------- text of values

    pub fn str(&mut self, v: &V, sp: Span) -> R<String> {
        match v {
            V::Str(s) => Ok(s.s.to_string()),
            V::Obj(o) => {
                if self.cs.method(o.class, "__str__").is_some() {
                    return match self.method(v, "__str__", vec![], vec![], sp)? {
                        V::Str(s) => Ok(s.s.to_string()),
                        _ => self.err("TypeError", "__str__ returned non-string", sp),
                    };
                }
                if self.cs.v[o.class as usize].is_exc {
                    return self.exc_str(v, sp);
                }
                if self.cs.v[o.class as usize].is_enum {
                    let n = self.attr(v, "name", sp)?;
                    let n = self.str(&n, sp)?;
                    return Ok(format!("{}.{n}", self.cs.v[o.class as usize].name));
                }
                self.repr(v, sp)
            }
            _ => self.repr(v, sp),
        }
    }
    fn exc_str(&mut self, v: &V, sp: Span) -> R<String> {
        let V::Obj(o) = v else { return Ok(String::new()) };
        let a = o.f.borrow()[0].clone();
        let V::Tuple(a) = a else { return Ok(String::new()) };
        match a.len() {
            0 => Ok(String::new()),
            1 if self.cs.is_sub(o.class, self.cs.exc("KeyError")) => self.repr(&a[0], sp),
            1 => self.str(&a[0], sp),
            _ => self.repr(&V::Tuple(a), sp),
        }
    }
    fn join(&mut self, it: impl Iterator<Item = V>, sp: Span) -> R<String> {
        let mut o = String::new();
        for (i, x) in it.enumerate() {
            if i > 0 {
                o.push_str(", ");
            }
            o.push_str(&self.repr(&x, sp)?);
        }
        Ok(o)
    }
    pub fn repr(&mut self, v: &V, sp: Span) -> R<String> {
        self.depth += 1;
        if self.depth > self.max_depth {
            self.depth -= 1;
            return self.err("RecursionError", "maximum recursion depth exceeded while getting the repr of an object", sp);
        }
        let r = self.repr0(v, sp);
        self.depth -= 1;
        r
    }
    fn repr0(&mut self, v: &V, sp: Span) -> R<String> {
        Ok(match v {
            V::None | V::Undef => "None".into(),
            V::Bool(b) => if *b { "True" } else { "False" }.into(),
            V::Int(i) => i.to_string(),
            V::Big(b) => b.to_string(),
            V::Float(f) => float_repr(*f),
            V::Str(s) => str_repr(&s.s),
            V::List(l) => {
                let x: Vec<V> = l.v.borrow().iter().cloned().collect();
                let b = self.join(x.into_iter(), sp)?;
                match (l.deque, l.maxlen) {
                    (true, Some(m)) => format!("deque([{b}], maxlen={m})"),
                    (true, _) => format!("deque([{b}])"),
                    _ => format!("[{b}]"),
                }
            }
            V::Tuple(t) => {
                let b = self.join(t.iter().cloned(), sp)?;
                if t.len() == 1 {
                    format!("({b},)")
                } else {
                    format!("({b})")
                }
            }
            V::Set(d) => {
                let k = d.d.borrow().keys();
                let n = k.len();
                let b = self.join(k.into_iter(), sp)?;
                match (d.frozen, n) {
                    (true, 0) => "frozenset()".into(),
                    (true, _) => format!("frozenset({{{b}}})"),
                    (_, 0) => "set()".into(),
                    _ => format!("{{{b}}}"),
                }
            }
            V::Dict(d) => {
                let mut es: Vec<(V, V)> = d.d.borrow().iter().cloned().collect();
                if d.kind == DK::Counter {
                    es = self.most_common(es);
                }
                let mut b = String::new();
                for (i, (k, x)) in es.iter().enumerate() {
                    if i > 0 {
                        b.push_str(", ");
                    }
                    b.push_str(&self.repr(k, sp)?);
                    b.push_str(": ");
                    b.push_str(&self.repr(x, sp)?);
                }
                match d.kind {
                    DK::Plain => format!("{{{b}}}"),
                    DK::Counter if es.is_empty() => "Counter()".into(),
                    DK::Counter => format!("Counter({{{b}}})"),
                    DK::Default => {
                        let f = self.repr(&d.factory.clone(), sp)?;
                        format!("defaultdict({f}, {{{b}}})")
                    }
                }
            }
            V::Range(s, st, n) => {
                let e = s + st * n;
                if *st == 1 {
                    format!("range({s}, {e})")
                } else {
                    format!("range({s}, {e}, {st})")
                }
            }
            V::Obj(o) => {
                let cs = self.cs.clone();
                let c = &cs.v[o.class as usize];
                if cs.method(o.class, "__repr__").is_some() {
                    return match self.method(v, "__repr__", vec![], vec![], sp)? {
                        V::Str(s) => Ok(s.s.to_string()),
                        _ => self.err("TypeError", "__repr__ returned non-string", sp),
                    };
                }
                if c.is_exc {
                    let a = o.f.borrow()[0].clone();
                    let V::Tuple(a) = a else { return Ok(format!("{}()", c.name)) };
                    let b = self.join(a.iter().cloned(), sp)?;
                    return Ok(format!("{}({b})", c.name));
                }
                if c.is_enum {
                    let (n, x) = (o.f.borrow()[0].clone(), o.f.borrow()[1].clone());
                    return Ok(format!("<{}.{}: {}>", c.name, self.str(&n, sp)?, self.repr(&x, sp)?));
                }
                if c.dataclass {
                    let mut b = vec![];
                    for f in &c.init_fields {
                        let x = o.f.borrow()[cs.field(o.class, &f.name).unwrap()].clone();
                        b.push(format!("{}={}", f.name, self.repr(&x, sp)?));
                    }
                    return Ok(format!("{}({})", c.name, b.join(", ")));
                }
                format!("<{} object>", c.name)
            }
            V::Fn(f) => match &**f {
                FnV::Class(c) if *c < self.cs.exc0 => format!("<class '__main__.{}'>", self.cs.v[*c as usize].name),
                FnV::Class(c) => format!("<class '{}'>", self.cs.v[*c as usize].name),
                FnV::Builtin(b) => format!("<class '{b}'>"),
                FnV::User { f, .. } => format!("<function {}>", f.name),
                _ => "<function>".into(),
            },
            V::Iter(_) => "<generator object>".into(),
            V::File(_) => "<file>".into(),
            V::Cell(c) => {
                let v = c.borrow().clone();
                self.repr(&v, sp)?
            }
        })
    }
    fn most_common(&mut self, mut es: Vec<(V, V)>) -> Vec<(V, V)> {
        es.sort_by(|a, b| self.order(&b.1, &a.1, "<", NOSPAN).ok().flatten().unwrap_or(Ordering::Equal));
        es
    }

    pub fn sort(&mut self, v: Vec<V>, key: Option<V>, rev: bool, sp: Span) -> R<Vec<V>> {
        let mut ks: Vec<(V, V)> = Vec::with_capacity(v.len());
        let mut cmpf = None;
        for x in v {
            let k = match &key {
                Some(V::Fn(f)) if matches!(&**f, FnV::CmpKey(_)) => {
                    if let FnV::CmpKey(g) = &**f {
                        cmpf = Some(g.clone())
                    }
                    x.clone()
                }
                Some(V::None) | None => x.clone(),
                Some(f) => self.call(f, vec![x.clone()], vec![], sp)?,
            };
            ks.push((k, x));
        }
        self.steps += ks.len() as u64 * 4;
        let mut e = None;
        if rev {
            ks.reverse();
        }
        ks.sort_by(|a, b| {
            if e.is_some() {
                return Ordering::Equal;
            }
            let r = match &cmpf {
                Some(f) => self.call(f, vec![a.0.clone(), b.0.clone()], vec![], sp).map(|v| match v {
                    V::Int(i) => Some(i.cmp(&0)),
                    V::Float(f) => f.partial_cmp(&0.0),
                    V::Bool(b) => Some((b as i64).cmp(&0)),
                    _ => None,
                }),
                None => match (&a.0, &b.0) {
                    (V::Obj(_), _) => match self.order(&a.0, &b.0, "<", sp) {
                        Ok(Some(Ordering::Less)) => Ok(Some(Ordering::Less)),
                        Ok(_) => self.order(&b.0, &a.0, "<", sp).map(|o| match o {
                            Some(Ordering::Less) => Some(Ordering::Greater),
                            _ => Some(Ordering::Equal),
                        }),
                        e => e,
                    },
                    _ => self.order(&a.0, &b.0, "<", sp),
                },
            };
            match r {
                Ok(o) => o.unwrap_or(Ordering::Equal),
                Err(x) => {
                    e = Some(x);
                    Ordering::Equal
                }
            }
        });
        if rev {
            ks.reverse();
        }
        match e {
            Some(e) => Err(e),
            None => Ok(ks.into_iter().map(|k| k.1).collect()),
        }
    }

    fn dict_update(&mut self, d: &Rc<DictO>, v: &V, sp: Span) -> R<()> {
        let es: Vec<(V, V)> = match v {
            V::Dict(o) => o.d.borrow().iter().cloned().collect(),
            _ => {
                let mut es = vec![];
                for p in self.iter(v, sp)? {
                    let kv = self.iter(&p, sp)?;
                    if kv.len() != 2 {
                        return self.err("ValueError", format!("dictionary update sequence element has length {}; 2 is required", kv.len()), sp);
                    }
                    self.hashable(&kv[0], sp)?;
                    es.push((kv[0].clone(), kv[1].clone()));
                }
                es
            }
        };
        let mut b = d.d.borrow_mut();
        es.into_iter().for_each(|(k, v)| b.insert(k, v));
        Ok(())
    }
    fn count_into(&mut self, d: &Rc<DictO>, v: &V, sign: i64, sp: Span) -> R<()> {
        let add: Vec<(V, V)> = match v {
            V::Dict(o) => o.d.borrow().iter().cloned().collect(),
            _ => self.iter(v, sp)?.into_iter().map(|x| (x, V::Int(1))).collect(),
        };
        for (k, n) in add {
            self.hashable(&k, sp)?;
            let old = d.d.borrow().get(&k).cloned().unwrap_or(V::Int(0));
            let new = self.bin(if sign > 0 { Op::Add } else { Op::Sub }, &old, &n, sp)?;
            d.d.borrow_mut().insert(k, new);
        }
        Ok(())
    }

    fn num(&mut self, v: &V, sp: Span) -> R<f64> {
        Ok(match v {
            V::Float(f) => *f,
            V::Int(i) => *i as f64,
            V::Bool(b) => *b as i64 as f64,
            V::Big(b) => big_to_f64(b),
            _ => {
                let t = self.type_name(v);
                return self.err("TypeError", format!("must be real number, not {t}"), sp);
            }
        })
    }
    fn int(&mut self, v: &V, sp: Span) -> R<i64> {
        match v {
            V::Int(i) => Ok(*i),
            V::Bool(b) => Ok(*b as i64),
            V::Big(_) => self.err("OverflowError", "integer is too large here", sp),
            _ => {
                let t = self.type_name(v);
                self.err("TypeError", format!("'{t}' object cannot be interpreted as an integer"), sp)
            }
        }
    }

    pub fn builtin(&mut self, b: &str, mut a: Vec<V>, kw: Vec<(Rc<str>, V)>, sp: Span) -> R<V> {
        let kwarg = |n: &str| kw.iter().find(|k| &*k.0 == n).map(|k| k.1.clone());
        let argc = a.len();
        macro_rules! arg {
            ($i:expr) => {
                match a.get($i) {
                    Some(v) => v.clone(),
                    None => return self.err("TypeError", format!("{b}() is missing an argument"), sp),
                }
            };
        }
        Ok(match b {
            "len" => {
                let n = match &arg!(0) {
                    V::Str(s) => s.len(),
                    V::List(l) => l.v.borrow().len(),
                    V::Tuple(t) => t.len(),
                    V::Dict(d) => d.d.borrow().len(),
                    V::Set(d) => d.d.borrow().len(),
                    V::Range(_, _, n) => *n as usize,
                    v @ V::Obj(_) => return self.method(v, "__len__", vec![], vec![], sp),
                    V::Fn(f) if matches!(**f, FnV::Class(_)) => self.iter(&a[0].clone(), sp)?.len(),
                    v => {
                        let t = self.type_name(v);
                        return self.err("TypeError", format!("object of type '{t}' has no len()"), sp);
                    }
                };
                V::Int(n as i64)
            }
            "range" => {
                let mut v = vec![];
                for x in &a {
                    v.push(self.int(x, sp)?);
                }
                let (s, e, st) = match v[..] {
                    [e] => (0, e, 1),
                    [s, e] => (s, e, 1),
                    [s, e, st] => (s, e, st),
                    _ => return self.err("TypeError", "range expected 1 to 3 arguments", sp),
                };
                if st == 0 {
                    return self.err("ValueError", "range() arg 3 must not be zero", sp);
                }
                let n = if st > 0 {
                    if e > s { ((e as i128 - s as i128 - 1) / st as i128 + 1) as i64 } else { 0 }
                } else if s > e {
                    ((s as i128 - e as i128 - 1) / -(st as i128) + 1) as i64
                } else {
                    0
                };
                V::Range(s, st, n)
            }
            "print" => {
                let sep = match kwarg("sep") {
                    Some(V::Str(s)) => s.s.to_string(),
                    _ => " ".into(),
                };
                let end = match kwarg("end") {
                    Some(V::Str(s)) => s.s.to_string(),
                    _ => "\n".into(),
                };
                let mut o = String::new();
                for (i, x) in a.iter().enumerate() {
                    if i > 0 {
                        o.push_str(&sep);
                    }
                    o.push_str(&self.str(x, sp)?);
                }
                o.push_str(&end);
                if !host::with(|h| h.print(&o)) {
                    return Err(Stop::Budget);
                }
                V::None
            }
            "min" | "max" => {
                let xs = if argc == 1 { self.iter(&a[0].clone(), sp)? } else { a };
                let key = kwarg("key").filter(|k| !matches!(k, V::None));
                let mut best: Option<(V, V)> = None;
                for x in xs {
                    let k = match &key {
                        Some(f) => self.call(f, vec![x.clone()], vec![], sp)?,
                        None => x.clone(),
                    };
                    let better = match &best {
                        None => true,
                        Some((bk, _)) => {
                            let op = if b == "min" { "<" } else { ">" };
                            let want = if b == "min" { Ordering::Less } else { Ordering::Greater };
                            self.order(&k, bk, op, sp)? == Some(want)
                        }
                    };
                    if better {
                        best = Some((k, x));
                    }
                }
                match (best, kwarg("default")) {
                    (Some(b), _) => b.1,
                    (None, Some(d)) => d,
                    _ => return self.err("ValueError", format!("{b}() iterable argument is empty"), sp),
                }
            }
            "sum" => {
                let mut acc = a.get(1).cloned().or(kwarg("start")).unwrap_or(V::Int(0));
                let xs = self.iter(&arg!(0), sp)?;
                // CPython sums floats with compensation.
                let mut c = 0.0;
                for x in xs {
                    match (&acc, &x) {
                        (V::Float(s), V::Float(_) | V::Int(_) | V::Bool(_)) => {
                            let x = self.num(&x, sp)?;
                            let (s, t) = (*s, *s + x);
                            c += if s.abs() >= x.abs() { (s - t) + x } else { (x - t) + s };
                            acc = V::Float(t);
                        }
                        _ => acc = self.bin(Op::Add, &acc, &x, sp)?,
                    }
                }
                match acc {
                    V::Float(s) if c != 0.0 && c.is_finite() => V::Float(s + c),
                    v => v,
                }
            }
            "abs" => match arg!(0) {
                V::Int(i) => i.checked_abs().map(V::Int).unwrap_or_else(|| big(BigInt::from(i).abs())),
                V::Float(f) => V::Float(f.abs()),
                V::Big(b) => big(b.abs()),
                V::Bool(b) => V::Int(b as i64),
                v @ V::Obj(_) => return self.method(&v, "__abs__", vec![], vec![], sp),
                v => {
                    let t = self.type_name(&v);
                    return self.err("TypeError", format!("bad operand type for abs(): '{t}'"), sp);
                }
            },
            "int" => {
                if argc == 0 {
                    return Ok(V::Int(0));
                }
                match arg!(0) {
                    v @ (V::Int(_) | V::Big(_)) => v,
                    V::Bool(b) => V::Int(b as i64),
                    V::Float(f) => {
                        if f.is_nan() {
                            return self.err("ValueError", "cannot convert float NaN to integer", sp);
                        }
                        if f.is_infinite() {
                            return self.err("OverflowError", "cannot convert float infinity to integer", sp);
                        }
                        f_to_int(f.trunc())
                    }
                    V::Str(t) => {
                        let base = match a.get(1).cloned().or(kwarg("base")) {
                            Some(b) => self.int(&b, sp)? as u32,
                            None => 10,
                        };
                        match parse_int(&t.s, base) {
                            Some(b) => big(b),
                            None => {
                                let r = str_repr(&t.s);
                                return self.err("ValueError", format!("invalid literal for int() with base {base}: {r}"), sp);
                            }
                        }
                    }
                    v @ V::Obj(_) => return self.method(&v, "__int__", vec![], vec![], sp),
                    v => {
                        let t = self.type_name(&v);
                        let m = format!("int() argument must be a string, a bytes-like object or a real number, not '{t}'");
                        return self.err("TypeError", m, sp);
                    }
                }
            }
            "float" => {
                if argc == 0 {
                    return Ok(V::Float(0.0));
                }
                match arg!(0) {
                    V::Str(t) => match parse_float(&t.s) {
                        Some(f) => V::Float(f),
                        None => {
                            let r = str_repr(&t.s);
                            return self.err("ValueError", format!("could not convert string to float: {r}"), sp);
                        }
                    },
                    v @ V::Obj(_) => return self.method(&v, "__float__", vec![], vec![], sp),
                    v => V::Float(self.num(&v, sp)?),
                }
            }
            "str" => {
                if argc == 0 {
                    return Ok(s(""));
                }
                s(self.str(&arg!(0), sp)?)
            }
            "repr" => s(self.repr(&arg!(0), sp)?),
            "bool" => {
                if argc == 0 {
                    return Ok(V::Bool(false));
                }
                V::Bool(self.truthy(&arg!(0), sp)?)
            }
            "list" => list(if argc == 0 { vec![] } else { self.iter(&arg!(0), sp)? }),
            "tuple" => tuple(if argc == 0 { vec![] } else { self.iter(&arg!(0), sp)? }),
            "iter" => V::Iter(Rc::new(RefCell::new(self.iter(&arg!(0), sp)?.into_iter()))),
            "next" => match &arg!(0) {
                V::Iter(i) => {
                    let n = i.borrow_mut().next();
                    match (n, a.get(1)) {
                        (Some(v), _) => v,
                        (None, Some(d)) => d.clone(),
                        _ => return self.err("StopIteration", "", sp),
                    }
                }
                v @ V::Obj(_) => return self.method(v, "__next__", vec![], vec![], sp),
                v => {
                    let t = self.type_name(v);
                    return self.err("TypeError", format!("'{t}' object is not an iterator"), sp);
                }
            },
            "set" | "frozenset" => {
                let mut d = value_dict();
                if argc > 0 {
                    for x in self.iter(&a[0].clone(), sp)? {
                        self.hashable(&x, sp)?;
                        d.insert(x, V::None);
                    }
                }
                V::Set(Rc::new(SetO { d: RefCell::new(d), frozen: b == "frozenset" }))
            }
            "dict" | "collections.OrderedDict" | "collections.Counter" => {
                let kind = if b == "collections.Counter" { DK::Counter } else { DK::Plain };
                let d = Rc::new(DictO { d: RefCell::default(), kind, factory: V::None });
                if argc > 0 {
                    if kind == DK::Counter {
                        self.count_into(&d, &a[0].clone(), 1, sp)?;
                    } else {
                        self.dict_update(&d, &a[0].clone(), sp)?;
                    }
                }
                for (k, v) in kw {
                    d.d.borrow_mut().insert(s(&*k), v);
                }
                V::Dict(d)
            }
            "collections.defaultdict" => {
                let f = a.first().cloned().unwrap_or(V::None);
                let d = Rc::new(DictO { d: RefCell::default(), kind: DK::Default, factory: f });
                if argc > 1 {
                    self.dict_update(&d, &a[1].clone(), sp)?;
                }
                V::Dict(d)
            }
            "collections.deque" => {
                let v = if argc == 0 { vec![] } else { self.iter(&a[0].clone(), sp)? };
                let m = match a.get(1).cloned().or(kwarg("maxlen")) {
                    None | Some(V::None) => None,
                    Some(m) => Some(self.int(&m, sp)?.max(0) as usize),
                };
                let mut v: VecDeque<V> = v.into();
                if let Some(m) = m {
                    while v.len() > m {
                        v.pop_front();
                    }
                }
                V::List(Rc::new(ListO { v: RefCell::new(v), deque: true, maxlen: m }))
            }
            "sorted" => {
                let v = self.iter(&arg!(0), sp)?;
                let rev = match kwarg("reverse") {
                    Some(r) => self.truthy(&r, sp)?,
                    None => false,
                };
                list(self.sort(v, kwarg("key"), rev, sp)?)
            }
            "reversed" => {
                let mut v = self.iter(&arg!(0), sp)?;
                v.reverse();
                V::Iter(Rc::new(RefCell::new(v.into_iter())))
            }
            "enumerate" => {
                let st = match a.get(1).cloned().or(kwarg("start")) {
                    Some(v) => self.int(&v, sp)?,
                    None => 0,
                };
                let v = self.iter(&arg!(0), sp)?;
                let v: Vec<V> = v.into_iter().enumerate().map(|(i, x)| tuple(vec![V::Int(i as i64 + st), x])).collect();
                V::Iter(Rc::new(RefCell::new(v.into_iter())))
            }
            "zip" => {
                let mut cols = vec![];
                for x in &a {
                    cols.push(self.iter(x, sp)?);
                }
                let n = cols.iter().map(|c| c.len()).min().unwrap_or(0);
                if let Some(V::Bool(true)) = kwarg("strict") {
                    if cols.iter().any(|c| c.len() != n) {
                        return self.err("ValueError", "zip() arguments have different lengths", sp);
                    }
                }
                let v: Vec<V> = (0..n).map(|i| tuple(cols.iter().map(|c| c[i].clone()).collect())).collect();
                V::Iter(Rc::new(RefCell::new(v.into_iter())))
            }
            "map" | "filter" => {
                let f = arg!(0);
                let mut cols = vec![];
                for x in &a[1..] {
                    cols.push(self.iter(x, sp)?);
                }
                let n = cols.iter().map(|c| c.len()).min().unwrap_or(0);
                let mut out = vec![];
                for i in 0..n {
                    let args: Vec<V> = cols.iter().map(|c| c[i].clone()).collect();
                    let x = args[0].clone();
                    let r = if let V::None = f { x.clone() } else { self.call(&f, args, vec![], sp)? };
                    if b == "map" {
                        out.push(r)
                    } else if self.truthy(&r, sp)? {
                        out.push(x)
                    }
                }
                V::Iter(Rc::new(RefCell::new(out.into_iter())))
            }
            "any" | "all" => {
                for x in self.iter(&arg!(0), sp)? {
                    if self.truthy(&x, sp)? == (b == "any") {
                        return Ok(V::Bool(b == "any"));
                    }
                }
                V::Bool(b == "all")
            }
            "round" => {
                let n = match a.get(1).cloned().or(kwarg("ndigits")) {
                    None | Some(V::None) => None,
                    Some(v) => Some(self.int(&v, sp)?),
                };
                match (arg!(0), n) {
                    (V::Float(f), None) => {
                        if !f.is_finite() {
                            let (e, m) = if f.is_nan() { ("ValueError", "cannot convert float NaN to integer") } else { ("OverflowError", "cannot convert float infinity to integer") };
                            return self.err(e, m, sp);
                        }
                        f_to_int(round_even(f))
                    }
                    (V::Float(f), Some(n)) => V::Float(round_n(f, n)),
                    (V::Int(i), Some(n)) => V::Int(round_int(i, n).unwrap_or(0)),
                    (V::Bool(b), _) => V::Int(b as i64),
                    (v, _) => v,
                }
            }
            "divmod" => {
                let (x, y) = (arg!(0), arg!(1));
                tuple(vec![self.bin(Op::FloorDiv, &x, &y, sp)?, self.bin(Op::Mod, &x, &y, sp)?])
            }
            "pow" if argc == 3 => {
                let (x, y, m) = (to_big(&a[0]), to_big(&a[1]), to_big(&a[2]));
                if m.is_zero() {
                    return self.err("ValueError", "pow() 3rd argument cannot be 0", sp);
                }
                if y.is_negative() {
                    let g = x.extended_gcd(&m);
                    if !g.gcd.is_one() && !(-g.gcd.clone()).is_one() {
                        return self.err("ValueError", "base is not invertible for the given modulus", sp);
                    }
                    let inv = (g.x * g.gcd.signum()).mod_floor(&m);
                    return Ok(big(inv.modpow(&-y, &m)));
                }
                big(x.modpow(&y, &m).mod_floor(&m))
            }
            "pow" => return self.bin(Op::Pow, &arg!(0), &arg!(1), sp),
            "ord" => match arg!(0) {
                V::Str(t) if t.len() == 1 => V::Int(t.s.chars().next().unwrap() as i64),
                V::Str(t) => {
                    let n = t.len();
                    return self.err("TypeError", format!("ord() expected a character, but string of length {n} found"), sp);
                }
                v => {
                    let t = self.type_name(&v);
                    return self.err("TypeError", format!("ord() expected string of length 1, but {t} found"), sp);
                }
            },
            "chr" => {
                let i = self.int(&arg!(0), sp)?;
                match u32::try_from(i).ok().and_then(char::from_u32) {
                    Some(c) => s(c.to_string()),
                    None => return self.err("ValueError", "chr() arg not in range(0x110000)", sp),
                }
            }
            "isinstance" => {
                let (v, t) = (arg!(0), arg!(1));
                V::Bool(self.is_instance(&v, &t, sp)?)
            }
            "type" => match arg!(0) {
                V::Obj(o) => self.classes[o.class as usize].clone(),
                V::None => V::Fn(Rc::new(FnV::Builtin("NoneType".into()))),
                v => V::Fn(Rc::new(FnV::Builtin(self.type_name(&v).into()))),
            },
            "hash" => {
                self.hashable(&arg!(0), sp)?;
                V::Int(hash_i64(&a[0]))
            }
            "id" => V::Int(match &a[0] {
                V::List(l) => Rc::as_ptr(l) as *const u8 as i64,
                V::Obj(l) => Rc::as_ptr(l) as *const u8 as i64,
                V::Dict(l) => Rc::as_ptr(l) as *const u8 as i64,
                v => hash_i64(v),
            }),
            "callable" => V::Bool(matches!(a[0], V::Fn(_))),
            "input" => {
                if let Some(p) = a.first() {
                    let p = self.str(p, sp)?;
                    host::with(|h| h.print(&p));
                }
                let l = host::with(|h| h.read_line());
                if l.is_empty() {
                    return self.err("EOFError", "EOF when reading a line", sp);
                }
                s(l.trim_end_matches('\n').trim_end_matches('\r'))
            }
            "bin" | "hex" | "oct" => {
                let v = to_big(&arg!(0));
                let (r, p) = match b {
                    "bin" => (2, "0b"),
                    "hex" => (16, "0x"),
                    _ => (8, "0o"),
                };
                s(format!("{}{p}{}", if v.is_negative() { "-" } else { "" }, v.abs().to_str_radix(r)))
            }
            "format" => {
                let sp2 = match a.get(1) {
                    Some(V::Str(x)) => x.s.to_string(),
                    _ => String::new(),
                };
                s(self.format(&arg!(0), &sp2, sp)?)
            }
            "exit" | "quit" | "sys.exit" => match a.first() {
                None | Some(V::None) => return Err(Stop::Exit(0)),
                Some(V::Int(i)) => return Err(Stop::Exit(*i as i32)),
                Some(v) => {
                    let m = self.str(&v.clone(), sp)?;
                    eprintln!("{m}");
                    return Err(Stop::Exit(1));
                }
            },
            "open" => {
                let p = self.str(&arg!(0), sp)?;
                let mode = match a.get(1).cloned().or(kwarg("mode")) {
                    Some(V::Str(m)) => m.s.to_string(),
                    _ => "r".into(),
                };
                let mode = mode.as_bytes()[0];
                let text = if mode == b'r' {
                    match host::with(|h| h.read_file(&p)) {
                        Ok(t) => t.replace("\r\n", "\n"),
                        Err(e) => return self.host_err(e, sp),
                    }
                } else {
                    if let Err(e) = host::with(|h| h.write_file(&p, "", mode == b'a')) {
                        return self.host_err(e, sp);
                    }
                    String::new()
                };
                V::File(Rc::new(FileO { path: p, mode, text: RefCell::new(text), pos: Cell::new(0) }))
            }
            "functools.reduce" => {
                let f = arg!(0);
                let mut it = self.iter(&arg!(1), sp)?.into_iter();
                let mut acc = match a.get(2).cloned().or_else(|| it.next()) {
                    Some(v) => v,
                    None => return self.err("TypeError", "reduce() of empty iterable with no initial value", sp),
                };
                for x in it {
                    acc = self.call(&f, vec![acc, x], vec![], sp)?;
                }
                acc
            }
            "functools.cmp_to_key" => V::Fn(Rc::new(FnV::CmpKey(arg!(0)))),
            "random.random" => V::Float(self.rng.random()),
            "random.getrandbits" => {
                let k = self.int(&arg!(0), sp)?;
                big(BigInt::from(self.rng.bits(k)))
            }
            "random.seed" => {
                let k = match a.first() {
                    Some(v) => self.int(&v.clone(), sp)?,
                    None => 0x5eed,
                };
                self.rng = Mt::new(k);
                V::None
            }
            "time.time" => V::Float(host::with(|h| h.now(true))),
            "time.perf_counter" | "time.monotonic" => V::Float(host::with(|h| h.now(false))),
            "time.sleep" => {
                #[cfg(not(target_arch = "wasm32"))]
                {
                    host::with(|h| h.flush());
                    let t = self.num(&arg!(0), sp)?;
                    std::thread::sleep(std::time::Duration::from_secs_f64(t.max(0.0)));
                }
                V::None
            }
            "sys.stdin.read" => s(host::with(|h| h.read_all())),
            "sys.stdin.readline" => s(host::with(|h| h.read_line())),
            "sys.stdin.readlines" => {
                let t = host::with(|h| h.read_all());
                list(t.split_inclusive('\n').map(s).collect::<Vec<_>>())
            }
            "sys.stdout.write" => {
                let t = self.str(&arg!(0), sp)?;
                host::with(|h| h.print(&t));
                V::Int(t.chars().count() as i64)
            }
            "sys.stdout.flush" => {
                host::with(|h| h.flush());
                V::None
            }
            "sys.setrecursionlimit" => {
                if self.max_steps == u64::MAX {
                    self.max_depth = self.max_depth.max(self.int(&arg!(0), sp)?.clamp(1, 200_000) as usize);
                }
                V::None
            }
            "json.loads" => {
                let t = self.str(&arg!(0), sp)?;
                match crate::json::parse(&t, &mut crate::json::Dyn) {
                    Ok(v) => v,
                    Err(m) => return self.err("ValueError", m, sp),
                }
            }
            "json.dumps" => {
                let indent = match kwarg("indent") {
                    Some(V::Int(i)) => Some(i.max(0) as usize),
                    _ => None,
                };
                let sort = matches!(kwarg("sort_keys"), Some(V::Bool(true)));
                let ascii = !matches!(kwarg("ensure_ascii"), Some(V::Bool(false)));
                let mut o = String::new();
                self.dumps(&arg!(0), indent, 0, sort, ascii, &mut o, sp)?;
                s(o)
            }
            "copy.copy" | "copy.deepcopy" => self.copy(&arg!(0), b == "copy.deepcopy"),
            "os.path.exists" => {
                let p = self.str(&arg!(0), sp)?;
                match host::with(|h| h.exists(&p)) {
                    Ok(b) => V::Bool(b),
                    Err(e) => return self.host_err(e, sp),
                }
            }
            "os.getenv" => {
                let p = self.str(&arg!(0), sp)?;
                match host::with(|h| h.env(&p)) {
                    Ok(Some(v)) => s(v),
                    Ok(None) => a.get(1).cloned().unwrap_or(V::None),
                    Err(e) => return self.host_err(e, sp),
                }
            }
            "operator.add" => return self.bin(Op::Add, &arg!(0), &arg!(1), sp),
            "operator.sub" => return self.bin(Op::Sub, &arg!(0), &arg!(1), sp),
            "operator.mul" => return self.bin(Op::Mul, &arg!(0), &arg!(1), sp),
            _ if b.starts_with("math.") => {
                let f = &b[5..];
                if let ("floor" | "ceil" | "trunc", V::Int(_) | V::Big(_)) = (f, &arg!(0)) {
                    return Ok(a.remove(0));
                }
                let x = self.num(&arg!(0), sp)?;
                let y = if argc > 1 { Some(self.num(&a[1].clone(), sp)?) } else { None };
                match math(f, x, y) {
                    Ok(MathR::F(f)) => V::Float(f),
                    Ok(MathR::B(b)) => V::Bool(b),
                    Ok(MathR::I(f)) => f_to_int(f),
                    Err((e, m)) => return self.err(e, m, sp),
                }
            }
            _ => return self.err("NameError", format!("{b} is not available"), sp),
        })
    }

    fn copy(&mut self, v: &V, deep: bool) -> V {
        let c = |me: &mut Self, x: &V| if deep { me.copy(x, true) } else { x.clone() };
        match v {
            V::List(l) => {
                let x: VecDeque<V> = l.v.borrow().clone().iter().map(|x| c(self, x)).collect();
                V::List(Rc::new(ListO { v: RefCell::new(x), deque: l.deque, maxlen: l.maxlen }))
            }
            V::Tuple(t) => tuple(t.iter().map(|x| c(self, x)).collect()),
            V::Dict(d) => {
                let mut n = value_dict();
                let es: Vec<(V, V)> = d.d.borrow().iter().cloned().collect();
                for (k, x) in es {
                    let x = c(self, &x);
                    n.insert(k, x);
                }
                V::Dict(Rc::new(DictO { d: RefCell::new(n), kind: d.kind, factory: d.factory.clone() }))
            }
            V::Set(d) => V::Set(Rc::new(SetO { d: RefCell::new(d.d.borrow().clone()), frozen: d.frozen })),
            V::Obj(o) if !self.cs.v[o.class as usize].is_enum => {
                let f = o.f.borrow().clone();
                V::Obj(Rc::new(ObjO { class: o.class, f: RefCell::new(f.iter().map(|x| c(self, x)).collect()) }))
            }
            _ => v.clone(),
        }
    }

    fn dumps(&mut self, v: &V, ind: Option<usize>, lvl: usize, sort: bool, ascii: bool, o: &mut String, sp: Span) -> R<()> {
        let nl = |o: &mut String, l: usize| {
            if let Some(n) = ind {
                o.push('\n');
                o.push_str(&" ".repeat(n * l));
            }
        };
        let comma = if ind.is_some() { "," } else { ", " };
        match v {
            V::None => o.push_str("null"),
            V::Bool(b) => o.push_str(if *b { "true" } else { "false" }),
            V::Int(_) | V::Big(_) => o.push_str(&self.repr(v, sp)?),
            V::Float(f) => o.push_str(&crate::json::float(*f)),
            V::Str(s) => crate::json::quote(&s.s, ascii, o),
            V::List(_) | V::Tuple(_) => {
                let xs = self.iter(v, sp)?;
                o.push('[');
                for (i, x) in xs.iter().enumerate() {
                    if i > 0 {
                        o.push_str(comma);
                    }
                    nl(o, lvl + 1);
                    self.dumps(x, ind, lvl + 1, sort, ascii, o, sp)?;
                }
                if !xs.is_empty() {
                    nl(o, lvl);
                }
                o.push(']');
            }
            V::Dict(d) => {
                let mut es: Vec<(V, V)> = d.d.borrow().iter().cloned().collect();
                if sort {
                    let ks = self.sort(es.iter().map(|e| e.0.clone()).collect(), None, false, sp)?;
                    es = ks.into_iter().map(|k| (k.clone(), d.d.borrow().get(&k).cloned().unwrap())).collect();
                }
                o.push('{');
                for (i, (k, x)) in es.iter().enumerate() {
                    if i > 0 {
                        o.push_str(comma);
                    }
                    nl(o, lvl + 1);
                    let ks = match k {
                        V::Str(s) => s.s.to_string(),
                        V::None => "null".into(),
                        V::Bool(b) => b.to_string(),
                        V::Int(_) | V::Float(_) | V::Big(_) => self.repr(k, sp)?,
                        _ => {
                            let t = self.type_name(k);
                            return self.err("TypeError", format!("keys must be str, int, float, bool or None, not {t}"), sp);
                        }
                    };
                    crate::json::quote(&ks, ascii, o);
                    o.push_str(": ");
                    self.dumps(x, ind, lvl + 1, sort, ascii, o, sp)?;
                }
                if !es.is_empty() {
                    nl(o, lvl);
                }
                o.push('}');
            }
            _ => {
                let t = self.type_name(v);
                return self.err("TypeError", format!("Object of type {t} is not JSON serializable"), sp);
            }
        }
        Ok(())
    }

    // ------------------------------------------------- methods on any value

    pub fn method(&mut self, r: &V, n: &str, mut a: Vec<V>, kw: Vec<(Rc<str>, V)>, sp: Span) -> R<V> {
        let argc = a.len();
        let kwarg = |n: &str| kw.iter().find(|k| &*k.0 == n).map(|k| k.1.clone());
        macro_rules! arg {
            ($i:expr) => {
                match a.get($i) {
                    Some(v) => v.clone(),
                    None => return self.err("TypeError", format!("{n}() is missing an argument"), sp),
                }
            };
        }
        macro_rules! sarg {
            ($i:expr) => {
                match a.get($i) {
                    Some(V::Str(s)) => s.clone(),
                    Some(v) => {
                        let t = self.type_name(&v.clone());
                        return self.err("TypeError", format!("{n}() argument must be str, not {t}"), sp);
                    }
                    None => return self.err("TypeError", format!("{n}() is missing an argument"), sp),
                }
            };
        }
        match r {
            V::Obj(o) => {
                if let Some((f, k, c)) = self.cs.method(o.class, n) {
                    let mut v = match k {
                        MKind::Static => vec![],
                        MKind::Class => vec![self.classes[c as usize].clone()],
                        MKind::Property => {
                            let g = self.call_user(&f, &Rc::new(vec![]), vec![r.clone()], vec![], sp)?;
                            return self.call(&g, a, kw, sp);
                        }
                        MKind::Normal => vec![r.clone()],
                    };
                    v.extend(a);
                    if k == MKind::Normal && self.is_memo(&f) {
                        let f = V::Fn(Rc::new(FnV::User { f, free: Rc::new(vec![]), bound: None, defs: Rc::new(vec![]) }));
                        return self.call(&f, v, kw, sp);
                    }
                    return self.call_user(&f, &Rc::new(vec![]), v, kw, sp);
                }
                if self.cs.field(o.class, n).is_some() {
                    let f = self.attr(r, n, sp)?;
                    return self.call(&f, a, kw, sp);
                }
                let t = self.type_name(r);
                if n == "__getitem__" {
                    return self.err("TypeError", format!("'{t}' object is not subscriptable"), sp);
                }
                self.err("AttributeError", format!("'{t}' object has no attribute '{n}'"), sp)
            }
            V::Fn(_) => {
                let f = self.attr(r, n, sp)?;
                self.call(&f, a, kw, sp)
            }
            V::List(l) => {
                let trim = |l: &Rc<ListO>, front: bool| {
                    if let Some(m) = l.maxlen {
                        let mut v = l.v.borrow_mut();
                        while v.len() > m {
                            if front {
                                v.pop_front();
                            } else {
                                v.pop_back();
                            }
                        }
                    }
                };
                Ok(match n {
                    "append" => {
                        if argc != 1 {
                            return self.err("TypeError", format!("list.append() takes exactly one argument ({argc} given)"), sp);
                        }
                        l.v.borrow_mut().push_back(a.pop().unwrap());
                        trim(l, true);
                        V::None
                    }
                    "appendleft" if l.deque => {
                        l.v.borrow_mut().push_front(arg!(0));
                        trim(l, false);
                        V::None
                    }
                    "pop" => {
                        let len = l.v.borrow().len();
                        if len == 0 {
                            return self.err("IndexError", if l.deque { "pop from an empty deque" } else { "pop from empty list" }, sp);
                        }
                        if argc == 0 {
                            l.v.borrow_mut().pop_back().unwrap()
                        } else {
                            let k = match self.index(&a[0].clone(), len, "pop", sp) {
                                Ok(k) => k,
                                Err(Stop::Exc(_)) => return self.err("IndexError", "pop index out of range", sp),
                                Err(e) => return Err(e),
                            };
                            l.v.borrow_mut().remove(k).unwrap()
                        }
                    }
                    "popleft" if l.deque => {
                        let x = l.v.borrow_mut().pop_front();
                        match x {
                            Some(v) => v,
                            None => return self.err("IndexError", "pop from an empty deque", sp),
                        }
                    }
                    "extend" => {
                        let v = self.iter(&arg!(0), sp)?;
                        l.v.borrow_mut().extend(v);
                        trim(l, true);
                        V::None
                    }
                    "extendleft" if l.deque => {
                        for x in self.iter(&arg!(0), sp)? {
                            l.v.borrow_mut().push_front(x);
                        }
                        trim(l, false);
                        V::None
                    }
                    "rotate" if l.deque => {
                        let k = if argc == 0 { 1 } else { self.int(&a[0].clone(), sp)? };
                        let mut v = l.v.borrow_mut();
                        let len = v.len() as i64;
                        if len > 0 {
                            v.rotate_right(k.rem_euclid(len) as usize);
                        }
                        V::None
                    }
                    "insert" => {
                        let i = self.int(&arg!(0), sp)?;
                        let x = arg!(1);
                        let mut v = l.v.borrow_mut();
                        let len = v.len() as i64;
                        let k = if i < 0 { (i + len).max(0) } else { i.min(len) };
                        v.insert(k as usize, x);
                        V::None
                    }
                    "sort" => {
                        let v: Vec<V> = l.v.borrow().iter().cloned().collect();
                        let rev = match kwarg("reverse") {
                            Some(r) => self.truthy(&r, sp)?,
                            None => false,
                        };
                        let v = self.sort(v, kwarg("key"), rev, sp)?;
                        *l.v.borrow_mut() = v.into();
                        V::None
                    }
                    "reverse" => {
                        l.v.borrow_mut().make_contiguous().reverse();
                        V::None
                    }
                    "clear" => {
                        l.v.borrow_mut().clear();
                        V::None
                    }
                    "copy" => self.copy(r, false),
                    "index" | "count" | "remove" => {
                        let x = arg!(0);
                        let v: Vec<V> = l.v.borrow().iter().cloned().collect();
                        let from = if argc > 1 { self.int(&a[1].clone(), sp)? } else { 0 };
                        let from = if from < 0 { (from + v.len() as i64).max(0) } else { from } as usize;
                        let mut c = 0;
                        for (i, y) in v.iter().enumerate().skip(from) {
                            if same(y, &x) || self.eq(y, &x, sp)? {
                                match n {
                                    "index" => return Ok(V::Int(i as i64)),
                                    "remove" => {
                                        l.v.borrow_mut().remove(i);
                                        return Ok(V::None);
                                    }
                                    _ => c += 1,
                                }
                            }
                        }
                        match n {
                            "count" => V::Int(c),
                            "index" => {
                                let r = self.repr(&x, sp)?;
                                return self.err("ValueError", format!("{r} is not in list"), sp);
                            }
                            _ => return self.err("ValueError", "list.remove(x): x not in list", sp),
                        }
                    }
                    _ => return self.no_method(r, n, sp),
                })
            }
            V::Tuple(t) => match n {
                "index" | "count" => {
                    let l = list(t.to_vec());
                    self.method(&l, n, a, kw, sp)
                }
                _ => self.no_method(r, n, sp),
            },
            V::Dict(d) => Ok(match n {
                "get" => {
                    self.hashable(&arg!(0), sp)?;
                    let v = d.d.borrow().get(&a[0]).cloned();
                    v.unwrap_or_else(|| a.get(1).cloned().unwrap_or(V::None))
                }
                "keys" => list(d.d.borrow().keys()),
                "values" | "elements" => {
                    if n == "elements" {
                        let mut o = vec![];
                        for (k, v) in d.d.borrow().iter() {
                            if let V::Int(c) = v {
                                (0..*c).for_each(|_| o.push(k.clone()))
                            }
                        }
                        return Ok(list(o));
                    }
                    list(d.d.borrow().iter().map(|x| x.1.clone()).collect::<Vec<_>>())
                }
                "items" => list(d.d.borrow().iter().map(|x| tuple(vec![x.0.clone(), x.1.clone()])).collect::<Vec<_>>()),
                "pop" => {
                    let x = d.d.borrow_mut().remove(&arg!(0));
                    match (x, a.get(1)) {
                        (Some(v), _) => v,
                        (None, Some(v)) => v.clone(),
                        _ => return self.key_error(&a[0].clone(), sp),
                    }
                }
                "popitem" => {
                    let first = matches!(kwarg("last"), Some(V::Bool(false)));
                    let e = if first { d.d.borrow().first() } else { d.d.borrow().last() };
                    match e {
                        Some((k, v)) => {
                            d.d.borrow_mut().remove(&k);
                            tuple(vec![k, v])
                        }
                        None => return self.key_error(&s("popitem(): dictionary is empty"), sp),
                    }
                }
                "setdefault" => {
                    self.hashable(&arg!(0), sp)?;
                    let v = d.d.borrow().get(&a[0]).cloned();
                    match v {
                        Some(v) => v,
                        None => {
                            let v = a.get(1).cloned().unwrap_or(V::None);
                            d.d.borrow_mut().insert(a[0].clone(), v.clone());
                            v
                        }
                    }
                }
                "update" | "subtract" => {
                    if let Some(x) = a.first() {
                        let x = x.clone();
                        if d.kind == DK::Counter {
                            self.count_into(d, &x, if n == "update" { 1 } else { -1 }, sp)?
                        } else {
                            self.dict_update(d, &x, sp)?
                        }
                    }
                    for (k, v) in kw {
                        d.d.borrow_mut().insert(s(&*k), v);
                    }
                    V::None
                }
                "move_to_end" => {
                    let k = arg!(0);
                    let v = d.d.borrow_mut().remove(&k);
                    let Some(v) = v else { return self.key_error(&k, sp) };
                    if matches!(kwarg("last"), Some(V::Bool(false))) {
                        let mut n = value_dict();
                        n.insert(k, v);
                        d.d.borrow().iter().for_each(|(k, v)| n.insert(k.clone(), v.clone()));
                        *d.d.borrow_mut() = n;
                    } else {
                        d.d.borrow_mut().insert(k, v);
                    }
                    V::None
                }
                "clear" => {
                    d.d.borrow_mut().clear();
                    V::None
                }
                "copy" => self.copy(r, false),
                "most_common" if d.kind == DK::Counter => {
                    let es: Vec<(V, V)> = d.d.borrow().iter().cloned().collect();
                    let mut es = self.most_common(es);
                    if let Some(V::Int(k)) = a.first() {
                        es.truncate((*k).max(0) as usize);
                    }
                    list(es.into_iter().map(|(k, v)| tuple(vec![k, v])).collect::<Vec<_>>())
                }
                "total" if d.kind == DK::Counter => {
                    let v = self.method(r, "values", vec![], vec![], sp)?;
                    self.builtin("sum", vec![v], vec![], sp)?
                }
                _ => return self.no_method(r, n, sp),
            }),
            V::Set(d) => {
                let mut sets = vec![];
                if matches!(n, "union" | "intersection" | "difference" | "symmetric_difference" | "issubset" | "issuperset" | "isdisjoint"
                    | "update" | "intersection_update" | "difference_update" | "symmetric_difference_update")
                {
                    for x in &a {
                        sets.push(self.builtin("set", vec![x.clone()], vec![], sp)?);
                    }
                }
                Ok(match n {
                    "add" => {
                        self.hashable(&arg!(0), sp)?;
                        let mut b = d.d.borrow_mut();
                        if !b.has(&a[0]) {
                            b.insert(a.pop().unwrap(), V::None);
                        }
                        V::None
                    }
                    "remove" | "discard" => {
                        let x = d.d.borrow_mut().remove(&arg!(0));
                        if x.is_none() && n == "remove" {
                            return self.key_error(&a[0].clone(), sp);
                        }
                        V::None
                    }
                    "pop" => {
                        let e = d.d.borrow().first();
                        match e {
                            Some((k, _)) => {
                                d.d.borrow_mut().remove(&k);
                                k
                            }
                            None => return self.key_error(&s("pop from an empty set"), sp),
                        }
                    }
                    "clear" => {
                        d.d.borrow_mut().clear();
                        V::None
                    }
                    "copy" => self.copy(r, false),
                    "union" | "intersection" | "difference" | "symmetric_difference" => {
                        let op = match n {
                            "union" => Op::BitOr,
                            "intersection" => Op::BitAnd,
                            "difference" => Op::Sub,
                            _ => Op::BitXor,
                        };
                        let mut acc = self.copy(r, false);
                        for x in sets {
                            acc = self.bin(op, &acc, &x, sp)?;
                        }
                        acc
                    }
                    "update" | "intersection_update" | "difference_update" | "symmetric_difference_update" => {
                        let op = match n {
                            "update" => Op::BitOr,
                            "intersection_update" => Op::BitAnd,
                            "difference_update" => Op::Sub,
                            _ => Op::BitXor,
                        };
                        for x in sets {
                            if let V::Set(n) = self.bin(op, r, &x, sp)? {
                                let c = n.d.borrow().clone();
                                *d.d.borrow_mut() = c;
                            }
                        }
                        V::None
                    }
                    "issubset" => V::Bool(self.cmp(CmpOp::Le, r, &sets[0], sp)?),
                    "issuperset" => V::Bool(self.cmp(CmpOp::Ge, r, &sets[0], sp)?),
                    "isdisjoint" => {
                        let V::Set(o) = &sets[0] else { unreachable!() };
                        let o = o.d.borrow();
                        let b = d.d.borrow().iter().all(|(k, _)| !o.has(k));
                        V::Bool(b)
                    }
                    _ => return self.no_method(r, n, sp),
                })
            }
            V::Str(t) => {
                let t = &t.s;
                let opt = |me: &mut Self, i: usize| -> R<Option<i64>> {
                    match a.get(i) {
                        None | Some(V::None) => Ok(None),
                        Some(v) => me.int(&v.clone(), sp).map(Some),
                    }
                };
                Ok(match n {
                    "join" => {
                        let v = self.iter(&arg!(0), sp)?;
                        let mut o = String::new();
                        for (i, x) in v.iter().enumerate() {
                            if i > 0 {
                                o.push_str(t);
                            }
                            match x {
                                V::Str(x) => o.push_str(&x.s),
                                _ => {
                                    let ty = self.type_name(x);
                                    return self.err("TypeError", format!("sequence item {i}: expected str instance, {ty} found"), sp);
                                }
                            }
                        }
                        s(o)
                    }
                    "split" | "rsplit" => {
                        let max = match a.get(1).cloned().or(kwarg("maxsplit")) {
                            Some(m) => self.int(&m, sp)?,
                            None => -1,
                        };
                        let v: Vec<V> = match a.first().cloned().or(kwarg("sep")) {
                            None | Some(V::None) => split_ws(t, max).into_iter().map(s).collect(),
                            Some(V::Str(x)) if x.s.is_empty() => return self.err("ValueError", "empty separator", sp),
                            Some(V::Str(x)) if n == "split" => split_on(t, &x.s, max).into_iter().map(s).collect(),
                            Some(V::Str(x)) => rsplit_on(t, &x.s, max).into_iter().map(s).collect(),
                            _ => return self.err("TypeError", "must be str or None", sp),
                        };
                        list(v)
                    }
                    "splitlines" => list(splitlines(t, matches!(a.first(), Some(V::Bool(true)))).into_iter().map(s).collect::<Vec<_>>()),
                    "strip" | "lstrip" | "rstrip" => {
                        let c = match a.first() {
                            Some(V::Str(c)) => Some(&*c.s),
                            _ => None,
                        };
                        s(strip(t, c, n != "rstrip", n != "lstrip"))
                    }
                    "lower" | "casefold" => s(t.to_lowercase()),
                    "upper" => s(t.to_uppercase()),
                    "capitalize" => s(capitalize(t)),
                    "title" => s(title(t)),
                    "swapcase" => s(swapcase(t)),
                    "replace" => {
                        let (x, y) = (sarg!(0), sarg!(1));
                        match opt(self, 2)? {
                            Some(k) if k >= 0 => s(t.replacen(&*x.s, &y.s, k as usize)),
                            _ => s(t.replace(&*x.s, &y.s)),
                        }
                    }
                    "startswith" | "endswith" => {
                        let st = opt(self, 1)?.unwrap_or(0).max(0) as usize;
                        let h = &t[byte_at(t, st)..];
                        let test = |p: &str| if n == "startswith" { h.starts_with(p) } else { h.ends_with(p) };
                        V::Bool(match &arg!(0) {
                            V::Str(p) => test(&p.s),
                            V::Tuple(ps) => ps.iter().any(|p| matches!(p, V::Str(p) if test(&p.s))),
                            _ => return self.err("TypeError", format!("{n} first arg must be str or a tuple of str"), sp),
                        })
                    }
                    "find" | "rfind" | "index" | "rindex" | "count" => {
                        let x = sarg!(0);
                        let len = t.chars().count() as i64;
                        let (st, _, c) = slice_ix(len, opt(self, 1)?, opt(self, 2)?, 1);
                        let (bs, be) = (byte_at(t, st as usize), byte_at(t, (st + c) as usize));
                        let h = &t[bs..be];
                        if n == "count" {
                            return Ok(V::Int(if x.s.is_empty() { c + 1 } else { h.matches(&*x.s).count() as i64 }));
                        }
                        let p = if n.starts_with('r') { h.rfind(&*x.s) } else { h.find(&*x.s) };
                        match p {
                            Some(b) => V::Int(st + h[..b].chars().count() as i64),
                            None if n.ends_with("find") => V::Int(-1),
                            None => return self.err("ValueError", "substring not found", sp),
                        }
                    }
                    "ljust" | "rjust" | "center" => {
                        let w = self.int(&arg!(0), sp)?;
                        let f = match a.get(1) {
                            Some(V::Str(f)) => f.s.chars().next().unwrap_or(' '),
                            _ => ' ',
                        };
                        s(justify(t, w, f, n.as_bytes()[0]))
                    }
                    "zfill" => s(zfill(t, self.int(&arg!(0), sp)?)),
                    "expandtabs" => s(expandtabs(t, opt(self, 0)?.unwrap_or(8))),
                    "partition" | "rpartition" => {
                        let x = sarg!(0);
                        let p = if n == "partition" { t.find(&*x.s) } else { t.rfind(&*x.s) };
                        tuple(match p {
                            Some(i) => vec![s(&t[..i]), s(&*x.s), s(&t[i + x.s.len()..])],
                            None if n == "partition" => vec![s(&**t), s(""), s("")],
                            None => vec![s(""), s(""), s(&**t)],
                        })
                    }
                    "removeprefix" => s(t.strip_prefix(&*sarg!(0).s).unwrap_or(t)),
                    "removesuffix" => s(t.strip_suffix(&*sarg!(0).s).unwrap_or(t)),
                    "format" => {
                        let mut o = String::new();
                        let mut auto = 0;
                        let mut c = t.chars().peekable();
                        while let Some(x) = c.next() {
                            if (x == '{' || x == '}') && c.peek() == Some(&x) {
                                c.next();
                                o.push(x);
                            } else if x == '{' {
                                let f: String = c.by_ref().take_while(|c| *c != '}').collect();
                                let (nm, spec) = f.split_once(':').unwrap_or((&f, ""));
                                let (nm, conv) = nm.split_once('!').unwrap_or((nm, ""));
                                let v = if nm.is_empty() {
                                    auto += 1;
                                    a.get(auto - 1).cloned()
                                } else if let Ok(i) = nm.parse::<usize>() {
                                    a.get(i).cloned()
                                } else {
                                    kwarg(nm)
                                };
                                let Some(v) = v else {
                                    return self.err("IndexError", "Replacement index out of range for positional args tuple", sp);
                                };
                                let v = if conv == "r" { s(self.repr(&v, sp)?) } else { v };
                                o.push_str(&self.format(&v, spec, sp)?);
                            } else {
                                o.push(x)
                            }
                        }
                        s(o)
                    }
                    "encode" => return self.err("AttributeError", "bytes are not supported", sp),
                    _ if n.starts_with("is") => V::Bool(str_test(t, n)),
                    _ => return self.no_method(r, n, sp),
                })
            }
            V::Int(_) | V::Big(_) => match n {
                "bit_length" => Ok(V::Int(to_big(r).bits() as i64)),
                "bit_count" => Ok(V::Int(to_big(r).abs().to_str_radix(2).matches('1').count() as i64)),
                _ => self.no_method(r, n, sp),
            },
            V::Float(f) => match n {
                "is_integer" => Ok(V::Bool(f.fract() == 0.0)),
                _ => self.no_method(r, n, sp),
            },
            V::File(f) => Ok(match n {
                "read" => {
                    let t = f.text.borrow();
                    let r = s(&t[f.pos.get()..]);
                    f.pos.set(t.len());
                    r
                }
                "readline" => {
                    let t = f.text.borrow();
                    let r = t[f.pos.get()..].split_inclusive('\n').next().unwrap_or("").to_string();
                    f.pos.set(f.pos.get() + r.len());
                    s(r)
                }
                "readlines" => list(self.iter(r, sp)?),
                "write" => {
                    let t = sarg!(0);
                    if f.mode == b'r' {
                        return self.err("OSError", "not writable", sp);
                    }
                    if let Err(e) = host::with(|h| h.write_file(&f.path, &t.s, true)) {
                        return self.host_err(e, sp);
                    }
                    V::Int(t.len() as i64)
                }
                "close" | "flush" => V::None,
                _ => return self.no_method(r, n, sp),
            }),
            _ => self.no_method(r, n, sp),
        }
    }
    fn no_method<T>(&mut self, r: &V, n: &str, sp: Span) -> R<T> {
        let t = self.type_name(r);
        self.err("AttributeError", format!("'{t}' object has no attribute '{n}'"), sp)
    }
}

fn value_dict() -> crate::value::Dict {
    Default::default()
}
pub fn dunder(op: Op) -> &'static str {
    match op {
        Op::Add => "__add__",
        Op::Sub => "__sub__",
        Op::Mul => "__mul__",
        Op::Div => "__truediv__",
        Op::FloorDiv => "__floordiv__",
        Op::Mod => "__mod__",
        Op::Pow => "__pow__",
        Op::BitAnd => "__and__",
        Op::BitOr => "__or__",
        Op::BitXor => "__xor__",
        Op::Shl => "__lshift__",
        Op::Shr => "__rshift__",
    }
}
pub fn to_big(v: &V) -> BigInt {
    match v {
        V::Int(i) => BigInt::from(*i),
        V::Bool(b) => BigInt::from(*b as i64),
        V::Big(b) => (**b).clone(),
        _ => BigInt::zero(),
    }
}
pub fn f_to_int(f: f64) -> V {
    if f.abs() < 9.2e18 {
        V::Int(f as i64)
    } else {
        big(num_traits::FromPrimitive::from_f64(f).unwrap_or_default())
    }
}
/// Compare an int with a float exactly.
pub fn cmp_if(i: i64, f: f64) -> Option<Ordering> {
    if f.is_nan() {
        return None;
    }
    if f >= 9.3e18 {
        return Some(Ordering::Less);
    }
    if f <= -9.3e18 {
        return Some(Ordering::Greater);
    }
    let t = f.trunc();
    Some((i as i128).cmp(&(t as i128)).then_with(|| 0.0f64.partial_cmp(&(f - t)).unwrap()))
}

pub fn string_const(b: &str) -> Option<&'static str> {
    Some(match b {
        "string.ascii_lowercase" => "abcdefghijklmnopqrstuvwxyz",
        "string.ascii_uppercase" => "ABCDEFGHIJKLMNOPQRSTUVWXYZ",
        "string.ascii_letters" => "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ",
        "string.digits" => "0123456789",
        "string.hexdigits" => "0123456789abcdefABCDEF",
        "string.punctuation" => "!\"#$%&'()*+,-./:;<=>?@[\\]^_`{|}~",
        "string.whitespace" => " \t\n\r\x0b\x0c",
        _ => return None,
    })
}

pub enum MathR {
    F(f64),
    /// Integral float to hand back as an int.
    I(f64),
    B(bool),
}
pub fn math(f: &str, x: f64, y: Option<f64>) -> Result<MathR, (&'static str, String)> {
    let dom = |m: &str| Err(("ValueError", m.to_string()));
    let fin = |r: f64| {
        if r.is_infinite() && x.is_finite() {
            Err(("OverflowError", "math range error".to_string()))
        } else {
            Ok(MathR::F(r))
        }
    };
    match f {
        "floor" | "ceil" | "trunc" => {
            if x.is_nan() {
                return Err(("ValueError", "cannot convert float NaN to integer".into()));
            }
            if x.is_infinite() {
                return Err(("OverflowError", "cannot convert float infinity to integer".into()));
            }
            Ok(MathR::I(match f {
                "floor" => x.floor(),
                "ceil" => x.ceil(),
                _ => x.trunc(),
            }))
        }
        "sqrt" if x < 0.0 => dom(&format!("expected a nonnegative input, got {}", float_repr(x))),
        "log" | "log2" | "log10" if x <= 0.0 => dom(&format!("expected a positive input, got {}", float_repr(x))),
        "asin" | "acos" if x.abs() > 1.0 => dom(&format!("expected a number in range from -1 up to 1, got {}", float_repr(x))),
        "sin" | "cos" | "tan" if x.is_infinite() => dom(&format!("expected a finite input, got {}", float_repr(x))),
        "isnan" => Ok(MathR::B(x.is_nan())),
        "isinf" => Ok(MathR::B(x.is_infinite())),
        "isfinite" => Ok(MathR::B(x.is_finite())),
        "exp" => fin(x.exp()),
        "sinh" => fin(x.sinh()),
        "cosh" => fin(x.cosh()),
        "pow" => fin(x.powf(y.unwrap_or(1.0))),
        "log" => Ok(MathR::F(match y {
            Some(b) => x.ln() / b.ln(),
            None => x.ln(),
        })),
        _ => Ok(MathR::F(match f {
            "sqrt" => x.sqrt(),
            "sin" => x.sin(),
            "cos" => x.cos(),
            "tan" => x.tan(),
            "asin" => x.asin(),
            "acos" => x.acos(),
            "atan" => x.atan(),
            "tanh" => x.tanh(),
            "log2" => x.log2(),
            "log10" => x.log10(),
            "fabs" => x.abs(),
            "atan2" => x.atan2(y.unwrap_or(0.0)),
            "hypot" => x.hypot(y.unwrap_or(0.0)),
            "copysign" => x.copysign(y.unwrap_or(1.0)),
            "fmod" => {
                if y == Some(0.0) {
                    return dom("math domain error");
                }
                x % y.unwrap_or(1.0)
            }
            _ => return Err(("NameError", format!("math.{f} is not available"))),
        })),
    }
}
