//! Reference engine: a direct, exact implementation of the semantics. It handles integers of any
//! size, knows every variable's value when something fails, and is the yardstick the native
//! compiler is tested against.
use crate::ast::*;
use crate::classes::*;
use crate::host;
use crate::num::*;
use crate::objects::{dec_name, known_dec};
use crate::stdlib::*;
use crate::prelude;
use crate::value::*;
use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{One, Pow, Signed, ToPrimitive, Zero};
use std::cell::{Cell, RefCell};
use crate::mem::STOP;
use std::cmp::Ordering;
use std::sync::atomic::Ordering::Relaxed;
use std::collections::VecDeque;
use crate::value::HashMap;
use std::rc::Rc;

/// Built-in functions with a short cut, see `short_cut`.
#[derive(Clone, Copy, PartialEq)]
enum Q {
    No,
    Len,
    Abs,
    Max,
    Min,
    Range,
    Ord,
    Sqrt,
}

pub struct Frame {
    pub l: Vec<V>,
    pub free: Rc<Vec<V>>,
    pub f: Rc<Func>,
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
    /// Comes from a `raise` in the program, not from an operation that failed.
    pub raised: bool,
    /// Both sides of the comparison an `assert` found false.
    pub sides: Option<(String, String)>,
}
pub enum Stop {
    Exc(Box<ExcI>),
    /// The program ends here: see `halted`. Kept out of the value so that results stay small.
    Halt,
}
thread_local! { static HALT: Cell<Option<i32>> = const { Cell::new(None) }; }
pub fn exit(code: i32) -> Stop {
    HALT.set(Some(code));
    Stop::Halt
}
/// Step budget used up.
pub fn spent() -> Stop {
    HALT.set(None);
    Stop::Halt
}
/// Go on ending as before, after code that ran on the way out.
pub fn resume_halt(why: Option<i32>) {
    HALT.set(why)
}
/// Why the program ends: `Some` exit code, or `None` when the budget is used up.
pub fn halted() -> Option<i32> {
    HALT.get()
}
pub type R<T> = Result<T, Stop>;

pub enum Flow {
    Next,
    Break,
    Continue,
    Return(V),
}

pub struct Interp {
    pub m: Rc<Module>,
    pub cs: Rc<Classes>,
    pub g: Vec<V>,
    pub(crate) funcs: Vec<V>,
    pub(crate) classes: Vec<V>,
    builtins: Vec<V>,
    codes: Vec<Q>,
    pub(crate) statics: Vec<Vec<V>>,
    memo: HashMap<u32, Memo>,
    /// Default arguments of plain functions, made once when the `def` runs.
    defaults: HashMap<u32, Rc<Vec<V>>>,
    /// What `__name__` says.
    pub name: &'static str,
    pub steps: u64,
    pub max_steps: u64,
    pub(crate) depth: usize,
    pub max_depth: usize,
    pub(crate) tries: usize,
    pub(crate) handling: Vec<V>,
    pub(crate) rng: Mt,
    /// Statements with a `yield` inside, by function.
    pub(crate) marks: HashMap<u32, Rc<std::collections::HashSet<*const Stmt>>>,
    /// What methods use from the function around their class, by class and function.
    pub(crate) cfree: HashMap<(u32, u32), Rc<Vec<V>>>,
    pub(crate) nothing: Rc<Vec<V>>,
    /// Class variables a class did not declare.
    pub(crate) cattrs: HashMap<(u32, Rc<str>), V>,
    /// Attributes set on functions, by address.
    pub(crate) fattrs: HashMap<usize, (V, Vec<(Rc<str>, V)>)>,
    /// Some class variable has a `__set__`.
    pub(crate) descs: bool,
    pub(crate) finfo: HashMap<(u32, Rc<str>), crate::objects::FieldInfo>,
    pub(crate) class_ids: HashMap<u32, u32>,
    /// Classes whose statement has run.
    pub(crate) ran: std::collections::HashSet<u32>,
    /// Classes whose body is running.
    pub(crate) body_of: Vec<u32>,
    /// Containers being printed, to stop at one that holds itself.
    printing: Vec<*const u8>,
    /// What `deepcopy` has copied so far.
    copied: Vec<(V, V)>,
    pub(crate) regexes: crate::re::Cache,
    /// Library values that are worked out when first used: the function that makes each, then the value.
    consts: HashMap<Rc<str>, (u32, Option<V>)>,
    /// Where `sys.stdout` and `sys.stderr` go instead.
    pub(crate) redirect: [Option<V>; 2],
}
#[derive(Default)]
pub(crate) struct Memo {
    d: Dict,
    hits: i64,
    misses: i64,
}

thread_local! { static CUR: Cell<*mut Interp> = const { Cell::new(std::ptr::null_mut()) }; }
pub fn cur() -> Option<&'static mut Interp> {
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
        let free = i.mfree(i.cs.method(o.class, "__hash__").unwrap().2, &f);
        return match i.call_user(&f, &free, vec![v.clone()], vec![], Span::default()) {
            Ok(V::Int(h)) => h,
            Ok(b @ V::Big(_)) => hash_i64(&b),
            _ => 0,
        };
    }
    if let Some(x) = i.inner(v) {
        return hash_i64(&x);
    }
    if i.cs.v[o.class as usize].dataclass && !i.cs.v[o.class as usize].no_eq {
        return hash_i64(&i.compared_fields(o));
    }
    Rc::as_ptr(o) as *const u8 as i64 >> 4
}

pub const NOSPAN: Span = Span { s: 0, e: 0 };

impl Interp {
    pub fn new(m: Rc<Module>, cs: Rc<Classes>) -> Interp {
        let fv = |f: FnV| V::Fn(Rc::new(f));
        let none = Rc::new(vec![]);
        Interp {
            g: vec![V::Undef; m.globals.len()],
            funcs: m.funcs.iter().map(|f| fv(FnV::User { f: f.clone(), free: none.clone(), bound: None, defs: none.clone() })).collect(),
            classes: (0..cs.v.len() as u32).map(|i| fv(FnV::Class(i))).collect(),
            codes: m
                .builtins
                .iter()
                .map(|b| match &**b {
                    "len" => Q::Len,
                    "abs" => Q::Abs,
                    "max" => Q::Max,
                    "min" => Q::Min,
                    "range" => Q::Range,
                    "ord" => Q::Ord,
                    "math.sqrt" => Q::Sqrt,
                    _ => Q::No,
                })
                .collect(),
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
            memo: HashMap::default(),
            defaults: HashMap::default(),
            name: "__main__",
            steps: 0,
            max_steps: u64::MAX,
            depth: 0,
            max_depth: 1000,
            tries: 0,
            handling: vec![],
            rng: Mt::new(host::with(|h| h.seed())),
            marks: HashMap::default(),
            cfree: HashMap::default(),
            nothing: none,
            cattrs: HashMap::default(),
            fattrs: HashMap::default(),
            descs: false,
            finfo: HashMap::default(),
            class_ids: cs.v.iter().enumerate().filter_map(|(i, c)| c.decl.as_ref().map(|d| (d.id, i as u32))).collect(),
            ran: Default::default(),
            body_of: vec![],
            printing: vec![],
            copied: vec![],
            regexes: Default::default(),
            consts: HashMap::default(),
            redirect: [None, None],
            m,
            cs,
        }
        .with_library()
    }
    /// Library functions whose names say how they are to be used.
    fn with_library(mut self) -> Interp {
        for (i, f) in self.m.funcs.iter().enumerate().filter(|(_, f)| f.span.s >= self.m.user_len) {
            let Some((m, n)) = f.name.split_once("__") else { continue };
            if let Some(n) = n.strip_prefix("_const_") {
                self.consts.insert(format!("{m}.{n}").into(), (i as u32, None));
            } else if let Some(n) = n.strip_prefix("_lazy_") {
                // Compiled code builds whole lists; here, items come one at a time.
                let name = format!("{m}__{n}");
                if let Some(k) = self.m.funcs.iter().position(|f| *f.name == *name) {
                    self.funcs[k] = self.funcs[i].clone();
                }
            }
        }
        self
    }

    /// Run the top-level code.
    pub fn run_main(&mut self) -> R<()> {
        let mut fr = self.begin()?;
        self.top(&self.m.main.clone().body, &mut fr)
    }
    /// Set up a top-level frame without running anything in it.
    pub fn begin(&mut self) -> R<Frame> {
        self.enter();
        let main = self.m.main.clone();
        let n = main.scope.borrow().locals.len();
        let mut fr = Frame { l: vec![V::Undef; n], free: Rc::new(vec![]), f: main };
        if self.statics.is_empty() {
            self.statics = self.cs.v.iter().map(|c| vec![V::Undef; c.statics.len()]).collect();
            // The library's own classes exist from the start.
            let m = self.m.clone();
            for c in m.classes.iter().filter(|c| c.span.s >= m.user_len) {
                self.run_class(c, &mut fr)?;
            }
            for (i, f) in m.funcs.iter().enumerate().filter(|(_, f)| f.span.s >= m.user_len) {
                if f.name.ends_with("___init") {
                    self.call(&self.funcs[i].clone(), vec![], vec![], NOSPAN)?;
                }
            }
        }
        Ok(fr)
    }
    /// Members of an enum.
    pub fn static_values(&self, c: u32) -> Vec<V> {
        self.members(c)
    }
    /// Run some top-level statements.
    pub fn top(&mut self, b: &[Stmt], fr: &mut Frame) -> R<()> {
        match self.block(b, fr) {
            Ok(_) => Ok(()),
            Err(e) => Err(self.traced(e, fr)),
        }
    }
    pub fn enter(&mut self) {
        CUR.with(|c| c.set(self as *mut _));
    }

    // -------------------------------------------------------------- errors

    pub fn err<T>(&mut self, name: &str, msg: impl Into<String>, span: Span) -> R<T> {
        let class = self.cs.exc(name);
        let msg = msg.into();
        let o = obj(class, vec![tuple(if msg.is_empty() { vec![] } else { vec![s(msg)] })]);
        Err(self.raise(o, span, false))
    }
    pub(crate) fn host_err<T>(&mut self, e: String, span: Span) -> R<T> {
        let (n, m) = e.split_once(':').unwrap_or(("OSError", &e));
        self.err(n, m, span)
    }
    pub(crate) fn raise(&mut self, obj: V, span: Span, raised: bool) -> Stop {
        Stop::Exc(Box::new(ExcI { obj, span, trace: vec![], raised, sides: None }))
    }
    /// Record where a frame was when an error nobody catches passed through it.
    pub(crate) fn traced(&mut self, e: Stop, fr: &Frame) -> Stop {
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
                if matches!(v, V::Undef | V::Fn(_)) || locals.len() >= 12 || n.ends_with('.') {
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

    pub(crate) fn block(&mut self, b: &[Stmt], fr: &mut Frame) -> R<Flow> {
        for s in b {
            match self.stmt(s, fr)? {
                Flow::Next => {}
                f => return Ok(f),
            }
        }
        Ok(Flow::Next)
    }

    /// Whether a condition holds. `sp` is where to report that it is neither true nor false.
    pub(crate) fn test(&mut self, e: &Expr, fr: &mut Frame, sp: Span) -> R<bool> {
        match &e.k {
            EK::Cmp(a, v) => {
                if let [(op, b)] = &v[..] {
                    let l = self.operand(a, fr)?;
                    let r = self.operand(b, fr)?;
                    let t = self.cmp(*op, &l, &r, e.span);
                    done(l);
                    done(r);
                    return t;
                }
                Ok(self.compared(a, v, fr, e.span)?.is_none())
            }
            EK::Un(UnOp::Not, a) => Ok(!self.test(a, fr, e.span)?),
            EK::And(v) => {
                for x in v {
                    if !self.test(x, fr, x.span)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            EK::Or(v) => {
                for x in v {
                    if self.test(x, fr, x.span)? {
                        return Ok(true);
                    }
                }
                Ok(false)
            }
            _ => {
                let v = self.eval(e, fr)?;
                self.truthy(&v, sp)
            }
        }
    }

    /// Evaluate a comparison chain. When it is false, give the two values that made it so.
    fn compared(&mut self, a: &Expr, v: &[(CmpOp, Expr)], fr: &mut Frame, sp: Span) -> R<Option<(V, V)>> {
        let mut l = self.eval(a, fr)?;
        for (op, b) in v {
            let r = self.eval(b, fr)?;
            if !self.cmp(*op, &l, &r, sp)? {
                return Ok(Some((l, r)));
            }
            l = r;
        }
        Ok(None)
    }
    /// Count one slow operation as many steps, when steps are limited.
    pub(crate) fn charge(&mut self, n: u64) -> R<()> {
        if self.max_steps != u64::MAX {
            self.steps = self.steps.saturating_add(n);
            if self.steps > self.max_steps {
                return Err(spent());
            }
        }
        Ok(())
    }
    /// How often to repeat something of this many bytes, if the result can exist at all.
    fn times(&mut self, n: i64, each: usize, sp: Span) -> R<usize> {
        let n = if each == 0 { 0 } else { n.max(0) };
        match n.checked_mul(each.max(1) as i64) {
            Some(b) if b < (isize::MAX / 2) as i64 => {
                self.charge(b as u64 / 64)?;
                if !crate::mem::fits(b as usize) {
                    return self.err("MemoryError", "", sp);
                }
                Ok(n as usize)
            }
            _ => self.err("MemoryError", "", sp),
        }
    }
    #[inline(always)]
    pub(crate) fn tick(&mut self) -> R<()> {
        self.steps += 1;
        #[cfg(target_arch = "wasm32")]
        if self.steps & 0x3ff == 0 {
            crate::wasm::look();
        }
        if self.steps > self.max_steps || STOP.load(Relaxed) != 0 {
            return Err(spent());
        }
        Ok(())
    }

    pub(crate) fn stmt(&mut self, st: &Stmt, fr: &mut Frame) -> R<Flow> {
        self.tick()?;
        match &st.k {
            SK::Expr(e) => {
                self.eval(e, fr)?;
            }
            SK::Assign(ts, v) => {
                let v = self.operand(v, fr)?;
                if let [t] = &ts[..] {
                    self.assign(t, v, fr)?;
                } else {
                    for t in ts {
                        self.assign(t, v.clone(), fr)?;
                    }
                }
            }
            SK::Aug(t, op, v) => self.aug(t, *op, v, fr)?,
            SK::Ann(t, _, v) => {
                if let Some(v) = v {
                    let x = self.eval(v, fr)?;
                    self.assign(t, x, fr)?;
                }
            }
            SK::If(c, a, b) => {
                return if self.test(c, fr, st.span)? { self.block(a, fr) } else { self.block(b, fr) };
            }
            SK::While(c, a, b) => {
                loop {
                    if !self.test(c, fr, c.span)? {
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
            SK::Return(v) => {
                let v = match v {
                    Some(e) => self.operand(e, fr)?,
                    None => V::None,
                };
                return Ok(Flow::Return(v));
            }
            SK::Pass => {}
            _ => return self.stmt_more(st, fr),
        }
        Ok(Flow::Next)
    }
    #[inline(never)]
    fn stmt_more(&mut self, st: &Stmt, fr: &mut Frame) -> R<Flow> {
        match &st.k {
            SK::For(t, i, a, b) => {
                let it = self.eval(i, fr)?;
                let mut n = 0i64;
                let lazy = match &it {
                    V::Range(..) | V::List(_) => None,
                    _ => Some(self.iterator(&it, i.span)?),
                };
                loop {
                    let x = match &it {
                        V::Range(r) => {
                            let (s, st, c) = &**r;
                            if n >= *c {
                                break;
                            }
                            V::Int(s + n * st)
                        }
                        V::List(l) => match l.v.borrow().get(n as usize) {
                            Some(x) => x.clone(),
                            None => break,
                        },
                        _ => match self.next(lazy.as_ref().unwrap(), i.span)? {
                            Some(x) => x,
                            None => break,
                        },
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
                        self.keep_defaults(f, fr)?;
                        return Ok(Flow::Next);
                    }
                }
                let mut v = self.closure(f, fr)?;
                for d in f.decorators.iter().rev() {
                    v = if !known_dec(d) {
                        let g = self.eval(d, fr)?;
                        self.call(&g, vec![v], vec![], d.span)?
                    } else if matches!(dec_name(d), "cache" | "lru_cache") {
                        self.memoize(v, d, fr)?
                    } else {
                        v
                    };
                }
                self.assign(n, v, fr)?;
            }
            SK::Class(c) => self.run_class(c, fr)?,
            SK::Raise(e) => {
                let v = match e {
                    Some(e) => self.eval(e, fr)?,
                    None => match self.handling.last() {
                        Some(v) => v.clone(),
                        None => return self.err("RuntimeError", "No active exception to reraise", st.span),
                    },
                };
                return Err(self.throw(v, e.is_some(), st.span));
            }
            SK::Try(b, hs, e, f) => {
                self.tries += !hs.is_empty() as usize;
                let r = self.block(b, fr);
                self.tries -= !hs.is_empty() as usize;
                let r = match self.exit_as_exc(r, hs) {
                    Ok(Flow::Next) => self.block(e, fr),
                    Err(Stop::Exc(x)) => match self.find_handler(&x, hs, fr) {
                        Ok(Some(h)) => {
                            self.handling.push(x.obj.clone());
                            let r = self.block(&h.body, fr);
                            self.handling.pop();
                            r
                        }
                        Ok(None) => Err(Stop::Exc(x)),
                        Err(e) => Err(e),
                    },
                    r => r,
                };
                let why = halted();
                if !f.is_empty() && !(matches!(r, Err(Stop::Halt)) && why.is_none()) {
                    match self.block(f, fr)? {
                        Flow::Next => {}
                        fl => return Ok(fl),
                    }
                    HALT.set(why);
                }
                return r;
            }
            SK::With(items, b) => {
                let mut open = vec![];
                let r = match self.enter_with(items, &mut open, fr) {
                    Ok(()) => self.block(b, fr),
                    Err(e) => Err(e),
                };
                return self.leave(open, r, st.span);
            }
            SK::Assert(c, m) => {
                let (bad, sides) = match &c.k {
                    EK::Cmp(a, v) => {
                        let s = self.compared(a, v, fr, c.span)?;
                        let plain = |e: &Expr| matches!(e.k, EK::Name(..) | EK::Int(_) | EK::Float(_) | EK::Str(_) | EK::Bool(_) | EK::None);
                        let clear = plain(a) && v.iter().all(|x| plain(&x.1));
                        (s.is_some(), s.filter(|_| !clear))
                    }
                    _ => {
                        let v = self.eval(c, fr)?;
                        (!self.truthy(&v, c.span)?, None)
                    }
                };
                if bad {
                    let msg = match m {
                        Some(m) => {
                            let v = self.eval(m, fr)?;
                            self.str(&v, m.span)?
                        }
                        None => String::new(),
                    };
                    let mut e = self.err::<()>("AssertionError", msg, c.span).unwrap_err();
                    if let (Stop::Exc(x), Some((a, b)), 0) = (&mut e, sides, self.tries) {
                        x.sides = Some((self.short(&a), self.short(&b)));
                    }
                    return Err(e);
                }
            }
            SK::Match(e, cs) => {
                let v = self.eval(e, fr)?;
                if let Some(c) = self.select(&v, cs, fr)? {
                    return self.block(&c.body, fr);
                }
            }
            SK::Break => return Ok(Flow::Break),
            SK::Continue => return Ok(Flow::Continue),
            SK::Del(v) => {
                for e in v {
                    match &e.k {
                        EK::Index(a, i) => {
                            let (a, i) = (self.eval(a, fr)?, self.eval(i, fr)?);
                            match &self.inner(&a).filter(|_| !matches!(&a, V::Obj(o) if self.cs.has(o.class, "__delitem__"))).unwrap_or(a) {
                                a @ V::Obj(_) => {
                                    self.method(a, "__delitem__", vec![i], vec![], e.span)?;
                                }
                                V::Dict(d) => {
                                    let r = d.d.borrow_mut().remove(&i);
                                    if r.is_none() {
                                        return self.key_error(&i, e.span);
                                    }
                                }
                                V::List(l) => {
                                    let n = l.v.borrow().len();
                                    let k = self.index(&i, n, "list assignment", e.span)?;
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
                        EK::Attr(o, n) if self.m.res(e).is_none() => {
                            let v = self.eval(o, fr)?;
                            self.drop_attr(&v, n, false, e.span)?;
                        }
                        EK::Name(n, r) => {
                            self.load(r.get(), n, fr, e.span)?;
                            self.assign(e, V::Undef, fr)?
                        }
                        _ => self.assign(e, V::Undef, fr)?,
                    }
                }
            }
            _ => {}
        }
        Ok(Flow::Next)
    }


    /// An exception for `raise v`.
    pub fn throw(&mut self, v: V, fresh: bool, sp: Span) -> Stop {
        let v = match &v {
            V::Fn(f) if matches!(**f, FnV::Class(_)) => match self.call(&v, vec![], vec![], sp) {
                Ok(v) => v,
                Err(e) => return e,
            },
            _ => v,
        };
        let V::Obj(o) = &v else {
            return self.err::<()>("TypeError", "exceptions must derive from BaseException", sp).unwrap_err();
        };
        if !self.cs.v[o.class as usize].is_exc {
            return self.err::<()>("TypeError", "exceptions must derive from BaseException", sp).unwrap_err();
        }
        if fresh {
            if let Some(h) = self.handling.last().filter(|h| !same(h, &v)) {
                let mut x = o.x.borrow_mut();
                if !x.iter().any(|k| &*k.0 == "__context__") {
                    x.push(("__context__".into(), h.clone()));
                }
            }
        }
        if self.is_exc(&v, "SystemExit") && self.tries == 0 {
            return self.exit_code(&v);
        }
        self.raise(v, sp, true)
    }
    /// `raise SystemExit(x)` and `sys.exit(x)` are the same thing.
    fn exit_code(&mut self, v: &V) -> Stop {
        let code = self.attr(v, "code", NOSPAN).unwrap_or(V::None);
        match code {
            V::None => exit(0),
            V::Int(i) => exit(i as i32),
            V::Bool(b) => exit(b as i32),
            v => {
                let m = self.str(&v, NOSPAN).unwrap_or_default();
                self.complain(&format!("{m}\n"));
                exit(1)
            }
        }
    }
    pub fn exit_as_exc(&mut self, r: R<Flow>, hs: &[Handler]) -> R<Flow> {
        match r {
            Err(Stop::Halt) if halted().is_some() && hs.iter().any(|h| h.types.is_empty() || h.types.iter().any(|t| matches!(dec_name(t), "SystemExit" | "BaseException"))) => {
                let class = self.cs.exc("SystemExit");
                let o = obj(class, vec![tuple(vec![V::Int(halted().unwrap_or(0) as i64)])]);
                Err(self.raise(o, NOSPAN, true))
            }
            r => r,
        }
    }
    /// The first `case` that fits.
    pub fn select<'a>(&mut self, v: &V, cs: &'a [Case], fr: &mut Frame) -> R<Option<&'a Case>> {
        for c in cs {
            if self.pat(&c.pat, v, fr, c.span)? {
                if let Some(g) = &c.guard {
                    let g = self.eval(g, fr)?;
                    if !self.truthy(&g, c.span)? {
                        continue;
                    }
                }
                return Ok(Some(c));
            }
        }
        Ok(None)
    }
    /// The `except` block for this error, with its name bound.
    pub fn find_handler<'a>(&mut self, x: &ExcI, hs: &'a [Handler], fr: &mut Frame) -> R<Option<&'a Handler>> {
        for h in hs {
            let mut hit = h.types.is_empty();
            for t in &h.types {
                let t = self.eval(t, fr)?;
                hit |= self.is_instance(&x.obj, &t, h.span)?;
            }
            if hit {
                if let Some(n) = &h.name {
                    self.assign(n, x.obj.clone(), fr)?;
                }
                return Ok(Some(h));
            }
        }
        Ok(None)
    }
    pub fn memo_clear(&mut self, id: u32) {
        self.memo.remove(&id);
    }
    pub fn memo_stats(&self, id: u32) -> (i64, i64, usize) {
        self.memo.get(&id).map_or((0, 0, 0), |m| (m.hits, m.misses, m.d.len()))
    }
    pub fn memoize(&mut self, f: V, d: &Expr, fr: &mut Frame) -> R<V> {
        let max = self.memo_size(d, fr)?;
        Ok(V::Fn(Rc::new(FnV::Memo(f, RefCell::default(), Cell::new([0; 2]), max))))
    }
    /// `maxsize` of `@lru_cache`; `None` is no limit.
    pub fn memo_size(&mut self, d: &Expr, fr: &mut Frame) -> R<Option<usize>> {
        if dec_name(d) == "cache" {
            return Ok(None);
        }
        let EK::Call(_, a, kw) = &d.k else { return Ok(Some(128)) };
        match a.first().or(kw.iter().find(|k| &*k.0 == "maxsize").map(|k| &k.1)) {
            None => Ok(Some(128)),
            Some(e) => Ok(match self.eval(e, fr)? {
                V::Int(i) => Some(i.max(0) as usize),
                _ => None,
            }),
        }
    }

    pub(crate) fn closure(&mut self, f: &Rc<Func>, fr: &mut Frame) -> R<V> {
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

    pub(crate) fn assign(&mut self, t: &Expr, v: V, fr: &mut Frame) -> R<()> {
        match &t.k {
            EK::Name(_, r) => match r.get() {
                Res::Local(i) => match &mut fr.l[i as usize] {
                    V::Cell(c) => *c.borrow_mut() = v,
                    s @ (V::Int(_) | V::Float(_) | V::Undef | V::None | V::Bool(_)) => done(std::mem::replace(s, v)),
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
                        if matches!(v, V::List(_) | V::Tuple(_) | V::Dict(_)) {
                            format!("too many values to unpack (expected {}, got {})", ts.len(), xs.len())
                        } else {
                            format!("too many values to unpack (expected {})", ts.len())
                        }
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
                if let EK::Attr(o, n) = &a.k {
                    if &**n == "__dict__" {
                        let (o, i) = (self.eval(o, fr)?, self.eval(i, fr)?);
                        let n = self.str(&i, t.span)?;
                        self.native_call(u32::MAX, &o, "__setattr__", vec![s(n), v], vec![], t.span)?;
                        return Ok(());
                    }
                }
                let a = self.operand(a, fr)?;
                let i = self.operand(i, fr)?;
                if let (V::List(l), V::Int(k)) = (&a, &i) {
                    let mut l = l.v.borrow_mut();
                    let k = if *k < 0 { k + l.len() as i64 } else { *k };
                    if let Some(p) = l.get_mut(k as usize) {
                        let old = std::mem::replace(p, v);
                        drop(l);
                        done(old);
                        return Ok(());
                    }
                    drop(l);
                    return self.set_item(&a, i, v, t.span);
                }
                self.set_item(&a, i, v, t.span)?;
            }
            EK::Slice(a, x, y, z) => {
                let a = self.eval(a, fr)?;
                let a = self.inner(&a).unwrap_or(a);
                if let V::Bytes(b) = &a {
                    let n = b.b.borrow().len();
                    let (s, _, c) = self.slice(x, y, z, n, fr)?;
                    let new = self.to_bytes(&v, t.span)?;
                    b.b.borrow_mut().splice(s as usize..(s + c) as usize, new);
                    return Ok(());
                }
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
            EK::Attr(_, n) if matches!(self.m.builtin(t), Some("sys.stdout" | "sys.stderr")) => {
                let own = matches!(&v, V::File(f) if *f.path == format!("<{n}>"));
                self.redirect[(&**n == "stderr") as usize] = if own { None } else { Some(v) };
            }
            EK::Attr(o, n) => {
                let ov = self.operand(o, fr)?;
                self.set_attr(&ov, n, v, t.span)?;
            }
            _ => {}
        }
        Ok(())
    }
    pub fn set_item(&mut self, a: &V, i: V, v: V, span: Span) -> R<()> {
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
            V::Obj(o) => {
                if !self.cs.has(o.class, "__setitem__") {
                    if let Some(x) = self.inner(a) {
                        return self.set_item(&x, i, v, span);
                    }
                    let t = self.type_name(a);
                    return self.err("TypeError", format!("'{t}' object does not support item assignment"), span);
                }
                self.method(a, "__setitem__", vec![i, v], vec![], span).map(|_| ())
            }
            V::Bytes(b) if b.array => {
                let n = b.b.borrow().len();
                let k = self.index(&i, n, "bytearray", span)?;
                let x = self.byte(&v, span)?;
                b.b.borrow_mut()[k] = x;
                Ok(())
            }
            _ => {
                let t = self.type_name(a);
                self.err("TypeError", format!("'{t}' object does not support item assignment"), span)
            }
        }
    }

    fn aug(&mut self, t: &Expr, op: Op, v: &Expr, fr: &mut Frame) -> R<()> {
        let sp = t.span.to(v.span);
        // `n += 1` for a plain local number
        if let EK::Name(_, r) = &t.k {
            if let Res::Local(i) = r.get() {
                let old = match &fr.l[i as usize] {
                    V::Int(x) => Some(V::Int(*x)),
                    V::Float(x) => Some(V::Float(*x)),
                    _ => None,
                };
                if let Some(old) = old {
                    let r = self.operand(v, fr)?;
                    let new = match quick(op, &old, &r) {
                        Some(v) => v,
                        None => self.bin(op, &old, &r, sp)?,
                    };
                    return self.assign(t, new, fr);
                }
            }
        }
        // Evaluate the target's pieces once.
        let (base, key) = match &t.k {
            EK::Index(a, i) => (Some(self.operand(a, fr)?), Some(self.operand(i, fr)?)),
            EK::Attr(a, _) if self.m.res(t).is_none() => (Some(self.operand(a, fr)?), None),
            _ => (None, None),
        };
        let old = match (&t.k, &base, &key) {
            (_, Some(a), Some(i)) => self.get_item(a, i, t.span)?,
            (EK::Attr(_, n), Some(a), _) => self.attr(a, n, t.span)?,
            _ => self.eval(t, fr)?,
        };
        let r = self.operand(v, fr)?;
        let new = match (&old, op) {
            _ if matches!(old, V::Int(_) | V::Float(_)) => match quick(op, &old, &r) {
                Some(v) => v,
                None => self.bin(op, &old, &r, sp)?,
            },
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
            (V::Dict(a), Op::BitOr) if a.kind != DK::Counter => {
                self.dict_update(a, &r, sp)?;
                old.clone()
            }
            (V::Bytes(b), Op::Add) if b.array => {
                let x = self.to_bytes(&r, sp)?;
                b.b.borrow_mut().extend(x);
                old.clone()
            }
            (V::Obj(o), _) => {
                let nm = format!("__i{}", &dunder(op)[2..]);
                if self.cs.has(o.class, &nm) {
                    let x = self.method(&old, &nm, vec![r.clone()], vec![], sp)?;
                    if not_impl(&x) {
                        self.bin(op, &old, &r, sp)?
                    } else {
                        x
                    }
                } else {
                    self.bin(op, &old, &r, sp)?
                }
            }
            (V::Bytes(b), Op::Add) if b.array => {
                let x = self.to_bytes(&r, sp)?;
                b.b.borrow_mut().extend(x);
                old.clone()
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
                    V::Range(..) => self.iter(v, sp)?,
                    V::Obj(_) => match self.inner(v) {
                        Some(V::List(l)) => l.v.borrow().iter().cloned().collect(),
                        Some(V::Tuple(t)) => t.to_vec(),
                        _ => return Ok(false),
                    },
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
                    let names = self.cs.match_args(o.class);
                    if pos.len() > names.len() {
                        let m = format!("{}() accepts {} positional sub-patterns ({} given)", self.cs.v[o.class as usize].name, names.len(), pos.len());
                        return self.err("TypeError", m, sp);
                    }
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
            Res::Member(_) => {
                let c = self.body_of.last().copied().unwrap_or(0);
                let names = self.cs.v[c as usize].statics.iter().zip(&self.statics[c as usize]);
                if let Some((_, v)) = names.rev().find(|(s, v)| &*s.0 == n && !matches!(v, V::Undef)) {
                    return Ok(v.clone());
                }
                if let Some(d) = self.finfo.get(&(c, n.into())).and_then(|f| f.default.clone()) {
                    return Ok(d);
                }
                let v = self.class_v(c);
                return self.attr(&v, n, sp);
            }
            _ => &V::Undef,
        };
        let v = match v {
            V::Cell(c) => c.borrow().clone(),
            v => v.clone(),
        };
        if let V::Undef = v {
            return match r {
                Res::Local(_) => self.err("UnboundLocalError", format!("cannot access local variable '{n}' where it is not associated with a value"), sp),
                Res::Free(_) => self.err("NameError", format!("cannot access free variable '{n}' where it is not associated with a value in enclosing scope"), sp),
                _ => self.err("NameError", format!("name '{n}' is not defined"), sp),
            };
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
            _ if !b.contains('.') && b != "__name__" => return None,
            _ if b.starts_with("re.") => V::Int(match &b[3..] {
                "I" | "IGNORECASE" => crate::re::I,
                "M" | "MULTILINE" => crate::re::M,
                "S" | "DOTALL" => crate::re::S,
                "X" | "VERBOSE" => crate::re::X,
                "A" | "ASCII" => crate::re::A,
                "U" | "UNICODE" => crate::re::U,
                "NOFLAG" => 0,
                _ => return None,
            } as i64),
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
            "__name__" => s(self.name),
            "sys.stdout" => self.redirect[0].clone().unwrap_or_else(|| std_file("<stdout>")),
            "sys.stderr" => self.redirect[1].clone().unwrap_or_else(|| std_file("<stderr>")),
            "sys.version" => s(concat!("3.13.0 (Tengwar ", env!("CARGO_PKG_VERSION"), ")")),
            "sys.platform" => s(if cfg!(target_os = "macos") { "darwin" } else if cfg!(windows) { "win32" } else { "linux" }),
            "sys.byteorder" => s("little"),
            "sys.executable" => s("tengwar"),
            "sys.maxunicode" => V::Int(0x10ffff),
            "os.sep" => s("/"),
            "os.linesep" => s("\n"),
            "os.name" => s("posix"),
            "os.environ" => {
                let mut d = Dict::default();
                if host::with(|h| h.allow_env) {
                    std::env::vars().for_each(|(k, v)| d.insert(s(k), s(v)));
                }
                dict(d)
            }
            _ if b.starts_with("decimal.ROUND_") => s(&b[8..]),
            _ if b.starts_with("string.") => s(string_const(b)?),
            _ => {
                let (f, v) = self.consts.get(b)?.clone();
                match v {
                    Some(v) => v,
                    None => {
                        let v = self.call(&self.funcs[f as usize].clone(), vec![], vec![], NOSPAN).ok()?;
                        self.consts.insert(b.into(), (f, Some(v.clone())));
                        v
                    }
                }
            }
        })
    }

    /// A plain variable or number, if that is what this is; `Err` for anything else.
    #[inline(always)]
    fn small(&self, e: &Expr, fr: &Frame) -> Result<V, ()> {
        match &e.k {
            EK::Name(_, r) => match r.get() {
                Res::Local(i) => match &fr.l[i as usize] {
                    V::Int(x) => Ok(V::Int(*x)),
                    V::Float(x) => Ok(V::Float(*x)),
                    V::Undef | V::Cell(_) => Err(()),
                    v => Ok(v.clone()),
                },
                Res::Global(i) => match &self.g[i as usize] {
                    V::Undef | V::Cell(_) => Err(()),
                    v => Ok(v.clone()),
                },
                _ => Err(()),
            },
            EK::Int(i) => Ok(V::Int(*i)),
            _ => Err(()),
        }
    }
    /// `eval`, with the simplest cases done on the spot.
    #[inline(always)]
    fn operand(&mut self, e: &Expr, fr: &mut Frame) -> R<V> {
        match self.small(e, fr) {
            Ok(v) => Ok(v),
            Err(()) => self.eval(e, fr),
        }
    }
    pub fn eval(&mut self, e: &Expr, fr: &mut Frame) -> R<V> {
        Ok(match &e.k {
            EK::Name(n, r) => return self.load(r.get(), n, fr, e.span),
            EK::Int(i) => V::Int(*i),
            EK::Float(f) => V::Float(*f),
            EK::Str(x) => s(&**x),
            EK::Bool(b) => V::Bool(*b),
            EK::None => V::None,
            EK::Ellipsis => crate::objects::type_v("Ellipsis"),
            EK::BigInt(b) => big(b.parse().unwrap()),
            EK::Bin(op, a, b) => {
                let a = self.operand(a, fr)?;
                let b = self.operand(b, fr)?;
                if let Some(v) = quick(*op, &a, &b) {
                    done(a);
                    done(b);
                    return Ok(v);
                }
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
            EK::Cmp(..) => V::Bool(self.test(e, fr, e.span)?),
            EK::IfExp(c, a, b) => {
                return if self.test(c, fr, e.span)? { self.eval(a, fr) } else { self.eval(b, fr) };
            }
            EK::Index(a, i) => {
                if let (EK::Name(_, r), EK::Name(..) | EK::Int(_)) = (&a.k, &i.k) {
                    // `xs[i]` of two plain variables
                    if let Res::Local(r) = r.get() {
                        if let (V::List(l), Ok(V::Int(k))) = (&fr.l[r as usize], &self.small(i, fr)) {
                            let l = l.v.borrow();
                            let k = if *k < 0 { k + l.len() as i64 } else { *k };
                            if let Some(v) = l.get(k as usize) {
                                return Ok(v.clone());
                            }
                        }
                    }
                }
                let av = self.operand(a, fr)?;
                let i = self.operand(i, fr)?;
                if let (V::List(l), V::Int(k)) = (&av, &i) {
                    let l = l.v.borrow();
                    let k = if *k < 0 { k + l.len() as i64 } else { *k };
                    if let Some(v) = l.get(k as usize) {
                        return Ok(v.clone());
                    }
                }
                return self.get_item(&av, &i, e.span);
            }
            EK::Attr(a, n) => {
                if let Some(r) = self.m.res(e) {
                    return self.load(r, n, fr, e.span);
                }
                let v = self.operand(a, fr)?;
                if let V::Obj(o) = &v {
                    if let Some(i) = self.cs.field(o.class, n) {
                        let x = &o.f.borrow()[i];
                        if !matches!(x, V::Undef) {
                            return Ok(x.clone());
                        }
                    }
                }
                return self.attr(&v, n, e.span);
            }
            EK::Call(f, args, kw) => return self.call_expr(e, f, args, kw, fr),
            EK::Bytes(b) => bytes(b.to_vec()),
            _ => return self.eval_more(e, fr),
        })
    }
    /// The rest of `eval`, kept apart so that deep recursion needs less stack.
    #[inline(never)]
    fn eval_more(&mut self, e: &Expr, fr: &mut Frame) -> R<V> {
        Ok(match &e.k {
            EK::Slice(a, x, y, z) => {
                let a = self.eval(a, fr)?;
                let a = match &a {
                    V::Obj(o) if self.cs.has(o.class, "__getitem__") => {
                        let mut p = vec![];
                        for e in [x, y, z] {
                            p.push(match e {
                                Some(e) => self.eval(e, fr)?,
                                None => V::None,
                            });
                        }
                        return self.method(&a, "__getitem__", vec![V::Slice(Rc::new([p[0].clone(), p[1].clone(), p[2].clone()]))], vec![], e.span);
                    }
                    V::Obj(_) => self.inner(&a).unwrap_or(a),
                    _ => a,
                };
                let n = match &a {
                    V::Bytes(b) => b.b.borrow().len(),
                    V::Str(s) => s.len(),
                    V::List(l) => l.v.borrow().len(),
                    V::Tuple(t) => t.len(),
                    V::Range(r) => r.2 as usize,
                    _ => {
                        let t = self.type_name(&a);
                        return self.err("TypeError", format!("'{t}' object is not subscriptable"), e.span);
                    }
                };
                let (st, step, c) = self.slice(x, y, z, n, fr)?;
                return Ok(self.cut(&a, st, step, c));
            }
            EK::List(v) => list(self.items(v, 0, fr)?),
            EK::Tuple(v) => tuple(self.items(v, 0, fr)?),
            EK::Set(v) => {
                let mut d = Dict::default();
                for x in self.items(v, 0, fr)? {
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
                            let v = self.eval(x, fr)?;
                            for (k, v) in self.pairs(&v, x.span)? {
                                d.insert(k, v)
                            }
                        }
                    }
                }
                dict(d)
            }
            EK::FStr(ps) => s(self.fstr(ps, fr)?),
            EK::Comp(CompKind::Gen, ..) => return self.lazy(e, fr),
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
                    CompKind::Gen => iter_vec(out),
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
            EK::Star(_) => return self.err("TypeError", "can't use starred expression here", e.span),
            _ => return self.err("SyntaxError", "'yield' outside function", e.span),
        })
    }

    fn items(&mut self, v: &[Expr], room: usize, fr: &mut Frame) -> R<Vec<V>> {
        let mut o = Vec::with_capacity(v.len().max(room));
        self.items_to(v, &mut o, fr)?;
        Ok(o)
    }
    fn items_to(&mut self, v: &[Expr], o: &mut Vec<V>, fr: &mut Frame) -> R<()> {
        for x in v {
            if let EK::Star(i) = &x.k {
                let i = self.eval(i, fr)?;
                o.extend(self.iter(&i, x.span)?);
            } else {
                o.push(self.operand(x, fr)?);
            }
        }
        Ok(())
    }

    /// Run a comprehension, calling `f` for each element until it returns false.
    fn comp(&mut self, fs: &[CompFor], k: usize, fr: &mut Frame, f: &mut dyn FnMut(&mut Self, &mut Frame) -> R<bool>) -> R<bool> {
        if k == fs.len() {
            return f(self, fr);
        }
        let c = &fs[k];
        let it = self.eval(&c.iter, fr)?;
        let it = self.iterator(&it, c.iter.span)?;
        while let Some(x) = self.next(&it, c.iter.span)? {
            self.tick()?;
            // A fresh cell per iteration is not Python: closures share the variable.
            self.assign(&c.target, x, fr)?;
            let mut ok = true;
            for i in &c.ifs {
                if !self.test(i, fr, i.span)? {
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
                        'a' => s(ascii(&self.repr(&v, e.span)?)),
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
    pub(crate) fn format(&mut self, v: &V, spec: &str, sp: Span) -> R<String> {
        if let V::Obj(o) = v {
            if self.cs.has(o.class, "__format__") {
                let r = self.method(v, "__format__", vec![s(spec)], vec![], sp)?;
                return self.str(&r, sp);
            }
            if spec.is_empty() {
                return self.str(v, sp);
            }
            let c = &self.cs.v[o.class as usize];
            if let (Some(x), false) = (self.inner(v), c.named_tuple) {
                if !c.is_enum || !self.cs.has(o.class, "__str__") {
                    return self.format(&x, spec, sp);
                }
            }
            if self.cs.has(o.class, "__str__") && self.cs.v[o.class as usize].is_enum {
                let t = self.str(v, sp)?;
                return self.format(&s(t), spec, sp);
            }
        }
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
            _ => Err("unsupported".into()),
        });
        match r {
            Ok(s) => Ok(s),
            Err(m) if m == "unsupported" => {
                let t = self.type_name(v);
                self.err("TypeError", format!("unsupported format string passed to {t}.__format__"), sp)
            }
            Err(m) => self.err("ValueError", m, sp),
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
    pub fn index(&mut self, i: &V, n: usize, what: &str, sp: Span) -> R<usize> {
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
    pub fn key_error<T>(&mut self, k: &V, sp: Span) -> R<T> {
        let class = self.cs.exc("KeyError");
        let o = obj(class, vec![tuple(vec![k.clone()])]);
        Err(self.raise(o, sp, false))
    }
    pub(crate) fn hashable(&mut self, k: &V, sp: Span) -> R<()> {
        let bad = match k {
            V::List(_) | V::Dict(_) => true,
            V::Bytes(b) => b.array,
            V::Set(s) => !s.frozen,
            V::Tuple(t) => {
                for x in t.iter() {
                    self.hashable(x, sp)?;
                }
                false
            }
            V::Obj(o) => {
                // The nearest class that says anything about equality decides.
                let mut bad = false;
                for k in &self.cs.v[o.class as usize].mro {
                    let c = &self.cs.v[*k as usize];
                    if c.methods.contains_key("__hash__") || c.is_enum || c.named_tuple {
                        break;
                    }
                    let data = c.decl.as_ref().is_some_and(|d| d.is_dataclass()) && !c.no_eq;
                    let forced = c.decl.as_ref().is_some_and(|d| d.dataclass_flag("unsafe_hash"));
                    if data && (c.frozen || forced) {
                        break;
                    }
                    if data || c.methods.contains_key("__eq__") {
                        bad = true;
                        break;
                    }
                    if matches!(c.mixin, Some("list" | "dict" | "set")) && c.bases.is_empty() {
                        bad = true;
                    }
                }
                bad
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
                if let V::Slice(p) = i {
                    return self.by_slice(a, &p.clone(), n, sp);
                }
                let k = self.index(i, n, what, sp)?;
                let v = l.v.borrow()[k].clone();
                Ok(v)
            }
            V::Str(t) => {
                if let V::Slice(p) = i {
                    return self.by_slice(a, &p.clone(), t.len(), sp);
                }
                let k = self.index(i, t.len(), "string", sp)?;
                Ok(s(t.at(k).to_string()))
            }
            V::Bytes(b) => {
                let n = b.b.borrow().len();
                if let V::Slice(p) = i {
                    return self.by_slice(a, &p.clone(), n, sp);
                }
                let k = self.index(i, n, if b.array { "bytearray" } else { "index" }, sp)?;
                let x = b.b.borrow()[k];
                Ok(V::Int(x as i64))
            }
            V::Tuple(t) => {
                if let V::Slice(p) = i {
                    return self.by_slice(a, &p.clone(), t.len(), sp);
                }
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
            V::Range(r) => {
                let k = self.index(i, r.2 as usize, "range object", sp)?;
                Ok(V::Int(r.0 + k as i64 * r.1))
            }
            V::Obj(o) => {
                if self.cs.has(o.class, "__getitem__") {
                    return self.method(a, "__getitem__", vec![i.clone()], vec![], sp);
                }
                match self.inner(a) {
                    Some(V::Dict(d)) if self.cs.has(o.class, "__missing__") => {
                        let v = d.d.borrow().get(i).cloned();
                        match v {
                            Some(v) => Ok(v),
                            None => self.method(a, "__missing__", vec![i.clone()], vec![], sp),
                        }
                    }
                    Some(x) => self.get_item(&x, i, sp),
                    None => {
                        let t = self.type_name(a);
                        self.err("TypeError", format!("'{t}' object is not subscriptable"), sp)
                    }
                }
            }
            V::Fn(f) => {
                if let FnV::Class(c) = **f {
                    if let (true, V::Str(n)) = (self.cs.v[c as usize].is_enum, i) {
                        if let Some((c, k)) = self.cs.static_var(c, &n.s) {
                            return Ok(self.statics[c as usize][k].clone());
                        }
                        return self.key_error(i, sp);
                    }
                    if let Some((f, _, k)) = self.cs.method(c, "__class_getitem__") {
                        let free = self.mfree(k, &f);
                        return self.call_user(&f, &free, vec![a.clone(), i.clone()], vec![], sp);
                    }
                    return Ok(a.clone());
                }
                if let FnV::Match(m) = &**f {
                    return self.match_method(m, "group", vec![i.clone()], vec![], sp);
                }
                if let FnV::Builtin(b) = &**f {
                    if self.is_type(b) || prelude::TYPE_NAMES.contains(&&**b) {
                        return Ok(match (&**b, i) {
                            ("Optional", _) => V::Fn(Rc::new(FnV::Union(vec![i.clone(), V::None]))),
                            ("Union", V::Tuple(t)) => V::Fn(Rc::new(FnV::Union(t.to_vec()))),
                            _ => a.clone(),
                        });
                    }
                }
                let t = self.type_name(a);
                self.err("TypeError", format!("'{t}' object is not subscriptable"), sp)
            }
            _ => {
                let t = self.type_name(a);
                self.err("TypeError", format!("'{t}' object is not subscriptable"), sp)
            }
        }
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
                DK::Ordered => "OrderedDict",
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
                FnV::Class(c) => {
                    let c = &self.cs.v[*c as usize];
                    if c.is_enum {
                        "EnumType"
                    } else if c.decl.iter().any(|d| d.bases.iter().any(|b| dec_name(b) == "ABC")) {
                        "ABCMeta"
                    } else {
                        "type"
                    }
                }
                FnV::Builtin(b) if self.is_type(b) => "type",
                FnV::Builtin(b) if &**b == "NotImplemented" => "NotImplementedType",
                FnV::Builtin(b) if &**b == "Ellipsis" => "ellipsis",
                FnV::Builtin(_) => "builtin_function_or_method",
                FnV::User { bound: Some(_), .. } => "method",
                FnV::Partial(..) => "functools.partial",
                FnV::Memo(..) => "functools._lru_cache_wrapper",
                FnV::Super(_, _, None) => "super",
                FnV::Object => "object",
                FnV::Desc(0, _) => "property",
                FnV::Union(_) => "types.UnionType",
                FnV::Bag(n, _) => n,
                FnV::Re(_) => "re.Pattern",
                FnV::Match(_) => "re.Match",
                _ => "function",
            },
            V::Iter(i) => i.name,
            V::File(f) if f.path == "<string>" => "_io.StringIO",
            V::File(_) => "_io.TextIOWrapper",
            V::Bytes(b) => if b.array { "bytearray" } else { "bytes" },
            V::View(_, k) => crate::iters::VIEWS[*k as usize].0,
            V::Slice(_) => "slice",
            V::Undef | V::Cell(_) => "undefined",
        }
        .into()
    }

    // --------------------------------------------------------------- calls

    fn call_expr(&mut self, e: &Expr, f: &Expr, args: &[Expr], kw: &[(Rc<str>, Expr)], fr: &mut Frame) -> R<V> {
        if let (EK::Name(n, r), true) = (&f.k, kw.is_empty()) {
            // A function of the program's own, called in the plainest way.
            if matches!(r.get(), Res::Func(_) | Res::Local(_) | Res::Free(_) | Res::Global(_)) {
                let fv = self.load(r.get(), n, fr, f.span)?;
                if let V::Fn(u) = &fv {
                    if let FnV::User { f: g, free, bound: None, defs } = &**u {
                        if g.decorators.is_empty() {
                            let a = self.items(args, g.plain.get().saturating_sub(2) as usize, fr)?;
                            return self.call_with(g, free, defs, a, vec![], e.span);
                        }
                    }
                }
                let a = self.items(args, 0, fr)?;
                return self.call(&fv, a, vec![], e.span);
            }
        }
        if let (Some(Res::Builtin(b)), true) = (self.m.res(f), kw.is_empty()) {
            if let Some(v) = self.short_cut(b, args, fr, e.span)? {
                return Ok(v);
            }
        }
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
        if let EK::Name(n, r) = &f.k {
            if &**n == "super" && matches!(r.get(), Res::Builtin(_)) {
                return self.make_super(args, fr, e.span);
            }
            if matches!(&**n, "locals" | "globals") && matches!(r.get(), Res::Builtin(_)) {
                return Ok(self.scope_dict(n, fr));
            }
        }
        if let EK::Attr(o, n) = &f.k {
            if let EK::Attr(x, d) = &o.k {
                if &**d == "__dict__" && matches!(&**n, "update" | "setdefault") {
                    // `self.__dict__` is a copy here, so changes go to the object itself.
                    let ov = self.eval(x, fr)?;
                    let a = self.items(args, 0, fr)?;
                    let k = self.kwargs(kw, fr)?;
                    let v = self.builtin("dict", a, k, e.span)?;
                    for (k, v) in self.pairs(&v, e.span)? {
                        self.native_call(u32::MAX, &ov, "__setattr__", vec![k, v], vec![], e.span)?;
                    }
                    return Ok(V::None);
                }
            }
            if self.m.res(f).is_none() {
                let ov = self.operand(o, fr)?;
                match (&ov, args, &**n) {
                    (V::List(l), [x], "append") if kw.is_empty() && l.maxlen.is_none() && !matches!(x.k, EK::Star(_)) => {
                        let x = self.eval(x, fr)?;
                        l.v.borrow_mut().push_back(x);
                        return Ok(V::None);
                    }
                    (V::Obj(o), ..) if kw.is_empty() && o.x.borrow().is_empty() && self.cs.field(o.class, n).is_none() => {
                        // A method of the program's own, with the object as its first argument.
                        if let Some((g, MKind::Normal, k)) = self.cs.method(o.class, n) {
                            if !self.is_memo(&g) {
                                let mut a = Vec::with_capacity((args.len() + 1).max(g.plain.get().saturating_sub(2) as usize));
                                a.push(ov.clone());
                                self.items_to(args, &mut a, fr)?;
                                // Working out the arguments may have changed what the name means.
                                if o.x.borrow().is_empty() {
                                    let free = self.mfree(k, &g);
                                    return self.call_user(&g, &free, a, vec![], e.span);
                                }
                                a.remove(0);
                                return self.method(&ov, n, a, vec![], e.span);
                            }
                        }
                    }
                    _ => {}
                }
                let a = self.items(args, 0, fr)?;
                let k = self.kwargs(kw, fr)?;
                return self.method(&ov, n, a, k, e.span);
            }
        }
        let fv = self.eval(f, fr)?;
        let a = match (args, &fv) {
            ([Expr { k: EK::Comp(CompKind::Gen, a, _, fs), .. }, rest @ ..], V::Fn(g)) if matches!(&**g, FnV::Builtin(b) if matches!(&**b,
                "sum" | "min" | "max" | "list" | "tuple" | "set" | "frozenset" | "dict" | "sorted" | "collections.Counter" | "collections.deque")) =>
            {
                let mut out = vec![];
                self.comp(fs, 0, fr, &mut |me, fr| {
                    out.push(me.eval(a, fr)?);
                    Ok(true)
                })?;
                let mut v = vec![iter_vec(out)];
                v.extend(self.items(rest, 0, fr)?);
                v
            }
            _ => self.items(args, 0, fr)?,
        };
        let k = self.kwargs(kw, fr)?;
        self.call(&fv, a, k, e.span)
    }
    /// The handful of built-in functions that loops call most.
    fn short_cut(&mut self, b: u32, args: &[Expr], fr: &mut Frame, sp: Span) -> R<Option<V>> {
        let q = self.codes[b as usize];
        if q == Q::No || args.iter().any(|a| matches!(a.k, EK::Star(_) | EK::Comp(CompKind::Gen, ..))) {
            return Ok(None);
        }
        let v = match args {
            [x] if !matches!(q, Q::Max | Q::Min) => {
                let x = self.operand(x, fr)?;
                match (q, &x) {
                    (Q::Len, V::List(l)) => V::Int(l.v.borrow().len() as i64),
                    (Q::Len, V::Str(t)) => V::Int(t.len() as i64),
                    (Q::Len, V::Tuple(t)) => V::Int(t.len() as i64),
                    (Q::Len, V::Dict(d)) => V::Int(d.d.borrow().len() as i64),
                    (Q::Len, V::Set(d)) => V::Int(d.d.borrow().len() as i64),
                    (Q::Abs, V::Int(i)) if *i != i64::MIN => V::Int(i.abs()),
                    (Q::Abs, V::Float(f)) => V::Float(f.abs()),
                    (Q::Range, V::Int(n)) => range(0, 1, (*n).max(0)),
                    (Q::Sqrt, V::Float(f)) if *f >= 0.0 && f.is_finite() => V::Float(f.sqrt()),
                    (Q::Ord, V::Str(t)) if t.s.len() == 1 => V::Int(t.s.as_bytes()[0] as i64),
                    _ => {
                        let b = self.m.builtins[b as usize].clone();
                        self.builtin(&b, vec![x], vec![], sp)?
                    }
                }
            }
            [x, y] if matches!(q, Q::Max | Q::Min) => {
                let x = self.operand(x, fr)?;
                let y = self.operand(y, fr)?;
                match (q, &x, &y) {
                    (Q::Max, V::Int(a), V::Int(b)) => V::Int(*a.max(b)),
                    (Q::Min, V::Int(a), V::Int(b)) => V::Int(*a.min(b)),
                    (Q::Max, V::Float(a), V::Float(b)) => V::Float(if b > a { *b } else { *a }),
                    (Q::Min, V::Float(a), V::Float(b)) => V::Float(if b < a { *b } else { *a }),
                    _ => {
                        let b = self.m.builtins[b as usize].clone();
                        self.builtin(&b, vec![x, y], vec![], sp)?
                    }
                }
            }
            _ => return Ok(None),
        };
        Ok(Some(v))
    }
    fn make_super(&mut self, args: &[Expr], fr: &mut Frame, sp: Span) -> R<V> {
        let (k, me) = if args.len() == 2 {
            let (c, me) = (self.eval(&args[0], fr)?, self.eval(&args[1], fr)?);
            match &c {
                V::Fn(f) => match **f {
                    FnV::Class(c) => (c, me),
                    _ => return self.err("TypeError", "super() argument 1 must be a type", sp),
                },
                _ => return self.err("TypeError", "super() argument 1 must be a type", sp),
            }
        } else {
            let me = match fr.l.first() {
                Some(V::Cell(c)) => c.borrow().clone(),
                Some(v) => v.clone(),
                None => V::None,
            };
            let Some(k) = self.cs.owner.get(&fr.f.id).copied() else {
                return self.err("RuntimeError", "super(): no arguments", sp);
            };
            (k, me)
        };
        let c = match &me {
            V::Obj(o) => o.class,
            V::Fn(f) => match **f {
                FnV::Class(c) => c,
                _ => return self.err("RuntimeError", "super(): no arguments", sp),
            },
            _ => return self.err("RuntimeError", "super(): no arguments", sp),
        };
        Ok(V::Fn(Rc::new(FnV::Super(self.live(k, c), me, None))))
    }
    fn scope_dict(&mut self, n: &str, fr: &Frame) -> V {
        let mut d = Dict::default();
        if n == "globals" || fr.f.id == u32::MAX {
            d.insert(s("__name__"), s(self.name));
            for (n, v) in self.m.globals.iter().zip(&self.g) {
                if !matches!(v, V::Undef) {
                    d.insert(s(&**n), v.clone())
                }
            }
            for (i, f) in self.m.funcs.iter().enumerate().filter(|f| f.1.span.s < self.m.user_len) {
                d.insert(s(&*f.name), self.funcs[i].clone())
            }
            for (i, c) in self.m.classes.iter().enumerate().filter(|c| c.1.span.s < self.m.user_len) {
                d.insert(s(&*c.name), self.classes[i].clone())
            }
        } else {
            for (n, v) in fr.f.scope.borrow().locals.iter().zip(&fr.l) {
                let v = if let V::Cell(c) = v { c.borrow().clone() } else { v.clone() };
                if !matches!(v, V::Undef) && !n.contains('.') {
                    d.insert(s(&**n), v)
                }
            }
        }
        dict(d)
    }
    fn kwargs(&mut self, kw: &[(Rc<str>, Expr)], fr: &mut Frame) -> R<Vec<(Rc<str>, V)>> {
        let mut out: Vec<(Rc<str>, V)> = Vec::with_capacity(kw.len());
        for (n, e) in kw {
            let v = self.eval(e, fr)?;
            if &**n != "**" {
                out.push((n.clone(), v));
                continue;
            }
            for (k, v) in self.pairs(&v, e.span)? {
                let V::Str(k) = &k else { return self.err("TypeError", "keywords must be strings", e.span) };
                if out.iter().any(|x| *x.0 == *k.s) {
                    return self.err("TypeError", format!("got multiple values for keyword argument '{}'", k.s), e.span);
                }
                out.push(((*k.s).into(), v));
            }
        }
        Ok(out)
    }

    pub fn call(&mut self, f: &V, args: Vec<V>, mut kw: Vec<(Rc<str>, V)>, sp: Span) -> R<V> {
        let V::Fn(fv) = f else {
            if matches!(f, V::Obj(o) if self.cs.has(o.class, "__call__")) {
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
                // A function inside another gets a new cache each time it is made; see `memoize`.
                let inner = || f.qual.borrow().as_ref().is_some_and(|q| q.contains("<locals>"));
                if !f.decorators.is_empty() && self.is_memo(f) && !f.wrapped.get() && !inner() {
                    let key = memo_key(&args, &kw);
                    self.hashable(&key, sp)?;
                    let d = f.decorators.iter().find(|d| matches!(dec_name(d), "cache" | "lru_cache")).unwrap();
                    let max = self.memo_size(d, &mut Frame { l: vec![], free: self.nothing.clone(), f: f.clone() })?;
                    if let Some(m) = self.memo.get_mut(&f.id) {
                        if let Some(v) = m.d.get(&key).cloned() {
                            m.hits += 1;
                            if max.is_some() {
                                m.d.remove(&key);
                                m.d.insert(key, v.clone());
                            }
                            return Ok(v);
                        }
                    }
                    self.memo.entry(f.id).or_default().misses += 1;
                    let v = self.call_with(f, free, defs, args, kw, sp)?;
                    let m = self.memo.entry(f.id).or_default();
                    m.d.insert(key, v.clone());
                    trim(&mut m.d, max);
                    return Ok(v);
                }
                self.call_with(f, free, defs, args, kw, sp)
            }
            FnV::Memo(g, m, n, max) => {
                let key = memo_key(&args, &kw);
                self.hashable(&key, sp)?;
                let hit = m.borrow().get(&key).cloned();
                let [h, x] = n.get();
                if let Some(v) = hit {
                    n.set([h + 1, x]);
                    if max.is_some() {
                        let mut m = m.borrow_mut();
                        m.remove(&key);
                        m.insert(key, v.clone());
                    }
                    return Ok(v);
                }
                n.set([h, x + 1]);
                let v = self.call(g, args, kw, sp)?;
                let mut m = m.borrow_mut();
                m.insert(key, v.clone());
                trim(&mut m, *max);
                Ok(v)
            }
            FnV::Class(c) => self.construct(*c, args, kw, sp),
            FnV::Builtin(b) => {
                let b = b.clone();
                if let Some(m) = b.strip_prefix('.') {
                    let mut a = args;
                    if a.is_empty() {
                        return self.err("TypeError", format!("unbound method {m}() needs an argument"), sp);
                    }
                    let recv = a.remove(0);
                    let recv = self.inner(&recv).filter(|_| !matches!(&recv, V::Obj(o) if self.cs.has(o.class, m))).unwrap_or(recv);
                    return self.method(&recv, m, a, kw, sp);
                }
                if let Some(m) = b.strip_prefix("object.") {
                    if m == "__new__" {
                        return self.native_call(u32::MAX, &V::None, m, args, kw, sp);
                    }
                    let mut a = args;
                    if a.is_empty() {
                        return self.err("TypeError", format!("unbound method object.{m}() needs an argument"), sp);
                    }
                    let me = a.remove(0);
                    return self.native_call(u32::MAX, &me, m, a, kw, sp);
                }
                self.builtin(&b, args, kw, sp)
            }
            FnV::Method(r, n) => self.method(r, n, args, kw, sp),
            FnV::CmpKey(_) => Ok(V::None),
            FnV::Partial(g, a, k) => {
                let mut v = a.clone();
                v.extend(args);
                for (n, x) in k {
                    if !kw.iter().any(|k| k.0 == *n) {
                        kw.push((n.clone(), x.clone()));
                    }
                }
                self.call(g, v, kw, sp)
            }
            FnV::Getter(attr, names) => {
                let Some(x) = args.first() else { return self.err("TypeError", "expected 1 argument, got 0", sp) };
                let mut out = vec![];
                for n in names {
                    out.push(match n {
                        V::Str(n) if *attr => {
                            let mut v = x.clone();
                            for p in n.s.split('.') {
                                v = self.attr(&v, p, sp)?;
                            }
                            v
                        }
                        n => self.get_item(x, n, sp)?,
                    });
                }
                Ok(if out.len() == 1 { out.pop().unwrap() } else { tuple(out) })
            }
            FnV::Super(k, me, Some(n)) => self.native_call(*k, me, n, args, kw, sp),
            _ => {
                let t = self.type_name(f);
                self.err("TypeError", format!("'{t}' object is not callable"), sp)
            }
        }
    }
    pub(crate) fn is_memo(&self, f: &Func) -> bool {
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
    pub(crate) fn call_with(&mut self, f: &Rc<Func>, free: &Rc<Vec<V>>, defs: &[V], args: Vec<V>, kw: Vec<(Rc<str>, V)>, sp: Span) -> R<V> {
        self.tick()?;
        if self.depth >= self.max_depth {
            return self.err("RecursionError", "maximum recursion depth exceeded", sp);
        }
        let np = f.params.len();
        if f.plain.get() == 0 {
            let easy = !f.has_yield.get() && !f.params.iter().any(|p| p.star || p.dstar || p.kwonly);
            f.plain.set(if easy { f.scope.borrow().locals.len().max(np) as u32 + 2 } else { 1 });
        }
        if f.plain.get() > 1 && args.len() == np && kw.is_empty() {
            let mut l = args;
            l.resize(f.plain.get() as usize - 2, V::Undef);
            return self.run_body(f, Frame { l, free: free.clone(), f: f.clone() }, sp);
        }
        let nl = f.scope.borrow().locals.len();
        let mut fr = Frame { l: Vec::with_capacity(nl), free: free.clone(), f: f.clone() };
        let star = f.params.iter().position(|p| p.star);
        let rest = f.params.iter().position(|p| p.dstar);
        let npos = star.unwrap_or(f.params.iter().position(|p| p.kwonly).unwrap_or(np));
        let na = args.len();
        if na > npos && star.is_none() {
            let least = f.params[..npos].iter().filter(|p| p.default.is_none()).count();
            let takes = if least < npos { format!("from {least} to {npos}") } else { npos.to_string() };
            let one = npos == 1 && least == npos;
            let m = format!("{}() takes {takes} positional argument{} but {na} {} given", self.qual(f), if one { "" } else { "s" }, if na == 1 { "was" } else { "were" });
            return self.err("TypeError", m, sp);
        }
        let mut it = args.into_iter();
        fr.l.extend(it.by_ref().take(npos));
        fr.l.resize(nl.max(np), V::Undef);
        if let Some(i) = star {
            fr.l[i] = tuple(it.collect());
        }
        let mut more = Dict::default();
        for (n, v) in kw {
            match f.params.iter().position(|p| p.name == n && !p.star && !p.dstar) {
                Some(i) if matches!(fr.l[i], V::Undef) => fr.l[i] = v,
                Some(_) => return self.err("TypeError", format!("{}() got multiple values for argument '{n}'", self.qual(f)), sp),
                None if rest.is_some() => more.insert(s(&*n), v),
                None => {
                    let near = crate::resolve::closest(&n, f.params.iter().map(|p| &*p.name));
                    let m = format!("{}() got an unexpected keyword argument '{n}'{}", self.qual(f), near.map_or(String::new(), |c| format!(". Did you mean '{c}'?")));
                    return self.err("TypeError", m, sp);
                }
            }
        }
        if let Some(i) = rest {
            fr.l[i] = dict(more);
        }
        let mut lost: Vec<String> = vec![];
        let mut lost_kw: Vec<String> = vec![];
        for (i, p) in f.params.iter().enumerate() {
            if let V::Undef = fr.l[i] {
                match &p.default {
                    Some(_) if !defs.is_empty() => fr.l[i] = defs[i].clone(),
                    Some(_) if self.defaults.contains_key(&f.id) => fr.l[i] = self.defaults[&f.id][i].clone(),
                    Some(d) => {
                        // Only constants reach here: the rest were evaluated when the `def` ran.
                        let mut outer = Frame { l: vec![], free: self.nothing.clone(), f: f.clone() };
                        fr.l[i] = self.eval(d, &mut outer)?
                    }
                    None if p.star => fr.l[i] = tuple(vec![]),
                    None if p.kwonly => lost_kw.push(format!("'{}'", p.name)),
                    None => lost.push(format!("'{}'", p.name)),
                }
            }
        }
        if !lost.is_empty() || !lost_kw.is_empty() {
            let (v, what) = if lost.is_empty() { (lost_kw, "keyword-only") } else { (lost, "positional") };
            let m = format!("{}() missing {} required {what} argument{}: {}", self.qual(f), v.len(), if v.len() == 1 { "" } else { "s" }, crate::objects::list_and(&v));
            return self.err("TypeError", m, sp);
        }
        if f.has_yield.get() {
            let sc = f.scope.borrow();
            for (i, b) in sc.boxed.iter().enumerate() {
                if *b && !matches!(fr.l[i], V::Cell(_)) {
                    let v = std::mem::replace(&mut fr.l[i], V::Undef);
                    fr.l[i] = V::Cell(Rc::new(RefCell::new(v)));
                }
            }
            drop(sc);
            return Ok(self.generator(fr));
        }
        self.run_body(f, fr, sp)
    }
    fn run_body(&mut self, f: &Rc<Func>, mut fr: Frame, sp: Span) -> R<V> {
        self.depth += 1;
        let r = self.block(&f.body, &mut fr);
        self.depth -= 1;
        match r {
            Ok(Flow::Return(v)) => Ok(v),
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

    /// `Class.method` or `outer.<locals>.inner`, as error messages have it.
    pub fn qual(&self, f: &Func) -> String {
        let n = if f.is_lambda { "<lambda>" } else { &*f.name };
        match f.qual.borrow().as_ref() {
            Some(q) => q.to_string(),
            None => match self.cs.owner.get(&f.id) {
                Some(c) => format!("{}.{n}", self.cs.v[*c as usize].qual),
                None => n.split_once("__").filter(|x| !x.0.is_empty() && !x.1.is_empty() && f.span.s >= self.m.user_len).map_or(n, |x| x.1).to_string(),
            },
        }
    }
    pub(crate) fn keep_defaults(&mut self, f: &Rc<Func>, fr: &mut Frame) -> R<()> {
        let plain = |e: &Expr| matches!(e.k, EK::Int(_) | EK::Float(_) | EK::Str(_) | EK::Bool(_) | EK::None);
        if f.params.iter().any(|p| p.default.as_ref().is_some_and(|d| !plain(d))) {
            let mut v = vec![];
            for p in &f.params {
                v.push(match &p.default {
                    Some(d) => self.eval(d, fr)?,
                    None => V::Undef,
                });
            }
            self.defaults.insert(f.id, Rc::new(v));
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
            V::Range(r) => r.2 > 0,
            V::Bytes(b) => !b.b.borrow().is_empty(),
            V::View(d, _) => d.d.borrow().len() > 0,
            V::Obj(o) => {
                if self.cs.method(o.class, "__bool__").is_some() {
                    let r = self.method(v, "__bool__", vec![], vec![], sp)?;
                    return self.truthy(&r, sp);
                }
                if self.cs.method(o.class, "__len__").is_some() {
                    let r = self.method(v, "__len__", vec![], vec![], sp)?;
                    return self.truthy(&r, sp);
                }
                match self.inner(v) {
                    Some(x) => return self.truthy(&x, sp),
                    None => true,
                }
            }
            _ => true,
        })
    }

    pub fn un(&mut self, op: UnOp, v: V, sp: Span) -> R<V> {
        if op == UnOp::Not {
            return Ok(V::Bool(!self.truthy(&v, sp)?));
        }
        let v = if let V::Bool(b) = v { V::Int(b as i64) } else { v };
        Ok(match (op, &v) {
            (UnOp::Neg, V::Int(i)) => i.checked_neg().map(V::Int).unwrap_or_else(|| big(-BigInt::from(*i))),
            (UnOp::Neg, V::Big(b)) => big(-(**b).clone()),
            (UnOp::Neg, V::Float(f)) => V::Float(-f),
            (UnOp::Pos, V::Int(_) | V::Big(_) | V::Float(_)) => v,
            (UnOp::Inv, V::Obj(o)) if self.is_flag(o.class) => self.flag_not(o),
            (UnOp::Inv, V::Int(i)) => V::Int(!i),
            (UnOp::Inv, V::Big(b)) => big(-(**b).clone() - 1),
            (_, V::Obj(o)) => {
                let m = match op {
                    UnOp::Neg => "__neg__",
                    UnOp::Pos => "__pos__",
                    _ => "__invert__",
                };
                if self.cs.has(o.class, m) {
                    return self.method(&v, m, vec![], vec![], sp);
                }
                if let Some(x) = self.inner(&v) {
                    return self.un(op, x, sp);
                }
                let (t, o) = (self.type_name(&v), if op == UnOp::Neg { "-" } else if op == UnOp::Pos { "+" } else { "~" });
                return self.err("TypeError", format!("bad operand type for unary {o}: '{t}'"), sp);
            }
            (UnOp::Neg | UnOp::Pos, V::Dict(d)) if d.kind == DK::Counter => {
                let mut n = value_dict();
                for (k, x) in d.d.borrow().iter() {
                    if let V::Int(i) = x {
                        let i = if op == UnOp::Neg { -i } else { *i };
                        if i > 0 {
                            n.insert(k.clone(), V::Int(i))
                        }
                    }
                }
                V::Dict(Rc::new(DictO { d: RefCell::new(n), kind: DK::Counter, factory: V::None }))
            }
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
            (Str(x), Int(n)) | (Int(n), Str(x)) if op == Op::Mul => {
                let n = self.times(*n, x.s.len(), sp)?;
                return Ok(s(x.s.repeat(n)));
            }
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
                let k = self.times(*n, x.len() * std::mem::size_of::<V>(), sp)?;
                let mut v = VecDeque::with_capacity(x.len() * k);
                for _ in 0..k {
                    v.extend(x.iter().cloned())
                }
                return Ok(list(v));
            }
            (Tuple(x), Int(n)) | (Int(n), Tuple(x)) if op == Op::Mul => {
                let k = self.times(*n, x.len() * std::mem::size_of::<V>(), sp)?;
                return Ok(tuple((0..k).flat_map(|_| x.iter().cloned()).collect()))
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
            (Dict(x), Dict(y)) if x.kind == DK::Counter && y.kind == DK::Counter && matches!(op, Op::Add | Op::Sub | Op::BitAnd | Op::BitOr) => {
                let mut d = value_dict();
                let keys: Vec<V> = x.d.borrow().keys().into_iter().chain(y.d.borrow().keys()).collect();
                for k in keys {
                    let g = |m: &DictO| m.d.borrow().get(&k).cloned().unwrap_or(Int(0));
                    let (p, q) = (g(x), g(y));
                    let v = match op {
                        Op::Add | Op::Sub => self.bin(op, &p, &q, sp)?,
                        _ => {
                            let less = self.order(&p, &q, "<", sp)? == Some(Ordering::Less);
                            if less == (op == Op::BitAnd) { p } else { q }
                        }
                    };
                    if self.order(&v, &Int(0), ">", sp)? == Some(Ordering::Greater) {
                        d.insert(k, v);
                    }
                }
                return Ok(Dict(Rc::new(DictO { d: RefCell::new(d), kind: DK::Counter, factory: None })));
            }
            (Dict(x), Dict(y)) if op == Op::BitOr => {
                let mut d = x.d.borrow().clone();
                y.d.borrow().iter().for_each(|(k, v)| d.insert(k.clone(), v.clone()));
                return Ok(Dict(Rc::new(DictO { d: RefCell::new(d), kind: x.kind, factory: x.factory.clone() })));
            }
            (View(..), _) | (_, View(..)) if matches!(op, Op::BitAnd | Op::BitOr | Op::Sub | Op::BitXor) => {
                let (x, y) = (self.builtin("set", vec![a.clone()], vec![], sp)?, self.builtin("set", vec![b.clone()], vec![], sp)?);
                return self.bin(op, &x, &y, sp);
            }
            (Bytes(x), Bytes(y)) if op == Op::Add => {
                let v = [&x.b.borrow()[..], &y.b.borrow()[..]].concat();
                return Ok(Bytes(Rc::new(BytesO { b: RefCell::new(v), array: x.array })));
            }
            (Bytes(x), Int(n)) | (Int(n), Bytes(x)) if op == Op::Mul => {
                let n = self.times(*n, x.b.borrow().len(), sp)?;
                return Ok(Bytes(Rc::new(BytesO { b: RefCell::new(x.b.borrow().repeat(n)), array: x.array })));
            }
            (List(_), List(_)) if op == Op::Add => {}
            (Fn(_) | None, Fn(_) | None) if op == Op::BitOr => return Ok(Fn(Rc::new(FnV::Union(vec![a.clone(), b.clone()])))),
            _ => {}
        }
        if matches!(a, Obj(_)) || matches!(b, Obj(_)) {
            let (d, r) = (dunder(op), format!("__r{}", &dunder(op)[2..]));
            let has = |me: &Self, v: &V, m: &str| matches!(v, Obj(o) if me.cs.has(o.class, m));
            // A subclass on the right gets the first word.
            let first = matches!((a, b), (Obj(x), Obj(y)) if x.class != y.class && self.cs.is_sub(y.class, x.class)) && has(self, b, &r);
            for right in [first, !first] {
                let (me, other, m) = if right { (b, a, &*r) } else { (a, b, d) };
                if has(self, me, m) && !(right && !first && matches!((a, b), (Obj(x), Obj(y)) if x.class == y.class) && has(self, a, d)) {
                    let v = self.method(me, m, vec![other.clone()], vec![], sp)?;
                    if !not_impl(&v) {
                        return Ok(v);
                    }
                }
            }
            if let Some(v) = self.flag_op(op, a, b) {
                return Ok(v);
            }
            let (x, y) = (self.inner(a), self.inner(b));
            if x.is_some() || y.is_some() {
                let (x, y) = (x.unwrap_or(a.clone()), y.unwrap_or(b.clone()));
                if !matches!(x, Obj(_)) && !matches!(y, Obj(_)) {
                    return self.bin(op, &x, &y, sp);
                }
            }
        }
        self.bad_op(op, a, b, sp)
    }
    fn bad_op<T>(&mut self, op: Op, a: &V, b: &V, sp: Span) -> R<T> {
        let (x, y) = (self.type_name(a), self.type_name(b));
        let m = if op == Op::Add && matches!(&*x, "str" | "list" | "tuple") {
            format!("can only concatenate {x} (not \"{y}\") to {x}")
        } else if op == Op::Mul && matches!(&*x, "str" | "list" | "tuple") || op == Op::Mul && matches!(&*y, "str" | "list" | "tuple") {
            let o = if matches!(&*x, "str" | "list" | "tuple") { &y } else { &x };
            format!("can't multiply sequence by non-int of type '{o}'")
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
            Op::MatMul => return self.bad_op(op, &V::Int(a), &V::Int(b), sp),
        };
        match r {
            Some(v) => Ok(V::Int(v)),
            None => self.big_op(op, a.into(), b.into(), sp),
        }
    }
    fn big_op(&mut self, op: Op, a: BigInt, b: BigInt, sp: Span) -> R<V> {
        let (x, y) = (a.bits() / 64 + 1, b.bits() / 64 + 1);
        self.charge(match op {
            Op::Pow => {
                let w = (x as f64) * b.to_f64().unwrap_or(1e18).max(0.0);
                (w + w.powf(1.5) / 16.0) as u64
            }
            Op::Mul | Op::Div | Op::FloorDiv | Op::Mod => x.saturating_mul(y) / 64,
            Op::Shl => b.to_u64().unwrap_or(0) / 64,
            _ => 0,
        })?;
        Ok(big(match op {
            Op::MatMul => return self.bad_op(op, &V::Int(0), &V::Int(0), sp),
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
                let Some(n) = b.to_usize().filter(|n| *n < 1 << 31) else {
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
            V::Obj(o) if self.cs.v[o.class as usize].named_tuple => self.iter(v, sp)?,
            v => vec![v.clone()],
        };
        let mapping = matches!(v, V::Dict(_));
        let mut used = false;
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
            let mut named = None;
            if mapping && c.peek() == Some(&'(') {
                c.next();
                let k: String = c.by_ref().take_while(|c| *c != ')').collect();
                named = Some(self.get_item(v, &s(k), sp)?);
            }
            while let Some(k) = c.peek().copied() {
                if k == '-' {
                    left = true;
                } else if k == '*' {
                    let Some(w) = it.next() else { return self.err("TypeError", "not enough arguments for format string", sp) };
                    let w = self.int(&w, sp)?;
                    left |= w < 0;
                    spec.push_str(&w.abs().to_string());
                } else if k.is_ascii_digit() || matches!(k, '.' | '+' | ' ' | '#') {
                    spec.push(k)
                } else {
                    break;
                }
                c.next();
            }
            let t = c.next().unwrap_or('s');
            used |= named.is_some();
            let Some(a) = named.or_else(|| it.next()) else { return self.err("TypeError", "not enough arguments for format string", sp) };
            let al = if left { "<" } else { ">" };
            let r = match t {
                's' | 'r' => {
                    let t = if t == 'r' { self.repr(&a, sp)? } else { self.str(&a, sp)? };
                    self.format(&s(t), &format!("{al}{spec}"), sp)?
                }
                'c' => {
                    let a = if let V::Int(_) = a { self.builtin("chr", vec![a], vec![], sp)? } else { a };
                    self.format(&a, &format!("{al}{spec}"), sp)?
                }
                'd' | 'i' | 'u' => {
                    if !matches!(a, V::Int(_) | V::Big(_) | V::Bool(_) | V::Float(_)) {
                        let t = self.type_name(&a);
                        return self.err("TypeError", format!("%d format: a real number is required, not {t}"), sp);
                    }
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
        if !used && !mapping && it.next().is_some() {
            return self.err("TypeError", "not all arguments converted during string formatting", sp);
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
            (V::Range(x), V::Range(y)) => {
                let ((a, s, n), (b, t, m)) = (&**x, &**y);
                n == m && (*n == 0 || (a == b && (*n == 1 || s == t)))
            }
            (V::Bytes(x), V::Bytes(y)) => *x.b.borrow() == *y.b.borrow(),
            (V::View(..), _) | (_, V::View(..)) => {
                if !matches!((a, b), (V::View(_, 0 | 2) | V::Set(_), V::View(_, 0 | 2) | V::Set(_))) {
                    return Ok(false);
                }
                let (x, y) = (self.builtin("set", vec![a.clone()], vec![], sp)?, self.builtin("set", vec![b.clone()], vec![], sp)?);
                return self.eq(&x, &y, sp);
            }
            (V::Obj(_), _) | (_, V::Obj(_)) => {
                let has = |me: &Self, v: &V| matches!(v, V::Obj(o) if me.cs.has(o.class, "__eq__"));
                let first = matches!((a, b), (V::Obj(x), V::Obj(y)) if x.class != y.class && self.cs.is_sub(y.class, x.class)) && has(self, b);
                for right in [first, !first] {
                    let (me, other) = if right { (b, a) } else { (a, b) };
                    if has(self, me) {
                        let r = self.method(me, "__eq__", vec![other.clone()], vec![], sp)?;
                        if !not_impl(&r) {
                            return self.truthy(&r, sp);
                        }
                    }
                }
                return self.plain_eq(a, b, sp);
            }
            _ => same(a, b),
        })
    }

    /// Turn parsed JSON into values through the program's own functions.
    fn hooked(&mut self, r: crate::json::Raw, h: &[Option<V>; 4], sp: Span) -> R<V> {
        use crate::json::Raw;
        Ok(match r {
            Raw::V(v) => v,
            Raw::Int(t) => match &h[2] {
                Some(f) => return self.call(&f.clone(), vec![s(t)], vec![], sp),
                None => crate::value::big(t.parse().unwrap()),
            },
            Raw::Float(t) => match &h[3] {
                Some(f) => return self.call(&f.clone(), vec![s(t)], vec![], sp),
                None => V::Float(t.parse().unwrap_or(f64::NAN)),
            },
            Raw::List(v) => {
                let mut o = vec![];
                for x in v {
                    o.push(self.hooked(x, h, sp)?);
                }
                list(o)
            }
            Raw::Dict(v) => {
                let mut o = vec![];
                for (k, x) in v {
                    o.push((s(k), self.hooked(x, h, sp)?));
                }
                if let Some(f) = &h[0] {
                    let l = list(o.into_iter().map(|(k, v)| tuple(vec![k, v])).collect::<Vec<_>>());
                    return self.call(&f.clone(), vec![l], vec![], sp);
                }
                let mut d = crate::value::Dict::default();
                o.into_iter().for_each(|(k, v)| d.insert(k, v));
                let d = crate::value::dict(d);
                match &h[1] {
                    Some(f) => return self.call(&f.clone(), vec![d], vec![], sp),
                    None => d,
                }
            }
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
            (V::Bytes(x), V::Bytes(y)) => Some(x.b.borrow().cmp(&y.b.borrow())),
            (V::List(x), V::List(y)) => {
                let (x, y): (Vec<V>, Vec<V>) = (x.v.borrow().iter().cloned().collect(), y.v.borrow().iter().cloned().collect());
                return self.order_seq(&x, &y, op, sp);
            }
            (V::Tuple(x), V::Tuple(y)) => return self.order_seq(x, y, op, sp),
            (V::View(..), _) | (_, V::View(..)) if !matches!(a, V::Obj(_)) && !matches!(b, V::Obj(_)) => {
                let (x, y) = (self.builtin("set", vec![a.clone()], vec![], sp)?, self.builtin("set", vec![b.clone()], vec![], sp)?);
                return self.order(&x, &y, op, sp);
            }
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
            (V::Dict(x), V::Dict(y)) if matches!((x.kind, y.kind), (DK::Counter, DK::Counter)) => {
                let (x, y) = (x.d.borrow().clone(), y.d.borrow().clone());
                let (mut sub, mut sup) = (true, true);
                for k in x.keys().into_iter().chain(y.keys()) {
                    let (p, q) = (x.get(&k).cloned().unwrap_or(V::Int(0)), y.get(&k).cloned().unwrap_or(V::Int(0)));
                    match self.order(&p, &q, op, sp)? {
                        Some(Ordering::Less) => sup = false,
                        Some(Ordering::Greater) => sub = false,
                        _ => {}
                    }
                }
                match (sub, sup) {
                    (true, true) => Some(Ordering::Equal),
                    (true, _) => Some(Ordering::Less),
                    (_, true) => Some(Ordering::Greater),
                    _ => None,
                }
            }
            (V::Obj(_), _) | (_, V::Obj(_)) => {
                let (m, r) = match op {
                    "<" => ("__lt__", "__gt__"),
                    ">" => ("__gt__", "__lt__"),
                    "<=" => ("__le__", "__ge__"),
                    _ => ("__ge__", "__le__"),
                };
                let yes = match op {
                    "<" => Ordering::Less,
                    ">" => Ordering::Greater,
                    _ => Ordering::Equal,
                };
                let no = match op {
                    "<" | ">=" => Ordering::Less.reverse(),
                    _ => Ordering::Less,
                };
                let no = match op {
                    ">=" => Ordering::Less,
                    "<=" => Ordering::Greater,
                    _ => no,
                };
                for (l, m, x) in [(a, m, b), (b, r, a)] {
                    if let Some(t) = self.ask(l, m, x, sp)? {
                        return Ok(Some(if t { yes } else { no }));
                    }
                }
                // `total_ordering`: one comparison and `==` give the others.
                let total = matches!(a, V::Obj(o) if self.cs.v[o.class as usize].mro.iter().any(|k| {
                    self.cs.v[*k as usize].decl.as_ref().is_some_and(|d| d.decorators.iter().any(|d| dec_name(d) == "total_ordering"))
                }));
                if total {
                    for (m, less) in [("__lt__", true), ("__gt__", false), ("__le__", true), ("__ge__", false)] {
                        if let Some(t) = self.ask(a, m, b, sp)? {
                            let eq = self.eq(a, b, sp)?;
                            if eq {
                                return Ok(Some(Ordering::Equal));
                            }
                            return Ok(Some(if t == less { Ordering::Less } else { Ordering::Greater }));
                        }
                    }
                }
                if let (V::Obj(x), V::Obj(y)) = (a, b) {
                    let c = &self.cs.v[x.class as usize];
                    if c.ordered && !c.named_tuple && x.class == y.class {
                        let (p, q) = (self.compared_fields(x), self.compared_fields(y));
                        return self.order(&p, &q, op, sp);
                    }
                }
                let (x, y) = (self.inner(a), self.inner(b));
                if x.is_some() || y.is_some() {
                    let (x, y) = (x.unwrap_or(a.clone()), y.unwrap_or(b.clone()));
                    if !matches!(x, V::Obj(_)) && !matches!(y, V::Obj(_)) {
                        return self.order(&x, &y, op, sp);
                    }
                }
                return self.bad_cmp(a, b, op, sp);
            }
            _ => return self.bad_cmp(a, b, op, sp),
        })
    }
    /// `l.m(x)` as a yes or no, if `l` has an opinion.
    fn ask(&mut self, l: &V, m: &str, x: &V, sp: Span) -> R<Option<bool>> {
        if !matches!(l, V::Obj(o) if self.cs.has(o.class, m)) {
            return Ok(None);
        }
        let v = self.method(l, m, vec![x.clone()], vec![], sp)?;
        if not_impl(&v) {
            return Ok(None);
        }
        self.truthy(&v, sp).map(Some)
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
    #[inline]
    pub(crate) fn cmp(&mut self, op: CmpOp, a: &V, b: &V, sp: Span) -> R<bool> {
        macro_rules! quick {
            ($x:expr, $y:expr) => {
                match op {
                    CmpOp::Eq => return Ok($x == $y),
                    CmpOp::Ne => return Ok($x != $y),
                    CmpOp::Lt => return Ok($x < $y),
                    CmpOp::Le => return Ok($x <= $y),
                    CmpOp::Gt => return Ok($x > $y),
                    CmpOp::Ge => return Ok($x >= $y),
                    _ => {}
                }
            };
        }
        match (a, b) {
            (V::Int(x), V::Int(y)) => quick!(x, y),
            (V::Float(x), V::Float(y)) => quick!(x, y),
            _ => {}
        }
        self.cmp_any(op, a, b, sp)
    }
    fn cmp_any(&mut self, op: CmpOp, a: &V, b: &V, sp: Span) -> R<bool> {
        Ok(match op {
            CmpOp::Eq => self.eq(a, b, sp)?,
            CmpOp::Ne => {
                if let V::Obj(o) = a {
                    if self.cs.method(o.class, "__ne__").is_some() {
                        let r = self.method(a, "__ne__", vec![b.clone()], vec![], sp)?;
                        if !not_impl(&r) {
                            return self.truthy(&r, sp);
                        }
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
    pub(crate) fn contains(&mut self, c: &V, x: &V, sp: Span) -> R<bool> {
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
            V::Range(r) => match x {
                V::Int(i) => {
                    let (s, st, n) = &**r;
                    let d = i - s;
                    d % st == 0 && (0..*n).contains(&(d / st))
                }
                _ => false,
            },
            V::Obj(o) if self.cs.method(o.class, "__contains__").is_some() => {
                let r = self.method(c, "__contains__", vec![x.clone()], vec![], sp)?;
                return self.truthy(&r, sp);
            }
            V::Obj(o) if self.is_flag(o.class) => {
                let (V::Int(p), Some(V::Int(q))) = (&o.f.borrow()[1], self.inner_value(x)) else { return Ok(false) };
                p & q == q
            }
            V::Obj(o) if !self.cs.has(o.class, "__iter__") && self.inner(c).is_some() => {
                let y = self.inner(c).unwrap();
                return self.contains(&y, x, sp);
            }
            V::View(d, 0) => {
                self.hashable(x, sp)?;
                let r = d.d.borrow().has(x);
                r
            }
            V::Fn(f) if matches!(**f, FnV::Class(_)) => {
                let FnV::Class(k) = **f else { unreachable!() };
                if !self.cs.v[k as usize].is_enum {
                    return self.err("TypeError", "argument of type 'type' is not a container or iterable", sp);
                }
                for m in self.members(k) {
                    let V::Obj(o) = &m else { continue };
                    let y = o.f.borrow()[1].clone();
                    if same(&m, x) || self.eq(&y, x, sp)? {
                        return Ok(true);
                    }
                }
                false
            }
            V::Bytes(b) => match x {
                V::Int(i) => b.b.borrow().iter().any(|b| *b as i64 == *i),
                V::Bytes(y) => find_bytes(&b.b.borrow(), &y.b.borrow()).is_some(),
                _ => return self.err("TypeError", format!("a bytes-like object is required, not '{}'", self.type_name(x)), sp),
            },
            V::List(l) => {
                let mut i = 0;
                loop {
                    let y = match l.v.borrow().get(i) {
                        Some(y) => y.clone(),
                        None => break,
                    };
                    i += 1;
                    if same(&y, x) || self.eq(&y, x, sp)? {
                        return Ok(true);
                    }
                }
                self.charge(i as u64 / 8)?;
                false
            }
            V::None | V::Int(_) | V::Float(_) | V::Bool(_) | V::Big(_) => {
                let t = self.type_name(c);
                return self.err("TypeError", format!("argument of type '{t}' is not a container or iterable"), sp);
            }
            _ => {
                let it = self.iterator(c, sp)?;
                while let Some(y) = self.next(&it, sp)? {
                    if same(&y, x) || self.eq(&y, x, sp)? {
                        return Ok(true);
                    }
                }
                false
            }
        })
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
                let c = &self.cs.v[o.class as usize];
                if c.is_exc {
                    return self.exc_str(v, sp);
                }
                if c.is_enum {
                    return self.enum_str(v, sp);
                }
                if matches!(c.mixin, Some("str" | "int" | "float")) && !self.cs.has(o.class, "__repr__") {
                    let x = self.inner(v).unwrap_or(V::None);
                    return self.str(&x, sp);
                }
                self.repr(v, sp)
            }
            _ => self.repr(v, sp),
        }
    }
    pub(crate) fn exc_str(&mut self, v: &V, sp: Span) -> R<String> {
        let V::Obj(o) = v else { return Ok(String::new()) };
        let a = o.f.borrow()[self.cs.field(o.class, "args").unwrap_or(0)].clone();
        let V::Tuple(a) = a else { return Ok(String::new()) };
        match a.len() {
            0 => Ok(String::new()),
            1 if self.cs.is_sub(o.class, self.cs.exc("KeyError")) => self.repr(&a[0], sp),
            1 => self.str(&a[0], sp),
            2 | 3 if self.cs.is_sub(o.class, self.cs.exc("OSError")) => {
                let (n, m) = (self.str(&a[0], sp)?, self.str(&a[1], sp)?);
                let f = if a.len() == 3 { format!(": {}", self.repr(&a[2], sp)?) } else { String::new() };
                Ok(format!("[Errno {n}] {m}{f}"))
            }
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
        let at = match v {
            V::List(l) => Rc::as_ptr(l) as *const u8,
            V::Dict(l) => Rc::as_ptr(l) as *const u8,
            V::Obj(l) => Rc::as_ptr(l) as *const u8,
            _ => std::ptr::null(),
        };
        if !at.is_null() && self.printing.contains(&at) {
            self.depth -= 1;
            return Ok(match v {
                V::List(_) => "[...]",
                V::Dict(_) => "{...}",
                _ => "...",
            }
            .into());
        }
        self.printing.push(at);
        let r = self.repr0(v, sp);
        self.printing.pop();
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
                    DK::Ordered if es.is_empty() => "OrderedDict()".into(),
                    DK::Ordered => format!("OrderedDict({{{b}}})"),
                    DK::Default => {
                        let f = self.repr(&d.factory.clone(), sp)?;
                        format!("defaultdict({f}, {{{b}}})")
                    }
                }
            }
            V::Range(r) => {
                let (s, st, n) = &**r;
                let e = s + st * n;
                if *st == 1 {
                    format!("range({s}, {e})")
                } else {
                    format!("range({s}, {e}, {st})")
                }
            }
            V::Obj(o) => {
                if self.cs.has(o.class, "__repr__") {
                    return match self.method(v, "__repr__", vec![], vec![], sp)? {
                        V::Str(s) => Ok(s.s.to_string()),
                        r => {
                            let t = self.type_name(&r);
                            self.err("TypeError", format!("__repr__ returned non-string (type {t})"), sp)
                        }
                    };
                }
                self.plain_repr(v, sp)?
            }
            V::Fn(f) => {
                let at = Rc::as_ptr(f) as *const u8 as usize;
                match &**f {
                    FnV::Class(c) => {
                        let k = &self.cs.v[*c as usize];
                        let lib = k.decl.as_ref().filter(|d| d.span.s >= self.m.user_len);
                        match (lib, &k.decl) {
                            (Some(d), _) => format!("<class '{}'>", d.name.trim_start_matches('_').replacen("__", ".", 1)),
                            (_, Some(_)) if k.is_enum => format!("<enum '{}'>", k.name),
                            (_, Some(_)) => format!("<class '__main__.{}'>", k.qual),
                            _ => format!("<class '{}'>", k.name),
                        }
                    }
                    FnV::Builtin(b) if matches!(&**b, "NotImplemented" | "Ellipsis") => b.to_string(),
                    FnV::Builtin(b) if self.is_type(b) || prelude::TYPE_NAMES.contains(&&**b) => format!("<class '{b}'>"),
                    FnV::Builtin(b) => format!("<built-in function {}>", b.rsplit('.').next().unwrap()),
                    FnV::User { f, bound: Some(b), .. } => {
                        let b = b.clone();
                        format!("<bound method {} of {}>", self.qual(f), self.repr(&b, sp)?)
                    }
                    FnV::User { f, .. } => format!("<function {} at {at:#x}>", self.qual(f)),
                    FnV::Memo(..) => format!("<functools._lru_cache_wrapper object at {at:#x}>"),
                    FnV::Object => format!("<object object at {at:#x}>"),
                    FnV::Union(v) => {
                        let mut o = vec![];
                        for x in v {
                            let r = self.repr(x, sp)?;
                            o.push(r.trim_start_matches("<class '").trim_end_matches("'>").trim_start_matches("__main__.").to_string());
                        }
                        o.join(" | ")
                    }
                    FnV::Re(_) | FnV::Match(_) => self.re_repr(f, sp)?,
                    FnV::Bag(n, k) => {
                        let mut o = vec![];
                        for (n, x) in k {
                            o.push(format!("{n}={}", self.repr(x, sp)?));
                        }
                        format!("{n}({})", o.join(", "))
                    }
                    FnV::Method(r, n) => format!("<built-in method {n} of {} object at {at:#x}>", self.type_name(r)),
                    FnV::Partial(g, a, k) => {
                        let mut o = vec![self.repr(g, sp)?];
                        for x in a {
                            o.push(self.repr(x, sp)?);
                        }
                        for (n, x) in k {
                            o.push(format!("{n}={}", self.repr(x, sp)?));
                        }
                        format!("functools.partial({})", o.join(", "))
                    }
                    _ => format!("<{} object at {at:#x}>", self.type_name(v)),
                }
            }
            V::Iter(i) => {
                let at = Rc::as_ptr(i) as *const u8 as usize;
                let n = match &*i.k.borrow() {
                    It::Gen(g) => format!("generator object {}", self.qual(&g.fr.f)),
                    It::Comp(_) => "generator object <genexpr>".into(),
                    _ => format!("{} object", i.name),
                };
                format!("<{n} at {at:#x}>")
            }
            V::File(f) => format!("<{} name='{}' mode='{}' encoding='UTF-8'>", self.type_name(v), f.path, f.mode as char),
            V::Bytes(b) => {
                let r = bytes_repr(&b.b.borrow());
                if b.array { format!("bytearray({r})") } else { r }
            }
            V::View(d, k) => {
                let v = self.iter(v, sp)?;
                let _ = d;
                format!("{}([{}])", crate::iters::VIEWS[*k as usize].0, self.join(v.into_iter(), sp)?)
            }
            V::Slice(p) => format!("slice({}, {}, {})", self.repr(&p[0], sp)?, self.repr(&p[1], sp)?, self.repr(&p[2], sp)?),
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

    /// Key and value pairs of any mapping.
    pub fn pairs(&mut self, v: &V, sp: Span) -> R<Vec<(V, V)>> {
        match v {
            V::Dict(o) => Ok(o.d.borrow().iter().cloned().collect()),
            V::Obj(o) => {
                if self.cs.has(o.class, "keys") {
                    let k = self.method(v, "keys", vec![], vec![], sp)?;
                    let mut out = vec![];
                    for k in self.iter(&k, sp)? {
                        let x = self.get_item(v, &k, sp)?;
                        out.push((k, x));
                    }
                    return Ok(out);
                }
                match self.inner(v) {
                    Some(x @ V::Dict(_)) => self.pairs(&x, sp),
                    _ => self.err("TypeError", format!("'{}' object is not a mapping", self.type_name(v)), sp),
                }
            }
            _ => self.err("TypeError", format!("'{}' object is not a mapping", self.type_name(v)), sp),
        }
    }
    pub(crate) fn dict_update(&mut self, d: &Rc<DictO>, v: &V, sp: Span) -> R<()> {
        let es: Vec<(V, V)> = match v {
            V::Dict(o) => o.d.borrow().iter().cloned().collect(),
            V::Obj(o) if self.cs.has(o.class, "keys") || matches!(self.inner(v), Some(V::Dict(_))) => self.pairs(v, sp)?,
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
    pub(crate) fn count_into(&mut self, d: &Rc<DictO>, v: &V, sign: i64, sp: Span) -> R<()> {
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

    pub(crate) fn num(&mut self, v: &V, sp: Span) -> R<f64> {
        Ok(match v {
            V::Float(f) => *f,
            V::Int(i) => *i as f64,
            V::Bool(b) => *b as i64 as f64,
            V::Big(b) => big_to_f64(b),
            V::Obj(o) if self.cs.has(o.class, "__float__") => {
                let r = self.method(v, "__float__", vec![], vec![], sp)?;
                return self.num(&r, sp);
            }
            V::Obj(o) if self.cs.has(o.class, "__index__") => {
                let r = self.method(v, "__index__", vec![], vec![], sp)?;
                return self.num(&r, sp);
            }
            V::Obj(_) if self.inner(v).is_some() => {
                let x = self.inner(v).unwrap();
                return self.num(&x, sp);
            }
            _ => {
                let t = self.type_name(v);
                return self.err("TypeError", format!("must be real number, not {t}"), sp);
            }
        })
    }
    pub(crate) fn int(&mut self, v: &V, sp: Span) -> R<i64> {
        match v {
            V::Int(i) => Ok(*i),
            V::Bool(b) => Ok(*b as i64),
            V::Big(_) => self.err("OverflowError", "Python int too large to convert to C ssize_t", sp),
            V::Obj(o) if self.cs.has(o.class, "__index__") => {
                let r = self.method(v, "__index__", vec![], vec![], sp)?;
                self.int(&r, sp)
            }
            V::Obj(_) if self.inner(v).is_some() => {
                let x = self.inner(v).unwrap();
                self.int(&x, sp)
            }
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
                    V::Range(r) => r.2 as usize,
                    V::Bytes(b) => b.b.borrow().len(),
                    V::View(d, _) => d.d.borrow().len(),
                    v @ V::Obj(o) if self.cs.has(o.class, "__len__") => {
                        let r = self.method(v, "__len__", vec![], vec![], sp)?;
                        let n = self.int(&r, sp)?;
                        if n < 0 {
                            return self.err("ValueError", "__len__() should return >= 0", sp);
                        }
                        n as usize
                    }
                    v @ V::Obj(_) if self.inner(v).is_some() => {
                        let x = self.inner(v).unwrap();
                        return self.builtin("len", vec![x], vec![], sp);
                    }
                    V::Fn(f) if matches!(**f, FnV::Class(c) if self.cs.v[c as usize].is_enum) => self.iter(&a[0].clone(), sp)?.len(),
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
                range(s, st, n)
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
                match kwarg("file") {
                    None | Some(V::None) if self.redirect[0].is_none() => {}
                    f => {
                        let f = f.filter(|f| !matches!(f, V::None)).or(self.redirect[0].clone()).unwrap();
                        self.method(&f, "write", vec![s(o)], vec![], sp)?;
                        return Ok(V::None);
                    }
                }
                if !host::with(|h| h.print(&o)) {
                    return Err(spent());
                }
                V::None
            }
            "min" | "max" => {
                if argc == 0 {
                    return self.err("TypeError", format!("{b} expected at least 1 argument, got 0"), sp);
                }
                let xs = if argc == 1 { a.remove(0) } else { list(a) };
                let xs = self.iterator(&xs, sp)?;
                let key = kwarg("key").filter(|k| !matches!(k, V::None));
                let mut best: Option<(V, V)> = None;
                while let Some(x) = self.next(&xs, sp)? {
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
                if let V::Str(_) = acc {
                    return self.err("TypeError", "sum() can't sum strings [use ''.join(seq) instead]", sp);
                }
                let xs = self.iterator(&arg!(0), sp)?;
                // CPython sums floats with compensation.
                let mut c = 0.0;
                while let Some(x) = self.next(&xs, sp)? {
                    match (&acc, &x) {
                        (V::Int(s), V::Int(y)) if s.checked_add(*y).is_some() => acc = V::Int(s + y),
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
                v @ V::Obj(_) => {
                    if let (Some(x), false) = (self.inner(&v), matches!(&v, V::Obj(o) if self.cs.has(o.class, "__abs__"))) {
                        return self.builtin("abs", vec![x], vec![], sp);
                    }
                    if matches!(&v, V::Obj(o) if !self.cs.has(o.class, "__abs__")) {
                        let t = self.type_name(&v);
                        return self.err("TypeError", format!("bad operand type for abs(): '{t}'"), sp);
                    }
                    return self.method(&v, "__abs__", vec![], vec![], sp);
                }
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
                                return self.err("ValueError", format!("invalid literal for int() with base {base}: {}", r.chars().take(200).collect::<String>()), sp);
                            }
                        }
                    }
                    V::Bytes(t) => {
                        let t = s(String::from_utf8_lossy(&t.b.borrow()).into_owned());
                        a[0] = t;
                        return self.builtin("int", a, kw, sp);
                    }
                    V::Obj(o) if ["__int__", "__index__", "__trunc__"].iter().any(|m| self.cs.has(o.class, m)) => {
                        let m = ["__int__", "__index__", "__trunc__"].into_iter().find(|m| self.cs.has(o.class, m)).unwrap();
                        return self.method(&V::Obj(o), m, vec![], vec![], sp);
                    }
                    v @ V::Obj(_) if self.inner(&v).is_some() => {
                        a[0] = self.inner(&v).unwrap();
                        return self.builtin("int", a, kw, sp);
                    }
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
                    v @ (V::None | V::List(_) | V::Dict(_) | V::Tuple(_) | V::Set(_)) => {
                        let t = self.type_name(&v);
                        return self.err("TypeError", format!("float() argument must be a string or a real number, not '{t}'"), sp);
                    }
                    v if matches!(self.inner(&v), Some(V::Str(_))) => {
                        a[0] = self.inner(&v).unwrap();
                        return self.builtin("float", a, kw, sp);
                    }
                    v => V::Float(self.num(&v, sp)?),
                }
            }
            "str" => {
                if argc == 0 {
                    return Ok(s(""));
                }
                if let (V::Bytes(_), true) = (&a[0], argc > 1 || !kw.is_empty()) {
                    let b = a.remove(0);
                    return self.method(&b, "decode", a, kw, sp);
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
            "iter" if argc == 2 => iter_of(It::Until(arg!(0), arg!(1)), "callable_iterator"),
            "iter" => self.iterator(&arg!(0), sp)?,
            "next" => {
                let it = arg!(0);
                if argc == 1 {
                    // Let an object's own StopIteration through, message and all.
                    if matches!(&it, V::Obj(o) if self.cs.has(o.class, "__next__")) {
                        return self.method(&it, "__next__", vec![], vec![], sp);
                    }
                }
                match (self.next(&it, sp)?, a.get(1)) {
                    (Some(v), _) => v,
                    (None, Some(d)) => d.clone(),
                    _ => {
                        let r = if let V::Iter(o) = &it { std::mem::replace(&mut *o.ret.borrow_mut(), V::None) } else { V::None };
                        let class = self.cs.exc("StopIteration");
                        let o = obj(class, vec![tuple(if let V::None = r { vec![] } else { vec![r] })]);
                        return Err(self.raise(o, sp, false));
                    }
                }
            }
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
                let kind = match b {
                    "collections.Counter" => DK::Counter,
                    "collections.OrderedDict" => DK::Ordered,
                    _ => DK::Plain,
                };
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
                for (k, v) in kw {
                    d.d.borrow_mut().insert(s(&*k), v);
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
                let x = arg!(0);
                if let V::Obj(o) = &x {
                    if self.cs.has(o.class, "__reversed__") {
                        let r = self.method(&x, "__reversed__", vec![], vec![], sp)?;
                        return self.iterator(&r, sp);
                    }
                    if self.cs.has(o.class, "__len__") && self.cs.has(o.class, "__getitem__") {
                        let n = self.builtin("len", vec![x.clone()], vec![], sp)?;
                        let n = self.int(&n, sp)?;
                        let f = V::Fn(Rc::new(FnV::Method(x.clone(), "__getitem__".into())));
                        return Ok(iter_of(It::Map(f, vec![iter_of(It::Range(n - 1, -1, n), "range_iterator")]), "reversed"));
                    }
                }
                if matches!(x, V::Set(_) | V::Iter(_) | V::Int(_) | V::None | V::Float(_)) {
                    let t = self.type_name(&x);
                    return self.err("TypeError", format!("'{t}' object is not reversible"), sp);
                }
                let mut v = self.iter(&x, sp)?;
                v.reverse();
                iter_of(It::Vec(v.into_iter()), if let V::List(_) = x { "list_reverseiterator" } else { "reversed" })
            }
            "enumerate" => {
                let st = a.get(1).cloned().or(kwarg("start")).unwrap_or(V::Int(0));
                iter_of(It::Enum(self.iterator(&arg!(0), sp)?, st), "enumerate")
            }
            "zip" => {
                let mut its = vec![];
                for (i, x) in a.iter().enumerate() {
                    if matches!(x, V::None | V::Int(_) | V::Float(_) | V::Bool(_)) {
                        let t = self.type_name(x);
                        let _ = i;
                        return self.err("TypeError", format!("'{t}' object is not iterable"), sp);
                    }
                    its.push(self.iterator(x, sp)?);
                }
                let strict = match kwarg("strict") {
                    Some(v) => self.truthy(&v, sp)?,
                    None => false,
                };
                iter_of(It::Zip(its, strict), "zip")
            }
            "map" | "filter" => {
                let f = arg!(0);
                let mut its = vec![];
                for x in &a[1..] {
                    its.push(self.iterator(x, sp)?);
                }
                if its.is_empty() {
                    return self.err("TypeError", format!("{b}() must have at least two arguments."), sp);
                }
                if b == "map" { iter_of(It::Map(f, its), "map") } else { iter_of(It::Filter(f, its.remove(0)), "filter") }
            }
            "any" | "all" => {
                let it = self.iterator(&arg!(0), sp)?;
                while let Some(x) = self.next(&it, sp)? {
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
                    (v @ V::Obj(_), n) => {
                        if matches!(&v, V::Obj(o) if self.cs.has(o.class, "__round__")) {
                            return self.method(&v, "__round__", n.map(V::Int).into_iter().collect(), vec![], sp);
                        }
                        match self.inner(&v) {
                            Some(x) => {
                                a[0] = x;
                                return self.builtin("round", a, kw, sp);
                            }
                            None => {
                                let t = self.type_name(&v);
                                return self.err("TypeError", format!("type {t} doesn't define __round__ method"), sp);
                            }
                        }
                    }
                    (v @ (V::Int(_) | V::Big(_)), None) => v,
                    (V::Big(b), Some(n)) if n < 0 => {
                        let p = BigInt::from(10).pow((-n) as u64);
                        let (q, r) = b.div_mod_floor(&p);
                        let up = match (&r * 2i32).cmp(&p) {
                            Ordering::Greater => true,
                            Ordering::Equal => q.is_odd(),
                            _ => false,
                        };
                        big((q + up as i32) * p)
                    }
                    (v @ V::Big(_), _) => v,
                    (v, _) => {
                        let t = self.type_name(&v);
                        return self.err("TypeError", format!("type {t} doesn't define __round__ method"), sp);
                    }
                }
            }
            "divmod" => {
                let (x, y) = (arg!(0), arg!(1));
                for (me, m, o) in [(&x, "__divmod__", &y), (&y, "__rdivmod__", &x)] {
                    if matches!(me, V::Obj(k) if self.cs.has(k.class, m)) {
                        return self.method(me, m, vec![o.clone()], vec![], sp);
                    }
                }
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
                V::Bytes(b) if b.b.borrow().len() == 1 => V::Int(b.b.borrow()[0] as i64),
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
            "type" if argc == 1 => self.class_of(&a[0]),
            "type" => return self.err("TypeError", "type() with three arguments is not supported; write a class statement", sp),
            "hash" => {
                self.hashable(&arg!(0), sp)?;
                V::Int(hash_i64(&a[0]))
            }
            "object" => V::Fn(Rc::new(FnV::Object)),
            "id" => V::Int(match &a[0] {
                V::Fn(l) => Rc::as_ptr(l) as *const u8 as i64,
                V::Str(l) => Rc::as_ptr(l) as *const u8 as i64,
                V::Tuple(l) => Rc::as_ptr(l) as *const u8 as i64,
                V::Set(l) => Rc::as_ptr(l) as *const u8 as i64,
                V::List(l) => Rc::as_ptr(l) as *const u8 as i64,
                V::Obj(l) => Rc::as_ptr(l) as *const u8 as i64,
                V::Dict(l) => Rc::as_ptr(l) as *const u8 as i64,
                v => hash_i64(v),
            }),
            "callable" => V::Bool(match &arg!(0) {
                V::Fn(f) => !matches!(**f, FnV::Object | FnV::Super(_, _, None) | FnV::Desc(..)),
                V::Obj(o) => self.cs.has(o.class, "__call__"),
                _ => false,
            }),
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
                let v = match arg!(0) {
                    v @ (V::Int(_) | V::Big(_) | V::Bool(_)) => to_big(&v),
                    v => BigInt::from(self.int(&v, sp)?),
                };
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
                None | Some(V::None) => return Err(exit(0)),
                Some(V::Int(i)) => return Err(exit(*i as i32)),
                Some(v) => {
                    let m = self.str(&v.clone(), sp)?;
                    self.complain(&format!("{m}\n"));
                    return Err(exit(1));
                }
            },
            "open" => {
                let p = self.str(&arg!(0), sp)?;
                let mode = match a.get(1).cloned().or(kwarg("mode")) {
                    Some(V::Str(m)) => m.s.to_string(),
                    _ => "r".into(),
                };
                let (bin, plus) = (mode.contains('b'), mode.contains('+'));
                let kind = mode.chars().filter(|c| "rwax".contains(*c)).collect::<String>();
                if kind.len() != 1 || !mode.chars().all(|c| "rwaxbt+".contains(c)) {
                    return self.err("ValueError", format!("invalid mode: '{mode}'"), sp);
                }
                let kind = kind.as_bytes()[0];
                if kind == b'x' && host::with(|h| h.file_op("isfile", &p, "")).is_ok_and(|r| !r.is_empty()) {
                    return self.err("FileExistsError", format!("[Errno 17] File exists: '{p}'"), sp);
                }
                if kind != b'r' {
                    let r = if bin { host::with(|h| h.write_bytes(&p, "", kind == b'a')) } else { host::with(|h| h.write_file(&p, "", kind == b'a')) };
                    if let Err(e) = r {
                        return self.host_err(e, sp);
                    }
                }
                let mut text = String::new();
                if kind == b'r' || plus {
                    match if bin { host::with(|h| h.read_bytes(&p)) } else { host::with(|h| h.read_file(&p)) } {
                        Ok(t) if bin => text = t,
                        Ok(t) => text = t.replace("\r\n", "\n"),
                        Err(e) => return self.host_err(e, sp),
                    }
                }
                let at = if kind == b'a' { text.len() } else { 0 };
                let m = match (plus, bin) {
                    (true, false) => b'+',
                    (true, true) => b'P',
                    (_, true) => kind.to_ascii_uppercase(),
                    _ => kind,
                };
                V::File(Rc::new(FileO { path: p, mode: m, text: RefCell::new(text), pos: Cell::new(at) }))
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
                if k < 0 {
                    return self.err("ValueError", "number of bits must be non-negative", sp);
                }
                big(crate::modules::big_bits(&mut self.rng, k))
            }
            "random.seed" => {
                let k = self.seed_key(a.first().cloned(), sp)?;
                self.rng = Mt::keyed(&k);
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
                let t = match arg!(0) {
                    V::Bytes(b) => String::from_utf8_lossy(&b.b.borrow()).into_owned(),
                    V::Str(t) => t.s.to_string(),
                    v => {
                        let t = self.type_name(&v);
                        return self.err("TypeError", format!("the JSON object must be str, bytes or bytearray, not {t}"), sp);
                    }
                };
                let hooks = ["object_pairs_hook", "object_hook", "parse_int", "parse_float"].map(|k| kwarg(k).filter(|v| !matches!(v, V::None)));
                let r = if hooks.iter().all(|h| h.is_none()) {
                    crate::json::parse_at(&t, &mut crate::json::Dyn)
                } else {
                    match crate::json::parse_at(&t, &mut crate::json::Keep) {
                        Ok(r) => return self.hooked(r, &hooks, sp),
                        Err(e) => Err(e),
                    }
                };
                match r {
                    Ok(v) => v,
                    Err((m, i)) => {
                        let pos = t[..i].chars().count();
                        let (l, c) = crate::ast::line_col(&t, i as u32);
                        let found = self.cs.v.iter().position(|c| c.is_exc && &*c.name == "JSONDecodeError" && c.decl.as_ref().is_some_and(|d| d.span.s >= self.m.user_len));
                        if let Some(k) = found {
                            let e = self.construct(k as u32, vec![s(m), s(t), V::Int(pos as i64)], vec![], sp)?;
                            return Err(self.raise(e, sp, false));
                        }
                        return self.lib_err("JSONDecodeError", "ValueError", format!("{m}: line {l} column {c} (char {pos})"), sp);
                    }
                }
            }
            "json.dumps" if kwarg("cls").is_some_and(|c| !matches!(c, V::None)) => {
                let c = kwarg("cls").unwrap();
                let kw: Vec<_> = kw.into_iter().filter(|k| &*k.0 != "cls").collect();
                let e = self.call(&c, vec![], kw, sp)?;
                return self.method(&e, "encode", vec![arg!(0)], vec![], sp);
            }
            "json.dumps" => {
                let indent = match kwarg("indent") {
                    Some(V::Int(i)) => Some(" ".repeat(i.max(0) as usize)),
                    Some(V::Str(t)) => Some(t.s.to_string()),
                    _ => None,
                };
                let sort = matches!(kwarg("sort_keys"), Some(V::Bool(true)));
                let ascii = !matches!(kwarg("ensure_ascii"), Some(V::Bool(false)));
                let mut o = String::new();
                let seps = match kwarg("separators") {
                    Some(V::Tuple(t)) if t.len() == 2 => (self.str(&t[0], sp)?, self.str(&t[1], sp)?),
                    _ => (if indent.is_some() { "," } else { ", " }.to_string(), ": ".to_string()),
                };
                let st = Dumps { ind: indent, sort, ascii, item: seps.0, key: seps.1, default: kwarg("default").filter(|v| !matches!(v, V::None)), open: RefCell::default() };
                self.dumps(&arg!(0), &st, 0, &mut o, sp)?;
                s(o)
            }
            "copy.copy" | "copy.deepcopy" => self.copy(&arg!(0), b == "copy.deepcopy")?,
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
            _ if b.starts_with("math.") && !MORE_MATH.contains(&&b[5..]) => {
                let f = &b[5..];
                if let V::Obj(o) = &arg!(0) {
                    let m = format!("__{f}__");
                    if self.cs.has(o.class, &m) {
                        return self.method(&a[0].clone(), &m, vec![], vec![], sp);
                    }
                }
                if let ("log" | "log2" | "log10" | "sqrt", V::Big(n)) = (f, &a[0]) {
                    if let Some(v) = big_math(f, n) {
                        return Ok(match a.get(1) {
                            Some(b) => V::Float(v / self.num(&b.clone(), sp)?.ln()),
                            None => V::Float(v),
                        });
                    }
                }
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
            _ => return self.more(b, a, kw, sp),
        })
    }

    /// `copy.copy` and `copy.deepcopy`
    pub(crate) fn copy(&mut self, v: &V, deep: bool) -> R<V> {
        if self.copied.is_empty() {
            let r = self.copy_in(v, deep);
            self.copied.clear();
            return r;
        }
        self.copy_in(v, deep)
    }
    fn copy_in(&mut self, v: &V, deep: bool) -> R<V> {
        if deep {
            if let Some((_, n)) = self.copied.iter().find(|x| same(&x.0, v) && matches!(v, V::List(_) | V::Dict(_) | V::Set(_) | V::Obj(_))) {
                return Ok(n.clone());
            }
        }
        let c = |me: &mut Self, x: &V| if deep { me.copy_in(x, true) } else { Ok(x.clone()) };
        Ok(match v {
            V::List(l) => {
                let new = Rc::new(ListO { v: RefCell::default(), deque: l.deque, maxlen: l.maxlen });
                if deep {
                    self.copied.push((v.clone(), V::List(new.clone())));
                }
                let xs: Vec<V> = l.v.borrow().iter().cloned().collect();
                for x in xs {
                    let x = c(self, &x)?;
                    new.v.borrow_mut().push_back(x);
                }
                V::List(new)
            }
            V::Tuple(t) if deep => {
                let mut o = vec![];
                for x in t.iter() {
                    o.push(c(self, x)?);
                }
                tuple(o)
            }
            V::Dict(d) => {
                let new = Rc::new(DictO { d: RefCell::default(), kind: d.kind, factory: d.factory.clone() });
                if deep {
                    self.copied.push((v.clone(), V::Dict(new.clone())));
                }
                let es: Vec<(V, V)> = d.d.borrow().iter().cloned().collect();
                for (k, x) in es {
                    let (k, x) = (c(self, &k)?, c(self, &x)?);
                    new.d.borrow_mut().insert(k, x);
                }
                V::Dict(new)
            }
            V::Set(d) => V::Set(Rc::new(SetO { d: RefCell::new(d.d.borrow().clone()), frozen: d.frozen })),
            V::Obj(o) if !self.cs.v[o.class as usize].is_enum => {
                let m = if deep { "__deepcopy__" } else { "__copy__" };
                if self.cs.has(o.class, m) {
                    let a = if deep { vec![dict(value_dict())] } else { vec![] };
                    return self.method(v, m, a, vec![], NOSPAN);
                }
                let f = o.f.borrow().clone();
                let new = obj(o.class, vec![]);
                let V::Obj(n) = &new else { unreachable!() };
                if deep {
                    self.copied.push((v.clone(), new.clone()));
                }
                for x in f {
                    let x = c(self, &x)?;
                    n.f.borrow_mut().push(x);
                }
                let x = o.x.borrow().clone();
                for (k, x) in x {
                    // The built-in value inside a subclass is part of the object.
                    let x = if &*k == "." { self.copy_in(&x, deep)? } else { c(self, &x)? };
                    n.x.borrow_mut().push((k, x));
                }
                new
            }
            V::Bytes(b) => V::Bytes(Rc::new(BytesO { b: RefCell::new(b.b.borrow().clone()), array: b.array })),
            _ => v.clone(),
        })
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
        if n.starts_with("__") && !matches!(r, V::Obj(_) | V::Fn(_)) {
            return self.more_methods(r, n, a, kw, sp);
        }
        match r {
            V::Obj(o) => {
                let c = o.class;
                if let Some((f, MKind::Normal, k)) = self.cs.method(c, n) {
                    let shadow = self.cs.field(c, n).is_some() || !o.x.borrow().is_empty();
                    if !shadow && !self.is_memo(&f) {
                        let mut v = Vec::with_capacity(argc + 1);
                        v.push(r.clone());
                        v.extend(a);
                        let free = self.mfree(k, &f);
                        return self.call_user(&f, &free, v, kw, sp);
                    }
                }
                let f = self.attr(r, n, sp)?;
                self.call(&f, a, kw, sp)
            }
            V::Fn(f) if matches!(**f, FnV::Re(_) | FnV::Match(_)) && !n.starts_with("__") || matches!((r, n), (V::Fn(f), "__getitem__") if matches!(**f, FnV::Match(_))) => match &**f {
                FnV::Re(p) => self.re_method(&p.clone(), n, a, kw, sp),
                FnV::Match(m) => self.match_method(m, n, a, kw, sp),
                _ => unreachable!(),
            },
            V::Fn(f) if matches!((&**f, n), (_, "cache_info" | "cache_clear" | "__wrapped__")) && !matches!(**f, FnV::Class(_)) => self.memo_method(r, n, a, kw, sp),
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
                    "copy" => self.copy(r, false)?,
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
                                let k = if l.deque { "deque" } else { "list" };
                                return self.err("ValueError", format!("{k}.index(x): x not in {k}"), sp);
                            }
                            _ => {
                                let k = if l.deque { "deque" } else { "list" };
                                return self.err("ValueError", format!("{k}.remove(x): x not in {k}"), sp);
                            }
                        }
                    }
                    _ => return self.no_method(r, n, a, kw, sp),
                })
            }
            V::Bool(b) => self.method(&V::Int(*b as i64), n, a, kw, sp),
            V::Tuple(t) => match n {
                "index" | "count" => {
                    let l = list(t.to_vec());
                    self.method(&l, n, a, kw, sp)
                }
                _ => self.no_method(r, n, a, kw, sp),
            },
            V::Dict(d) => Ok(match n {
                "get" => {
                    self.hashable(&arg!(0), sp)?;
                    let v = d.d.borrow().get(&a[0]).cloned();
                    v.unwrap_or_else(|| a.get(1).cloned().unwrap_or(V::None))
                }
                "keys" => V::View(d.clone(), 0),
                "values" if d.kind != DK::Counter || n == "values" => V::View(d.clone(), 1),
                "elements" => {
                    if n == "elements" {
                        let mut o = vec![];
                        for (k, v) in d.d.borrow().iter() {
                            if let V::Int(c) = v {
                                (0..*c).for_each(|_| o.push(k.clone()))
                            }
                        }
                        return Ok(iter_vec(o));
                    }
                    V::None
                }
                "items" => V::View(d.clone(), 2),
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
                    if d.kind == DK::Counter && !kw.is_empty() {
                        let mut x = crate::value::Dict::default();
                        kw.into_iter().for_each(|(k, v)| x.insert(s(&*k), v));
                        self.count_into(d, &crate::value::dict(x), if n == "update" { 1 } else { -1 }, sp)?;
                        return Ok(V::None);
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
                "copy" => self.copy(r, false)?,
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
                _ => return self.no_method(r, n, a, kw, sp),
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
                    "copy" => self.copy(r, false)?,
                    "union" | "intersection" | "difference" | "symmetric_difference" => {
                        let op = match n {
                            "union" => Op::BitOr,
                            "intersection" => Op::BitAnd,
                            "difference" => Op::Sub,
                            _ => Op::BitXor,
                        };
                        let mut acc = self.copy(r, false)?;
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
                    _ => return self.no_method(r, n, a, kw, sp),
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
                    "format" => s(self.str_format(t, &a, &kw, sp)?),
                    "format_map" => {
                        let kv = arg!(0);
                        s(self.str_format_map(t, &kv, sp)?)
                    }
                    _ if n.starts_with("is") => V::Bool(str_test(t, n)),
                    _ => return self.no_method(r, n, a, kw, sp),
                })
            }
            _ => self.no_method(r, n, a, kw, sp),
        }
    }
    fn no_method(&mut self, r: &V, n: &str, a: Vec<V>, kw: Vec<(Rc<str>, V)>, sp: Span) -> R<V> {
        self.more_methods(r, n, a, kw, sp)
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
        Op::MatMul => "__matmul__",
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
            "hypot" => crate::num::norm(&[x, y.unwrap_or(0.0)]),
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

/// Drop a value that is most likely a number, for which there is nothing to do.
#[inline(always)]
fn done(v: V) {
    if matches!(v, V::Int(_) | V::Float(_) | V::Undef | V::None | V::Bool(_)) {
        std::mem::forget(v)
    }
}
/// Arithmetic on two plain numbers, when nothing about it is out of the ordinary.
#[inline(always)]
fn quick(op: Op, a: &V, b: &V) -> Option<V> {
    match (a, b) {
        (V::Int(x), V::Int(y)) => match op {
            Op::Add => x.checked_add(*y).map(V::Int),
            Op::Sub => x.checked_sub(*y).map(V::Int),
            Op::Mul => x.checked_mul(*y).map(V::Int),
            Op::Mod if *y > 0 => Some(V::Int(x.rem_euclid(*y))),
            Op::FloorDiv if *y > 0 => Some(V::Int(x.div_euclid(*y))),
            Op::BitAnd => Some(V::Int(x & y)),
            Op::BitXor => Some(V::Int(x ^ y)),
            _ => None,
        },
        (V::Float(x), V::Float(y)) => match op {
            Op::Add => Some(V::Float(x + y)),
            Op::Sub => Some(V::Float(x - y)),
            Op::Mul => Some(V::Float(x * y)),
            Op::Div if *y != 0.0 => Some(V::Float(x / y)),
            _ => None,
        },
        _ => None,
    }
}
