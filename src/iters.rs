//! Values produced one at a time: iterators, generators and generator expressions.
use crate::ast::*;
use crate::interp::{halted, resume_halt, Flow, Frame, Interp, Stop, R};
use crate::value::*;

use std::collections::HashSet;
use std::rc::Rc;

/// A generator, paused at a `yield`. What is left to do is a stack of tasks, innermost last.
/// The pointers lead into the syntax tree of `fr.f`, which the frame keeps alive.
pub struct Gen {
    pub fr: Frame,
    st: Vec<Task>,
    /// Where the value given to `send` goes.
    want: Option<*const Expr>,
    pub ret: V,
    marks: Rc<HashSet<*const Stmt>>,
    begun: bool,
}
enum Task {
    Block(*const [Stmt], usize),
    While(*const Stmt),
    For(*const Stmt, V),
    Try(*const Stmt, Stage),
    With(*const Stmt, Vec<V>),
    From(V, *const Expr),
}
enum Stage {
    Body,
    Else,
    Handler(V),
    Finally(R<Flow>),
}
/// A generator expression. Its variables are its own copy of the frame.
pub struct Comp {
    e: *const Expr,
    fr: Frame,
    its: Vec<V>,
}

/// Statements that have a `yield` somewhere inside.
fn mark(b: &[Stmt], out: &mut HashSet<*const Stmt>) -> bool {
    let mut any = false;
    for s in b {
        let inner = match &s.k {
            SK::Assign(_, v) => matches!(v.k, EK::Yield(_) | EK::YieldFrom(_)),
            SK::If(_, a, b) | SK::While(_, a, b) | SK::For(_, _, a, b) => mark(a, out) | mark(b, out),
            SK::With(_, a) => mark(a, out),
            SK::Match(_, c) => c.iter().fold(false, |x, c| mark(&c.body, out) | x),
            SK::Try(a, h, b, c) => {
                let hs = h.iter().fold(false, |x, h| mark(&h.body, out) | x);
                mark(a, out) | hs | mark(b, out) | mark(c, out)
            }
            _ => false,
        };
        if inner {
            out.insert(s as *const Stmt);
        }
        any |= inner;
    }
    any
}

impl Gen {
    /// Would dropping this skip a `finally` or an `__exit__`?
    fn owes(&self) -> bool {
        self.begun && self.st.iter().any(|t| match t {
            Task::With(..) => true,
            Task::Try(s, st) => !matches!(st, Stage::Finally(_)) && matches!(unsafe { &(**s).k }, SK::Try(_, _, _, f) if !f.is_empty()),
            _ => false,
        })
    }
}
impl Drop for Gen {
    fn drop(&mut self) {
        if self.owes() {
            if let Some(i) = crate::interp::cur() {
                let _ = i.close(self);
            }
        }
    }
}

impl Interp {
    pub fn generator(&mut self, fr: Frame) -> V {
        let f = fr.f.clone();
        let marks = self.marks.entry(f.id).or_insert_with(|| {
            let mut m = HashSet::new();
            mark(&f.body, &mut m);
            Rc::new(m)
        });
        let g = Gen { st: vec![Task::Block(&f.body[..], 0)], want: None, ret: V::None, marks: marks.clone(), fr, begun: false };
        iter_of(It::Gen(Box::new(g)), "generator")
    }

    /// Continue until the next `yield`; `None` when the function returns.
    fn resume(&mut self, g: &mut Gen, input: R<V>) -> R<Option<V>> {
        self.tick()?;
        if self.depth >= self.max_depth {
            return self.err("RecursionError", "maximum recursion depth exceeded", Span::default());
        }
        g.begun = true;
        let (tries, held) = (self.tries, self.handling.len());
        for t in &g.st {
            match t {
                Task::Try(s, Stage::Body) => self.tries += catches(*s) as usize,
                Task::Try(_, Stage::Handler(v)) => self.handling.push(v.clone()),
                _ => {}
            }
        }
        self.depth += 1;
        let r = self.go(g, input);
        self.depth -= 1;
        self.tries = tries;
        self.handling.truncate(held);
        match r {
            Ok(Some(v)) => return Ok(Some(v)),
            Ok(None) => {
                g.st.clear();
                Ok(None)
            }
            Err(e) => {
                g.st.clear();
                if let Stop::Exc(x) = &e {
                    if self.is_exc(&x.obj, "StopIteration") {
                        return self.err("RuntimeError", "generator raised StopIteration", x.span);
                    }
                }
                Err(self.traced(e, &g.fr))
            }
        }
    }

    fn go(&mut self, g: &mut Gen, input: R<V>) -> R<Option<V>> {
        let mut out: R<Flow> = Ok(Flow::Next);
        if let Some(Task::From(it, t)) = g.st.last() {
            let (it, t) = (it.clone(), *t);
            match self.send(&it, input, Span::default()) {
                Ok(Some(v)) => return Ok(Some(v)),
                Ok(None) => {
                    g.st.pop();
                    out = self.assign(unsafe { &*t }, returned(&it), &mut g.fr).map(|_| Flow::Next);
                }
                Err(e) => {
                    g.st.pop();
                    out = Err(e)
                }
            }
        } else {
            match (input, g.want.take()) {
                (Ok(v), Some(t)) => out = self.assign(unsafe { &*t }, v, &mut g.fr).map(|_| Flow::Next),
                (Ok(_), None) => {}
                (Err(e), _) => out = Err(e),
            }
        }
        loop {
            if !matches!(out, Ok(Flow::Next)) {
                match self.unwind(g, out) {
                    None => {}
                    Some(Ok(f)) => {
                        g.ret = if let Flow::Return(v) = f { v } else { V::None };
                        return Ok(None);
                    }
                    Some(Err(e)) => return Err(e),
                }
            }
            out = Ok(Flow::Next);
            let Some(top) = g.st.last_mut() else {
                g.ret = V::None;
                return Ok(None);
            };
            match top {
                Task::Block(b, i) => {
                    let b = unsafe { &**b };
                    let Some(s) = b.get(*i) else {
                        g.st.pop();
                        continue;
                    };
                    *i += 1;
                    if !g.marks.contains(&(s as *const Stmt)) {
                        out = self.stmt(s, &mut g.fr);
                        continue;
                    }
                    match self.open(g, s) {
                        Ok(Some(v)) => return Ok(Some(v)),
                        Ok(None) => {}
                        Err(e) => out = Err(e),
                    }
                }
                Task::While(s) => {
                    let SK::While(c, a, b) = (unsafe { &(**s).k }) else { unreachable!() };
                    let yes = self.tick().and_then(|_| self.eval(c, &mut g.fr)).and_then(|v| self.truthy(&v, c.span));
                    match yes {
                        Ok(true) => g.st.push(Task::Block(&a[..], 0)),
                        Ok(false) => {
                            g.st.pop();
                            g.st.push(Task::Block(&b[..], 0))
                        }
                        Err(e) => {
                            g.st.pop();
                            out = Err(e)
                        }
                    }
                }
                Task::For(s, it) => {
                    let SK::For(t, i, a, b) = (unsafe { &(**s).k }) else { unreachable!() };
                    let it = it.clone();
                    let r = self.tick().and_then(|_| self.next(&it, i.span));
                    match r {
                        Ok(Some(x)) => match self.assign(t, x, &mut g.fr) {
                            Ok(()) => g.st.push(Task::Block(&a[..], 0)),
                            Err(e) => {
                                g.st.pop();
                                out = Err(e)
                            }
                        },
                        Ok(None) => {
                            g.st.pop();
                            g.st.push(Task::Block(&b[..], 0))
                        }
                        Err(e) => {
                            g.st.pop();
                            out = Err(e)
                        }
                    }
                }
                Task::Try(s, stage) => {
                    let SK::Try(_, _, e, f) = (unsafe { &(**s).k }) else { unreachable!() };
                    match std::mem::replace(stage, Stage::Else) {
                        Stage::Body => {
                            self.tries -= catches(*s) as usize;
                            g.st.push(Task::Block(&e[..], 0))
                        }
                        Stage::Finally(r) => {
                            g.st.pop();
                            out = r
                        }
                        st => {
                            if let Stage::Handler(_) = st {
                                self.handling.pop();
                            }
                            *stage = Stage::Finally(Ok(Flow::Next));
                            g.st.push(Task::Block(&f[..], 0))
                        }
                    }
                }
                Task::With(s, open) => {
                    let (open, sp) = (std::mem::take(open), unsafe { (**s).span });
                    g.st.pop();
                    out = self.leave(open, Ok(Flow::Next), sp);
                }
                Task::From(it, t) => {
                    let (it, t) = (it.clone(), *t);
                    match self.next(&it, Span::default()) {
                        Ok(Some(v)) => return Ok(Some(v)),
                        Ok(None) => {
                            g.st.pop();
                            out = self.assign(unsafe { &*t }, returned(&it), &mut g.fr).map(|_| Flow::Next);
                        }
                        Err(e) => {
                            g.st.pop();
                            out = Err(e)
                        }
                    }
                }
            }
        }
    }

    /// Start a statement that has a `yield` inside.
    fn open(&mut self, g: &mut Gen, s: &Stmt) -> R<Option<V>> {
        self.tick()?;
        match &s.k {
            SK::Assign(t, Expr { k: EK::Yield(e), .. }) => {
                let v = match e {
                    Some(e) => self.eval(e, &mut g.fr)?,
                    None => V::None,
                };
                g.want = Some(&t[0]);
                return Ok(Some(v));
            }
            SK::Assign(t, Expr { k: EK::YieldFrom(e), span }) => {
                let v = self.eval(e, &mut g.fr)?;
                let it = self.iterator(&v, *span)?;
                g.st.push(Task::From(it, &t[0]));
            }
            SK::If(c, a, b) => {
                let v = self.eval(c, &mut g.fr)?;
                let b = if self.truthy(&v, c.span)? { a } else { b };
                g.st.push(Task::Block(&b[..], 0));
            }
            SK::While(..) => g.st.push(Task::While(s)),
            SK::For(_, i, ..) => {
                let v = self.eval(i, &mut g.fr)?;
                let it = self.iterator(&v, i.span)?;
                g.st.push(Task::For(s, it));
            }
            SK::Try(b, ..) => {
                self.tries += catches(s) as usize;
                g.st.push(Task::Try(s, Stage::Body));
                g.st.push(Task::Block(&b[..], 0));
            }
            SK::With(items, b) => {
                let mut open = vec![];
                match self.enter_with(items, &mut open, &mut g.fr) {
                    Ok(()) => {
                        g.st.push(Task::With(s, open));
                        g.st.push(Task::Block(&b[..], 0));
                    }
                    Err(e) => {
                        self.leave(open, Err(e), s.span)?;
                    }
                }
            }
            SK::Match(e, cs) => {
                let v = self.eval(e, &mut g.fr)?;
                if let Some(c) = self.select(&v, cs, &mut g.fr)? {
                    g.st.push(Task::Block(&c.body[..], 0));
                }
            }
            _ => {}
        }
        Ok(None)
    }

    /// Carry a `break`, `continue`, `return` or error outwards. `None` once something dealt with it.
    fn unwind(&mut self, g: &mut Gen, mut out: R<Flow>) -> Option<R<Flow>> {
        loop {
            let Some(t) = g.st.last_mut() else { return Some(out) };
            match t {
                Task::Block(..) | Task::From(..) => {
                    g.st.pop();
                }
                Task::While(_) | Task::For(..) => match out {
                    Ok(Flow::Continue) => return None,
                    Ok(Flow::Break) => {
                        g.st.pop();
                        return None;
                    }
                    _ => {
                        g.st.pop();
                    }
                },
                Task::Try(s, stage) => {
                    let s = *s;
                    let SK::Try(_, hs, _, f) = (unsafe { &(*s).k }) else { unreachable!() };
                    match std::mem::replace(stage, Stage::Else) {
                        Stage::Finally(_) => {
                            g.st.pop();
                            continue;
                        }
                        Stage::Body => {
                            self.tries -= catches(s) as usize;
                            out = self.exit_as_exc(out, hs);
                            if let Err(Stop::Exc(x)) = out {
                                match self.find_handler(&x, hs, &mut g.fr) {
                                    Ok(Some(h)) => {
                                        let Some(Task::Try(_, stage)) = g.st.last_mut() else { unreachable!() };
                                        *stage = Stage::Handler(x.obj.clone());
                                        self.handling.push(x.obj.clone());
                                        g.st.push(Task::Block(&h.body[..], 0));
                                        return None;
                                    }
                                    Ok(None) => out = Err(Stop::Exc(x)),
                                    Err(e) => out = Err(e),
                                }
                            }
                        }
                        Stage::Handler(_) => {
                            self.handling.pop();
                        }
                        Stage::Else => {}
                    }
                    let Some(Task::Try(_, stage)) = g.st.last_mut() else { unreachable!() };
                    *stage = Stage::Finally(out);
                    g.st.push(Task::Block(&f[..], 0));
                    return None;
                }
                Task::With(s, open) => {
                    let (open, sp) = (std::mem::take(open), unsafe { (**s).span });
                    g.st.pop();
                    out = self.leave(open, out, sp);
                    if let Ok(Flow::Next) = out {
                        return None;
                    }
                }
            }
        }
    }

    /// `generator.close()`
    pub fn close(&mut self, g: &mut Gen) -> R<()> {
        if !g.owes() {
            g.st.clear();
            return Ok(());
        }
        let e = self.err::<V>("GeneratorExit", "", Span::default());
        match self.resume(g, e) {
            Ok(None) => Ok(()),
            Ok(Some(_)) => self.err("RuntimeError", "generator ignored GeneratorExit", Span::default()),
            Err(Stop::Exc(x)) if self.is_exc(&x.obj, "GeneratorExit") => Ok(()),
            Err(e) => Err(e),
        }
    }

    /// Hand a value, or an error, to a paused generator.
    pub fn send(&mut self, it: &V, input: R<V>, sp: Span) -> R<Option<V>> {
        if let V::Iter(o) = it {
            let mut k = std::mem::replace(&mut *o.k.borrow_mut(), It::Busy);
            if let It::Gen(g) = &mut k {
                if let (false, Ok(v)) = (g.begun, &input) {
                    if !matches!(v, V::None) {
                        *o.k.borrow_mut() = k;
                        return self.err("TypeError", "can't send non-None value to a just-started generator", sp);
                    }
                }
                let r = self.resume(g, input);
                if !matches!(r, Ok(Some(_))) {
                    *o.ret.borrow_mut() = g.ret.clone();
                    k = It::Done;
                }
                *o.k.borrow_mut() = k;
                return r;
            }
            *o.k.borrow_mut() = k;
        }
        if let (V::Obj(o), Ok(v)) = (it, &input) {
            if !matches!(v, V::None) && self.cs.has(o.class, "send") {
                return self.method(it, "send", vec![v.clone()], vec![], sp).map(Some);
            }
        }
        input?;
        self.next(it, sp)
    }

    /// `iter(v)`
    pub fn iterator(&mut self, v: &V, sp: Span) -> R<V> {
        Ok(match v {
            V::Iter(_) | V::File(_) => v.clone(),
            V::List(l) => iter_of(It::Seq(v.clone(), 0), if l.deque { "_collections._deque_iterator" } else { "list_iterator" }),
            V::Tuple(_) => iter_of(It::Seq(v.clone(), 0), "tuple_iterator"),
            V::Range(r) => iter_of(It::Range(r.0, r.1, r.2), "range_iterator"),
            V::Dict(d) => {
                let k = d.d.borrow().keys();
                let n = k.len();
                iter_of(It::Keys(k.into_iter(), v.clone(), n), "dict_keyiterator")
            }
            V::View(d, kind) => {
                let k = self.iter(v, sp)?;
                let n = k.len();
                iter_of(It::Keys(k.into_iter(), V::Dict(d.clone()), n), VIEWS[*kind as usize].1)
            }
            V::Set(d) => {
                let k = d.d.borrow().keys();
                let n = k.len();
                iter_of(It::Keys(k.into_iter(), v.clone(), n), "set_iterator")
            }
            V::Obj(o) => {
                if self.cs.has(o.class, "__iter__") {
                    let r = self.method(v, "__iter__", vec![], vec![], sp)?;
                    let ok = match &r {
                        V::Iter(_) | V::File(_) => true,
                        V::Obj(o) => self.cs.has(o.class, "__next__"),
                        _ => false,
                    };
                    if !ok {
                        let t = self.type_name(&r);
                        return self.err("TypeError", format!("iter() returned non-iterator of type '{t}'"), sp);
                    }
                    r
                } else if let Some(x) = self.inner(v) {
                    self.iterator(&x, sp)?
                } else if self.cs.has(o.class, "__getitem__") {
                    iter_of(It::Seq(v.clone(), 0), "iterator")
                } else {
                    let t = self.type_name(v);
                    return self.err("TypeError", format!("'{t}' object is not iterable"), sp);
                }
            }
            _ => iter_of(It::Vec(self.iter(v, sp)?.into_iter()), if let V::Str(_) = v { "str_ascii_iterator" } else { "iterator" }),
        })
    }

    /// The next value of an iterator, or `None` at its end.
    pub fn next(&mut self, it: &V, sp: Span) -> R<Option<V>> {
        match it {
            V::Iter(o) => {
                // The common kinds need no help from the engine.
                match &mut *o.k.borrow_mut() {
                    It::Vec(v) => return Ok(v.next()),
                    It::Range(a, st, n) => {
                        if *n <= 0 {
                            return Ok(None);
                        }
                        let v = *a;
                        (*a, *n) = (a.wrapping_add(*st), *n - 1);
                        return Ok(Some(V::Int(v)));
                    }
                    It::Done => return Ok(None),
                    _ => {}
                }
                let mut k = std::mem::replace(&mut *o.k.borrow_mut(), It::Busy);
                let r = self.advance(&mut k, sp);
                if let It::Gen(g) = &k {
                    if !matches!(r, Ok(Some(_))) {
                        *o.ret.borrow_mut() = g.ret.clone();
                    }
                }
                *o.k.borrow_mut() = if let Ok(Some(_)) = r { k } else { It::Done };
                r
            }
            V::Obj(o) if self.cs.has(o.class, "__next__") => {
                self.tries += 1;
                let r = self.method(it, "__next__", vec![], vec![], sp);
                self.tries -= 1;
                match r {
                    Ok(v) => Ok(Some(v)),
                    Err(Stop::Exc(x)) if self.is_exc(&x.obj, "StopIteration") => Ok(None),
                    Err(e) => Err(e),
                }
            }
            V::File(f) => {
                if f.pos.get() == usize::MAX {
                    return self.err("ValueError", "I/O operation on closed file.", sp);
                }
                let t = f.text.borrow();
                let l = t[f.pos.get()..].split_inclusive('\n').next().map(|l| l.to_string());
                f.pos.set(f.pos.get() + l.as_ref().map_or(0, |l| l.len()));
                let bin = f.mode.is_ascii_uppercase();
                Ok(l.map(|l| if bin { bytes(l.chars().map(|c| c as u32 as u8).collect()) } else { s(l) }))
            }
            _ => {
                let t = self.type_name(it);
                self.err("TypeError", format!("'{t}' object is not an iterator"), sp)
            }
        }
    }

    fn advance(&mut self, k: &mut It, sp: Span) -> R<Option<V>> {
        Ok(match k {
            It::Busy => return self.err("ValueError", "generator already executing", sp),
            It::Seq(v, i) => {
                let n = *i as usize;
                *i += 1;
                match v {
                    V::List(l) => l.v.borrow().get(n).cloned(),
                    V::Tuple(t) => t.get(n).cloned(),
                    v => {
                        self.tries += 1;
                        let r = self.get_item(v, &V::Int(n as i64), sp);
                        self.tries -= 1;
                        match r {
                            Ok(v) => Some(v),
                            Err(Stop::Exc(x)) if self.is_exc(&x.obj, "IndexError") => None,
                            Err(e) => return Err(e),
                        }
                    }
                }
            }
            It::Keys(v, d, n) => {
                let (now, what) = match d {
                    V::Dict(d) => (d.d.borrow().len(), "dictionary"),
                    V::Set(d) => (d.d.borrow().len(), "Set"),
                    _ => (*n, ""),
                };
                if now != *n {
                    return self.err("RuntimeError", format!("{what} changed size during iteration"), sp);
                }
                v.next()
            }
            It::Enum(it, n) => match self.next(it, sp)? {
                Some(x) => {
                    let i = n.clone();
                    *n = self.bin(Op::Add, n, &V::Int(1), sp)?;
                    Some(tuple(vec![i, x]))
                }
                None => None,
            },
            It::Zip(its, strict) => {
                let mut row = Vec::with_capacity(its.len());
                for (i, it) in its.iter().enumerate() {
                    match self.next(it, sp)? {
                        Some(x) => row.push(x),
                        None if *strict => {
                            let few = |k: usize| if k == 1 { "argument 1".into() } else { format!("arguments 1-{k}") };
                            if i > 0 {
                                return self.err("ValueError", format!("zip() argument {} is shorter than {}", i + 1, few(i)), sp);
                            }
                            for (j, it) in its.iter().enumerate().skip(1) {
                                if self.next(it, sp)?.is_some() {
                                    return self.err("ValueError", format!("zip() argument {} is longer than {}", j + 1, few(j)), sp);
                                }
                            }
                            return Ok(None);
                        }
                        None => return Ok(None),
                    }
                }
                if row.is_empty() {
                    None
                } else {
                    Some(tuple(row))
                }
            }
            It::Map(f, its) => {
                let mut row = Vec::with_capacity(its.len());
                for it in its.iter() {
                    match self.next(it, sp)? {
                        Some(x) => row.push(x),
                        None => return Ok(None),
                    }
                }
                let f = f.clone();
                Some(self.call(&f, row, vec![], sp)?)
            }
            It::Filter(f, it) => loop {
                self.tick()?;
                let Some(x) = self.next(it, sp)? else { return Ok(None) };
                let r = if let V::None = f { x.clone() } else { self.call(&f.clone(), vec![x.clone()], vec![], sp)? };
                if self.truthy(&r, sp)? {
                    break Some(x);
                }
            },
            It::Tee(it, seen, i) => {
                let V::List(l) = seen else { return Ok(None) };
                let old = l.v.borrow().get(*i).cloned();
                let x = match old {
                    Some(x) => Some(x),
                    None => {
                        let x = self.next(it, sp)?;
                        if let Some(x) = &x {
                            l.v.borrow_mut().push_back(x.clone());
                        }
                        x
                    }
                };
                *i += x.is_some() as usize;
                x
            }
            It::Until(f, end) => {
                let v = self.call(&f.clone(), vec![], vec![], sp)?;
                if self.eq(&v, end, sp)? {
                    None
                } else {
                    Some(v)
                }
            }
            It::Gen(g) => self.resume(g, Ok(V::None))?,
            It::Comp(c) => self.next_comp(c)?,
            It::Done | It::Vec(_) | It::Range(..) => None,
        })
    }

    /// Make a generator expression, which runs only as values are asked for.
    pub fn lazy(&mut self, e: &Expr, fr: &mut Frame) -> R<V> {
        let EK::Comp(_, _, _, fs) = &e.k else { unreachable!() };
        let first = self.eval(&fs[0].iter, fr)?;
        let it = self.iterator(&first, fs[0].iter.span)?;
        let c = Comp { e, fr: Frame { l: fr.l.clone(), free: fr.free.clone(), f: fr.f.clone() }, its: vec![it] };
        Ok(iter_of(It::Comp(Box::new(c)), "generator"))
    }
    fn next_comp(&mut self, c: &mut Comp) -> R<Option<V>> {
        let EK::Comp(_, a, _, fs) = (unsafe { &(*c.e).k }) else { unreachable!() };
        'next: loop {
            let k = c.its.len();
            if k == 0 {
                return Ok(None);
            }
            let f = &fs[k - 1];
            let it = c.its[k - 1].clone();
            let Some(x) = self.next(&it, f.iter.span)? else {
                c.its.pop();
                continue;
            };
            self.tick()?;
            self.assign(&f.target, x, &mut c.fr)?;
            for i in &f.ifs {
                let v = self.eval(i, &mut c.fr)?;
                if !self.truthy(&v, i.span)? {
                    continue 'next;
                }
            }
            if k == fs.len() {
                return self.eval(a, &mut c.fr).map(Some);
            }
            let v = self.eval(&fs[k].iter, &mut c.fr)?;
            c.its.push(self.iterator(&v, fs[k].iter.span)?);
        }
    }

    /// Everything an iterable yields.
    pub fn iter(&mut self, v: &V, sp: Span) -> R<Vec<V>> {
        Ok(match v {
            V::List(l) => l.v.borrow().iter().cloned().collect(),
            V::Tuple(t) => t.to_vec(),
            V::Str(t) => t.s.chars().map(|c| s(c.to_string())).collect(),
            V::Bytes(b) => b.b.borrow().iter().map(|b| V::Int(*b as i64)).collect(),
            V::Dict(d) => d.d.borrow().keys(),
            V::View(d, k) => {
                let d = d.d.borrow();
                match k {
                    0 => d.keys(),
                    1 => d.iter().map(|x| x.1.clone()).collect(),
                    _ => d.iter().map(|x| tuple(vec![x.0.clone(), x.1.clone()])).collect(),
                }
            }
            V::Set(d) => d.d.borrow().keys(),
            V::Range(r) => {
                let (a, st, n) = &**r;
                self.charge(*n as u64)?;
                if !crate::mem::fits((*n as usize).saturating_mul(std::mem::size_of::<V>())) {
                    return self.err("MemoryError", "", sp);
                }
                (0..*n).map(|i| V::Int(a + i * st)).collect()
            }
            V::Fn(f) => {
                if let FnV::Class(c) = **f {
                    if self.cs.v[c as usize].is_enum {
                        return Ok(self.members(c));
                    }
                }
                let t = if matches!(**f, FnV::Class(_)) { "type".into() } else { self.type_name(v) };
                return self.err("TypeError", format!("'{t}' object is not iterable"), sp);
            }
            V::Iter(o) => {
                if let It::Vec(v) = &mut *o.k.borrow_mut() {
                    return Ok(v.by_ref().collect());
                }
                self.drain(v, sp)?
            }
            V::Obj(_) | V::File(_) => {
                let it = self.iterator(v, sp)?;
                self.drain(&it, sp)?
            }
            _ => {
                let t = self.type_name(v);
                return self.err("TypeError", format!("'{t}' object is not iterable"), sp);
            }
        })
    }
    fn drain(&mut self, it: &V, sp: Span) -> R<Vec<V>> {
        let mut out = vec![];
        while let Some(x) = self.next(it, sp)? {
            self.tick()?;
            out.push(x);
        }
        Ok(out)
    }

    /// `with a as x, b as y:`
    pub fn enter_with(&mut self, items: &[(Expr, Option<Expr>)], open: &mut Vec<V>, fr: &mut Frame) -> R<()> {
        for (e, t) in items {
            let v = self.eval(e, fr)?;
            let x = match &v {
                V::Obj(o) => {
                    for m in ["__enter__", "__exit__"] {
                        if !self.cs.has(o.class, m) {
                            let n = self.type_name(&v);
                            let m = if m == "__enter__" { "(missed __exit__ method)" } else { "(missed __exit__ method)" };
                            let _ = m;
                            return self.err("TypeError", format!("'{n}' object does not support the context manager protocol"), e.span);
                        }
                    }
                    self.method(&v, "__enter__", vec![], vec![], e.span)?
                }
                V::File(_) => v.clone(),
                _ => {
                    let n = self.type_name(&v);
                    return self.err("TypeError", format!("'{n}' object does not support the context manager protocol"), e.span);
                }
            };
            open.push(v);
            if let Some(t) = t {
                self.assign(t, x, fr)?;
            }
        }
        Ok(())
    }
    /// Leave a `with` block, in whatever way it ended.
    pub fn leave(&mut self, open: Vec<V>, mut r: R<Flow>, sp: Span) -> R<Flow> {
        for v in open.into_iter().rev() {
            let why = halted();
            if matches!(r, Err(Stop::Halt)) && why.is_none() {
                return r;
            }
            let V::Obj(_) = &v else { continue };
            let exc = if let Err(Stop::Exc(x)) = &r { Some(x.obj.clone()) } else { None };
            let args = match &exc {
                Some(e) => vec![self.class_of(e), e.clone(), V::None],
                None => vec![V::None; 3],
            };
            if let Some(e) = &exc {
                self.handling.push(e.clone());
            }
            let x = self.method(&v, "__exit__", args, vec![], sp).and_then(|x| self.truthy(&x, sp));
            if exc.is_some() {
                self.handling.pop();
            }
            match x {
                Ok(true) if exc.is_some() => r = Ok(Flow::Next),
                Ok(_) => resume_halt(why),
                // The same error passed on, as `contextmanager` does, keeps its place in the program.
                Err(Stop::Exc(x)) if exc.as_ref().is_some_and(|e| same(e, &x.obj)) => {}
                Err(e) => r = Err(e),
            }
        }
        r
    }
}

fn catches(s: *const Stmt) -> bool {
    matches!(unsafe { &(*s).k }, SK::Try(_, h, ..) if !h.is_empty())
}
/// What a finished generator returned.
fn returned(it: &V) -> V {
    match it {
        V::Iter(o) => o.ret.borrow().clone(),
        _ => V::None,
    }
}
pub const VIEWS: [(&str, &str); 3] =
    [("dict_keys", "dict_keyiterator"), ("dict_values", "dict_valueiterator"), ("dict_items", "dict_itemiterator")];

