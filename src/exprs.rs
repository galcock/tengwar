//! Expressions: typing and lowering.
use crate::ast::*;
use crate::check::*;
use crate::classes::*;
use crate::ir::*;
use crate::ty::*;
use std::rc::Rc;

impl<'a> Ck<'a> {
    /// A condition as 0 or 1.
    pub fn cond(&mut self, e: &Expr) -> E {
        match &e.k {
            EK::And(v) | EK::Or(v) => {
                let is_and = matches!(e.k, EK::And(_));
                let keep = self.fx.env.narrow.clone();
                let mut es = vec![];
                for x in v {
                    es.push(self.cond(x));
                    self.assume(x, is_and);
                }
                self.fx.env.narrow = keep;
                let mut it = es.into_iter().rev();
                let last = it.next().unwrap();
                it.fold(last, |acc, x| if is_and { and(x, acc) } else { or(x, acc) })
            }
            EK::Un(UnOp::Not, a) => not(self.cond(a)),
            _ => {
                let v = self.expr(e, None);
                self.truth(v, e.span)
            }
        }
    }

    pub fn truth(&mut self, v: Val, sp: Span) -> E {
        let nz = |e: E| E::CmpI(Cc::Ne, bx(e), bx(E::I(0)));
        match self.c.r(&v.t) {
            Ty::Bool => v.e,
            Ty::Int => match v.e {
                E::I(i) => E::I((i != 0) as i64),
                e => nz(e),
            },
            Ty::Float | Ty::Num => E::CmpF(Cc::Ne, bx(v.e), bx(E::F(0.0))),
            Ty::Str => nz(E::Load(bx(v.e), 8, Rep::I)),
            Ty::List(..) => nz(E::ListLen(bx(v.e))),
            Ty::Dict(..) | Ty::Set(..) => nz(E::Load(bx(v.e), 24, Rep::I)),
            Ty::None => E::Block(vec![St::Do(v.e)], bx(E::I(0))),
            Ty::Tuple(t) => E::Block(vec![St::Do(v.e)], bx(E::I(!t.is_empty() as i64))),
            Ty::Fn(_) | Ty::File => E::I(1),
            Ty::Class(c) => {
                if self.cs.method(c, "__bool__").is_some() {
                    return self.method(v, "__bool__", vec![], vec![], sp, 1).e;
                }
                if self.cs.method(c, "__len__").is_some() {
                    return nz(self.method(v, "__len__", vec![], vec![], sp, 1).e);
                }
                if self.has_truth(c) {
                    self.unsup(sp, "only some subclasses define `__bool__`");
                }
                E::Block(vec![St::Do(v.e)], bx(E::I(1)))
            }
            Ty::Union(u) => {
                if u.iter().all(|t| matches!(t, Ty::None | Ty::Fn(_) | Ty::File) || matches!(t, Ty::Class(c) if !self.has_truth(*c))) {
                    return nz(v.e);
                }
                if u.iter().any(|t| matches!(t, Ty::Class(c) if self.has_truth(*c))) {
                    self.unsup(sp, "it tests a mixed value that defines `__bool__`");
                }
                rt("dyn_truth", vec![v.e])
            }
            Ty::Any => rt("dyn_truth", vec![v.e]),
            Ty::Var(_) | Ty::Bot => E::Block(vec![St::Do(v.e)], bx(E::BinI(IOp::And, bx(E::I(1)), bx(E::I(1))))),
        }
    }

    pub fn expr(&mut self, e: &Expr, want: Option<&Ty>) -> Val {
        self.depth += 1;
        let mut v = self.expr0(e, want);
        self.depth -= 1;
        if self.c.closed && !self.c.known(&v.t) && !matches!(e.k, EK::Name(..)) {
            // No such value can exist, so this is never reached. If it is, start over exactly.
            v.e = E::Block(vec![St::Deopt], bx(E::Null));
        }
        v
    }

    fn expr0(&mut self, e: &Expr, want: Option<&Ty>) -> Val {
        let addr = e as *const Expr as usize;
        let sp = e.span;
        match &e.k {
            EK::Int(i) => val(E::I(*i), Ty::Int),
            EK::BigInt(_) => {
                self.unsup(sp, "it uses an integer bigger than 64 bits");
                val(E::I(0), Ty::Int)
            }
            EK::Bytes(_) => {
                self.unsup(sp, "it uses bytes");
                val(E::Null, Ty::Any)
            }
            EK::Yield(x) => {
                self.unsup(sp, "it uses a generator");
                let v = match x {
                    Some(x) => self.expr(x, None),
                    None => val(E::Null, Ty::None),
                };
                if let Some(el) = self.fx.gen.clone() {
                    self.flow(&v.t, &el, sp);
                }
                val(E::Null, Ty::Any)
            }
            EK::YieldFrom(x) => {
                self.unsup(sp, "it uses a generator");
                let mut st = vec![];
                let it = self.iter(x, &mut st);
                let v = self.item_val(it.item, &mut st);
                if let Some(el) = self.fx.gen.clone() {
                    self.flow(&v.t, &el, sp);
                }
                val(E::Null, Ty::Any)
            }
            EK::Float(f) => val(E::F(*f), Ty::Float),
            EK::Str(s) => val(E::S(s.clone()), Ty::Str),
            EK::Bool(b) => val(E::I(*b as i64), Ty::Bool),
            EK::None | EK::Ellipsis => val(E::Null, Ty::None),
            EK::FStr(ps) => {
                let e = self.fstr(ps, sp);
                val(e, Ty::Str)
            }
            EK::Name(n, r) => self.name(n, r.get(), sp, addr, want),
            EK::Bin(op, a, b) => {
                let x = self.expr(a, want.filter(|_| *op == Op::Add));
                let y = self.expr(b, None);
                self.bin(*op, x, y, sp, addr)
            }
            EK::Un(op, a) => match op {
                UnOp::Not => {
                    let c = self.cond(a);
                    val(not(c), Ty::Bool)
                }
                _ => {
                    let v = self.expr(a, None);
                    self.unary(*op, v, sp, addr)
                }
            },
            EK::And(v) | EK::Or(v) => {
                let is_and = matches!(e.k, EK::And(_));
                let keep = self.fx.env.narrow.clone();
                let mut vs = vec![];
                for (i, x) in v.iter().enumerate() {
                    let y = self.expr(x, want);
                    vs.push(y);
                    if i + 1 < v.len() {
                        self.assume(x, is_and);
                    }
                }
                self.fx.env.narrow = keep;
                if vs.iter().all(|v| self.c.r(&v.t) == Ty::Bool) {
                    let mut it = vs.into_iter().rev().map(|v| v.e);
                    let last = it.next().unwrap();
                    let e = it.fold(last, |acc, x| if is_and { and(x, acc) } else { or(x, acc) });
                    return val(e, Ty::Bool);
                }
                let t = self.site(addr, 0);
                let n = vs.len();
                // `x or default`: x itself only survives when it is true, so it is never None.
                for (i, x) in vs.iter().enumerate() {
                    let xt = self.c.r(&x.t);
                    let xt = if !is_and && i + 1 < n { self.c.without(&xt, |t| *t == Ty::None) } else { xt };
                    if !is_and && i + 1 < n && xt == Ty::None {
                        continue;
                    }
                    self.flow(&xt, &t, sp);
                }
                let r = self.c.r(&t);
                let nf = (r == Ty::Num).then(|| self.local(Rep::I));
                let mut acc: Option<E> = None;
                for (i, x) in vs.into_iter().enumerate().rev() {
                    let mut st = vec![];
                    let h = self.hold(x, &mut st);
                    let c = self.truth(h.clone(), sp);
                    let mut w = h.clone();
                    let ht = self.c.r(&h.t);
                    if !is_and && i + 1 < n && self.c.has_none(&ht) && ht != Ty::None {
                        let nt = self.c.without(&ht, |t| *t == Ty::None);
                        w = self.unwrap(h.e, &nt, false);
                    }
                    let mut me = vec![];
                    if let Some(f) = nf {
                        me.push(St::Let(f, self.numness(&w)));
                    }
                    let mine = if ht == Ty::None && !is_and && i + 1 < n { E::Null } else { self.conv(w, &r, sp) };
                    let mine = block(me, mine);
                    acc = Some(match acc {
                        None => block(st, mine),
                        Some(rest) => {
                            let e = if ht == Ty::None && !is_and {
                                rest
                            } else if is_and {
                                E::If(bx(c), bx(rest), bx(mine))
                            } else {
                                E::If(bx(c), bx(mine), bx(rest))
                            };
                            block(st, e)
                        }
                    });
                }
                Val { e: acc.unwrap(), t: r, n: nf.map(|f| bx(E::L(f))) }
            }
            EK::Cmp(a, v) => {
                if v.len() == 1 {
                    let e = self.cmp1(a, v[0].0, &v[0].1, sp);
                    return val(e, Ty::Bool);
                }
                let mut st = vec![];
                let x = self.expr(a, None);
                let mut x = self.freeze(x, &mut st);
                let mut parts = vec![];
                for (i, (op, b)) in v.iter().enumerate() {
                    let mut s2 = vec![];
                    let y = self.expr(b, None);
                    let y = if i + 1 < v.len() { self.freeze(y, &mut s2) } else { y };
                    let c = self.compare(*op, x, y.clone(), sp);
                    parts.push(block(s2, c));
                    x = y;
                }
                let last = parts.pop().unwrap();
                let e = parts.into_iter().rev().fold(last, |acc, p| E::If(bx(p), bx(acc), bx(E::I(0))));
                val(block(st, e), Ty::Bool)
            }
            EK::Call(f, a, kw) => self.call(e, f, a, kw, want),
            EK::Attr(o, n) => self.attr(e, o, n),
            EK::Index(o, i) => self.index(e, o, i),
            EK::Slice(o, a, b, c) => self.slice(o, a, b, c, sp, addr),
            EK::List(v) => {
                let el = self.site(addr, 0);
                if let Some(Ty::List(w, _)) = want.map(|t| self.pick(t, |t| matches!(t, Ty::List(..)))) {
                    self.c.unify(&el, &w);
                }
                let lt = list(el.clone());
                self.items(v, &el, lt, sp)
            }
            EK::Tuple(v) => {
                if v.iter().any(|x| matches!(x.k, EK::Star(_))) {
                    let el = self.site(addr, 0);
                    // A fixed-size tuple spliced into another keeps its size.
                    let mut vs = vec![];
                    let mut st = vec![];
                    let mut fixed = true;
                    for x in v {
                        let (y, star) = match &x.k {
                            EK::Star(y) => (y, true),
                            _ => (&Box::new(Expr { k: EK::None, span: sp }), false),
                        };
                        if !star {
                            let w = self.expr(x, None);
                            vs.push(self.freeze(w, &mut st));
                            continue;
                        }
                        let w = self.expr(y, None);
                        let w = self.freeze(w, &mut st);
                        match self.c.r(&w.t) {
                            Ty::Tuple(ts) => {
                                for (i, t) in ts.iter().enumerate() {
                                    let r = self.rep(t);
                                    vs.push(val(E::Load(bx(w.e.clone()), 8 + 8 * i as i32, r), t.clone()));
                                }
                            }
                            Ty::Var(_) | Ty::Bot => return val(E::Null, Ty::Bot),
                            _ => fixed = false,
                        }
                    }
                    if fixed {
                        let v = self.make_tuple(vs);
                        return Val { e: block(st, v.e), ..v };
                    }
                    return self.items(v, &el, vtuple(el.clone()), sp);
                }
                let ws: Vec<Option<Ty>> = match want.map(|t| self.pick(t, |t| matches!(t, Ty::Tuple(_)))) {
                    Some(Ty::Tuple(w)) if w.len() == v.len() => w.iter().map(|t| Some(t.clone())).collect(),
                    _ => vec![None; v.len()],
                };
                let vs = v.iter().zip(&ws).map(|(x, w)| self.expr(x, w.as_ref())).collect();
                self.make_tuple(vs)
            }
            EK::Set(v) => {
                let el = self.site(addr, 0);
                if let Some(Ty::Set(w, _)) = want.map(|t| self.pick(t, |t| matches!(t, Ty::Set(..)))) {
                    self.c.unify(&el, &w);
                }
                let mut st = vec![];
                let l = self.local(Rep::P);
                let mut ks = vec![];
                for x in v {
                    if let EK::Star(_) = x.k {
                        return self.no(sp, "`*` in a set display is not compiled");
                    }
                    let k = self.expr(x, None);
                    self.key_ok(&k.t, x.span);
                    self.flow(&k.t, &el, x.span);
                    ks.push(k);
                }
                let t = set(el.clone());
                let id = self.tid(&t);
                st.push(St::Let(l, rt("dict_new", vec![E::I(id as i64)])));
                for k in ks {
                    let k = self.slot(k, &el, sp);
                    st.push(St::Do(rt("dict_set", vec![E::L(l), k, E::I(0)])));
                }
                val(block(st, E::L(l)), t)
            }
            EK::Dict(v) => {
                let (kt, vt) = (self.site(addr, 0), self.site(addr, 1));
                if let Some(Ty::Dict(a, b, _)) = want.map(|t| self.pick(t, |t| matches!(t, Ty::Dict(..)))) {
                    self.c.unify(&kt, &a);
                    self.c.unify(&vt, &b);
                }
                let t = dict(kt.clone(), vt.clone());
                let l = self.local(Rep::P);
                let mut st = vec![St::Do(E::Null)];
                for (k, x) in v {
                    match k {
                        Some(k) => {
                            let k2 = self.expr(k, None);
                            self.key_ok(&k2.t, k.span);
                            let kb = self.slot(k2, &kt, k.span);
                            let w = self.c.known(&vt).then(|| vt.clone());
                            let y = self.expr(x, w.as_ref());
                            let y = self.slot(y, &vt, x.span);
                            st.push(St::Do(rt("dict_set", vec![E::L(l), kb, y])));
                        }
                        None => {
                            let y = self.expr(x, Some(&t));
                            if self.c.known(&y.t) && !self.c.unify(&y.t, &t) {
                                self.unsup(x.span, "it merges dicts of different types");
                            }
                            st.push(St::Do(rt("dict_upd", vec![E::L(l), y.e])));
                        }
                    }
                }
                let id = self.tid(&t);
                st[0] = St::Let(l, rt("dict_new", vec![E::I(id as i64)]));
                val(block(st, E::L(l)), t)
            }
            EK::Comp(k, a, b, fs) => self.comp(*k, a, b.as_deref(), fs, want, sp, addr),
            EK::Lambda(f) => self.closure(f, want),
            EK::IfExp(c, a, b) => {
                let ce = self.cond(c);
                let keep = self.fx.env.narrow.clone();
                let t = self.site(addr, 0);
                // A condition the types already decide only has one branch.
                if let E::I(k) = ce {
                    return if k != 0 { self.expr(a, want) } else { self.expr(b, want) };
                }
                self.assume(c, true);
                let x = self.expr(a, want);
                self.fx.env.narrow = keep.clone();
                self.assume(c, false);
                let y = self.expr(b, want);
                self.fx.env.narrow = keep;
                self.pick2(ce, x, y, &t, sp)
            }
            EK::Walrus(t, v) => {
                let v = self.expr(v, None);
                let mut st = vec![];
                let v = self.freeze(v, &mut st);
                self.assign(t, v.clone(), &mut st);
                Val { e: block(st, v.e), t: v.t, n: v.n }
            }
            EK::Star(_) => self.no(sp, "`*` is not compiled here"),
        }
    }

    /// `if c then x else y` with a common type.
    pub fn pick2(&mut self, c: E, x: Val, y: Val, t: &Ty, sp: Span) -> Val {
        self.flow(&x.t, t, sp);
        self.flow(&y.t, t, sp);
        let r = self.c.r(t);
        if r == Ty::Num {
            let f = self.local(Rep::I);
            let (nx, ny) = (self.numness(&x), self.numness(&y));
            let (x, y) = (self.conv(x, &r, sp), self.conv(y, &r, sp));
            let t = self.local(Rep::F);
            let arm = |v: E, n: E| bx(block(vec![St::Let(t, v), St::Let(f, n)], E::L(t)));
            let e = E::If(bx(c), arm(x, nx), arm(y, ny));
            return Val { e, t: r, n: Some(bx(E::L(f))) };
        }
        let (x, y) = (self.conv(x, &r, sp), self.conv(y, &r, sp));
        val(E::If(bx(c), bx(x), bx(y)), r)
    }

    /// The member of a (possibly optional) type that a literal is aiming for.
    fn pick(&self, t: &Ty, f: impl Fn(&Ty) -> bool) -> Ty {
        match self.c.r(t) {
            Ty::Union(v) => v.iter().find(|t| f(t)).cloned().unwrap_or(Ty::Bot),
            t => t,
        }
    }

    fn items(&mut self, v: &[Expr], el: &Ty, lt: Ty, sp: Span) -> Val {
        let star = v.iter().any(|x| matches!(x.k, EK::Star(_)));
        if !star {
            let mut vs = vec![];
            for x in v {
                let w = self.c.known(el).then(|| el.clone());
                let y = self.expr(x, w.as_ref());
                self.flow(&y.t, el, x.span);
                vs.push(y);
            }
            let id = self.tid(&lt);
            let e = self.build_list(vs, el, id, sp);
            return val(e, lt);
        }
        let l = self.local(Rep::P);
        let me = val(E::L(l), lt.clone());
        let mut st = vec![St::Do(E::Null)];
        for x in v {
            if let EK::Star(y) = &x.k {
                self.extend(me.clone(), y, el, &mut st);
            } else {
                let y = self.expr(x, None);
                let y = self.slot(y, el, x.span);
                st.push(St::Push(E::L(l), y));
            }
        }
        let id = self.tid(&lt);
        st[0] = St::Let(l, rt("list_new", vec![E::I(id as i64), E::I(v.len() as i64)]));
        val(block(st, E::L(l)), lt)
    }

    /// Nested comprehension loops around `inner`.
    fn comp_loops(&mut self, fs: &[CompFor], hint: &mut Option<E>, inner: &mut dyn FnMut(&mut Self) -> Vec<St>) -> Vec<St> {
        let f = &fs[0];
        let mut out = vec![];
        self.fresh_boxes(&f.target, &mut out);
        let it = self.iter(&f.iter, &mut out);
        if fs.len() == 1 && f.ifs.is_empty() && it.guards.is_empty() {
            *hint = it.len.clone();
        }
        let mut body = it.head;
        // Guards of the source run before the target is bound.
        let mut tail = vec![];
        self.bind_item(&f.target, it.item, &mut tail);
        let keep = self.fx.env.narrow.clone();
        let mut conds = vec![];
        for c in &f.ifs {
            let e = self.cond(c);
            conds.push((e, vec![]));
            self.assume(c, true);
        }
        let rest = if fs.len() > 1 { self.comp_loops(&fs[1..], &mut None, inner) } else { inner(self) };
        self.fx.env.narrow = keep;
        let b = guard(tail, conds, rest);
        body = guard(body, it.guards, b);
        self.fx.nloop += 1;
        let id = self.fx.nloop;
        out.push(St::Loop(id, it.cond, body, it.step));
        out
    }
    fn fresh_boxes(&mut self, t: &Expr, out: &mut Vec<St>) {
        let mut v = vec![];
        crate::resolve::walk(t, &mut |e| {
            if let EK::Name(_, r) = &e.k {
                if let Res::Local(s) = r.get() {
                    v.push(s)
                }
            }
        });
        for s in v {
            if self.boxed_slot(s) {
                let l = self.slot_cell_local(s);
                out.push(St::Let(l, E::Obj(0, vec![E::I(0)])));
            }
        }
    }

    fn comp(&mut self, k: CompKind, a: &Expr, b: Option<&Expr>, fs: &[CompFor], want: Option<&Ty>, sp: Span, addr: usize) -> Val {
        let el = self.site(addr, 0);
        let l = self.local(Rep::P);
        let mut hint = None;
        match k {
            CompKind::List | CompKind::Gen => {
                let mut w = None;
                if let Some(Ty::List(x, _)) = want.map(|t| self.pick(t, |t| matches!(t, Ty::List(..)))) {
                    self.c.unify(&el, &x);
                    w = Some((*x).clone()).filter(|x| self.c.known(x));
                }
                let mut st = vec![St::Do(E::Null)];
                let e2 = el.clone();
                st.extend(self.comp_loops(fs, &mut hint, &mut |me| {
                    let v = me.expr(a, w.as_ref());
                    let v = me.slot(v, &e2, a.span);
                    vec![St::Push(E::L(l), v)]
                }));
                let t = Ty::List(Rc::new(el), if k == CompKind::Gen { LK::Iter } else { LK::List });
                let id = self.tid(&t);
                let n = match hint {
                    // The length was read off a local set inside the block, so only trust simple ones.
                    Some(E::ListLen(x)) if matches!(*x, E::L(_)) => {
                        // Allocation comes first; reserve after the source is known instead.
                        let at = st.iter().position(|s| matches!(s, St::Loop(..))).unwrap();
                        st.insert(at, St::Do(rt("list_reserve", vec![E::L(l), E::ListLen(x)])));
                        E::I(0)
                    }
                    _ => E::I(0),
                };
                st[0] = St::Let(l, rt("list_new", vec![E::I(id as i64), n]));
                if k == CompKind::Gen && !self.eager.contains(&addr) {
                    let m = self.m;
                    let parts = std::iter::once(a).chain(fs.iter().flat_map(|f| std::iter::once(&f.iter).chain(&f.ifs)));
                    if parts.into_iter().any(|e| self.movers.stirs(m, e)) {
                        return self.no(sp, "a generator changes things as it goes");
                    }
                    st.insert(1, St::Do(rt("lazy", vec![E::I(1)])));
                    st.push(St::Do(rt("lazy", vec![E::I(-1)])));
                }
                val(block(st, E::L(l)), t)
            }
            CompKind::Set => {
                let mut st = vec![St::Do(E::Null)];
                let e2 = el.clone();
                st.extend(self.comp_loops(fs, &mut hint, &mut |me| {
                    let v = me.expr(a, None);
                    me.key_ok(&v.t, a.span);
                    let v = me.slot(v, &e2, a.span);
                    vec![St::Do(rt("dict_set", vec![E::L(l), v, E::I(0)]))]
                }));
                let t = set(el);
                let id = self.tid(&t);
                st[0] = St::Let(l, rt("dict_new", vec![E::I(id as i64)]));
                val(block(st, E::L(l)), t)
            }
            CompKind::Dict => {
                let vt = self.site(addr, 1);
                if let Some(Ty::Dict(x, y, _)) = want.map(|t| self.pick(t, |t| matches!(t, Ty::Dict(..)))) {
                    self.c.unify(&el, &x);
                    self.c.unify(&vt, &y);
                }
                let b = b.unwrap();
                let mut st = vec![St::Do(E::Null)];
                let (e2, v2) = (el.clone(), vt.clone());
                st.extend(self.comp_loops(fs, &mut hint, &mut |me| {
                    let k = me.expr(a, None);
                    me.key_ok(&k.t, a.span);
                    let k = me.slot(k, &e2, a.span);
                    let w = me.c.known(&v2).then(|| v2.clone());
                    let v = me.expr(b, w.as_ref());
                    let v = me.slot(v, &v2, b.span);
                    vec![St::Do(rt("dict_set", vec![E::L(l), k, v]))]
                }));
                let t = dict(el, vt);
                let id = self.tid(&t);
                st[0] = St::Let(l, rt("dict_new", vec![E::I(id as i64)]));
                let _ = sp;
                val(block(st, E::L(l)), t)
            }
        }
    }

    // ------------------------------------------------------------ names and attributes

    fn name(&mut self, n: &Rc<str>, r: Res, sp: Span, addr: usize, want: Option<&Ty>) -> Val {
        match r {
            Res::Local(s) => self.read_slot(s, n, sp),
            Res::Global(g) if self.local_global(g) => self.read_slot(self.nslots() + g, n, sp),
            Res::Global(g) => {
                let t = self.c.r(&self.globals[g as usize].clone());
                let key = format!("G{g}");
                if let (Some(nt), true) = (self.fx.env.narrow.get(&key).cloned(), matches!(t, Ty::Union(_) | Ty::Any)) {
                    return self.unwrap(E::G(g), &nt, true);
                }
                val(E::G(g), t)
            }
            Res::Free(k) => {
                let t = self.insts[self.fx.inst].caps.get(k as usize).cloned().unwrap_or(Ty::Bot);
                let env = E::L(self.fx.envl.unwrap());
                let key = format!("F{k}");
                if self.free_boxed(k) {
                    let b = E::Load(bx(env), 16 + 8 * k as i32, Rep::P);
                    self.boxed_load(b, 8, &t, &key)
                } else {
                    self.boxed_load(env, 16 + 8 * k as i32, &t, &key)
                }
            }
            Res::Func(_) | Res::Class(_) | Res::Builtin(_) => {
                if let Res::Builtin(i) = r {
                    let b = self.m.builtins[i as usize].clone();
                    if let Some(v) = self.constant(&b) {
                        return v;
                    }
                }
                let c = match r {
                    Res::Func(i) => Callee::Func(i),
                    Res::Class(i) => Callee::Class(i),
                    Res::Builtin(i) => Callee::Builtin(self.m.builtins[i as usize].clone()),
                    _ => unreachable!(),
                };
                self.wrap(c, want, sp, addr)
            }
            // Another name from the class body this runs in.
            Res::Member(c) => {
                let own = self.cs.v[c as usize].statics.iter().filter(|s| s.0 == *n).count();
                match self.cs.static_var(c, n) {
                    Some((k, i)) if k == c && own == 1 => {
                        let (t, g) = self.statics[k as usize][i].clone();
                        let t = self.c.r(&t);
                        val(E::G(g), t)
                    }
                    _ => self.no(sp, "a class body reuses one of its own names"),
                }
            }
            _ => val(E::Null, Ty::Bot),
        }
    }

    pub fn constant(&mut self, b: &str) -> Option<Val> {
        let f = |x: f64| Some(val(E::F(x), Ty::Float));
        match b {
            "math.pi" => f(std::f64::consts::PI),
            "math.e" => f(std::f64::consts::E),
            "math.tau" => f(std::f64::consts::TAU),
            "math.inf" => f(f64::INFINITY),
            "math.nan" => f(f64::NAN),
            "sys.maxsize" => Some(val(E::I(i64::MAX), Ty::Int)),
            "__name__" => Some(val(E::S("__main__".into()), Ty::Str)),
            "sys.argv" => Some(val(rt("argv", vec![]), list(Ty::Str))),
            _ => crate::interp::string_const(b).map(|s| val(E::S(s.into()), Ty::Str)),
        }
    }

    /// Turn something callable by name into a first-class function value.
    pub fn wrap(&mut self, c: Callee, want: Option<&Ty>, sp: Span, addr: usize) -> Val {
        let arity = match want.map(|t| self.pick(t, |t| matches!(t, Ty::Fn(_)))) {
            Some(Ty::Fn(f)) => f.0.len(),
            _ => match &c {
                Callee::Func(i) => {
                    let f = &self.m.funcs[*i as usize];
                    self.flex |= f.params.iter().any(|p| p.default.is_some());
                    if f.params.iter().any(|p| p.star) {
                        return self.no(sp, "a function with `*args` is used as a value");
                    }
                    f.params.iter().filter(|p| p.default.is_none()).count()
                }
                Callee::Class(k) => match self.cs.method(*k, "__init__") {
                    Some((f, ..)) => f.params.iter().filter(|p| p.default.is_none()).count() - 1,
                    None => self.cs.v[*k as usize].init_fields.iter().filter(|f| f.default.is_none()).count(),
                },
                Callee::Builtin(b) => match &**b {
                    "max" | "min" | "pow" | "math.gcd" | "operator.add" | "operator.mul" | "operator.sub" | "math.pow" | "math.atan2" => 2,
                    _ => 1,
                },
                Callee::Bound(v, n) => match self.c.r(&v.t) {
                    Ty::Class(k) => match self.cs.method(k, n) {
                        Some((f, ..)) => f.params.iter().filter(|p| p.default.is_none()).count().saturating_sub(1),
                        None => 1,
                    },
                    _ => 1,
                },
                _ => 1,
            },
        };
        self.flex |= matches!(c, Callee::Class(_) | Callee::Builtin(_) | Callee::Bound(..) | Callee::Method(_));
        if let Callee::Class(k) = &c {
            if self.of(*k, sp) == Ty::Any {
                return self.no(sp, "");
            }
        }
        if let Callee::Func(i) = &c {
            let f = &self.m.funcs[*i as usize];
            if f.params.iter().any(|p| p.dstar) || self.exact_only(f) {
                return self.no(sp, "a function like this is used as a value");
            }
        }
        let me = self.fx.inst;
        let i = match self.wrapped(me, addr) {
            Some(i) => i,
            None => self.new_wrap(c.clone(), me, addr, arity),
        };
        let mut es = vec![];
        if let Callee::Bound(v, _) = &c {
            es.push(v.e.clone());
            self.set_wrap(i, c.clone());
        }
        if let Some(Ty::Fn(w)) = want.map(|t| self.pick(t, |t| matches!(t, Ty::Fn(_)))) {
            let ps = self.insts[i].params.clone();
            for (a, b) in w.0.iter().zip(&ps) {
                self.c.flow(a, b);
            }
        }
        self.visit(i);
        let t = self.wrap_ty(me, addr, i);
        val(E::Closure(i as u32, es), t)
    }

    fn attr(&mut self, e: &Expr, o: &Expr, n: &Rc<str>) -> Val {
        let sp = e.span;
        let addr = e as *const Expr as usize;
        match self.res(e) {
            Some(Res::Builtin(i)) => {
                let b = self.m.builtins[i as usize].clone();
                if let Some(v) = self.constant(&b) {
                    return v;
                }
                return self.wrap(Callee::Builtin(b), None, sp, addr);
            }
            Some(Res::Func(i)) => return self.wrap(Callee::Func(i), None, sp, addr),
            _ => {}
        }
        if let EK::Call(f, a, _) = &o.k {
            if &**n == "__name__" && a.len() == 1 && self.m.builtin(f) == Some("type") {
                let v = self.expr(&a[0], None);
                let id = self.tid(&v.t);
                let r = self.rep(&v.t);
                let b = if r == Rep::F { E::Bits(bx(v.e)) } else { v.e };
                return val(rt("type_name", vec![b, E::I(id as i64)]), Ty::Str);
            }
        }
        match self.res(o) {
            Some(Res::Class(c)) => {
                if self.cs.v[c as usize].opaque && &**n != "__name__" {
                    self.of(c, sp);
                    return val(E::Null, Ty::Any);
                }
                if let Some((k, i)) = self.cs.static_var(c, n) {
                    let (t, g) = self.statics[k as usize][i].clone();
                    let t = self.c.r(&t);
                    return val(E::G(g), t);
                }
                if &**n == "__name__" {
                    return val(E::S(self.cs.v[c as usize].name.clone()), Ty::Str);
                }
                if let Some((_, MKind::Static | MKind::Class, _)) = self.cs.method(c, n) {
                    return self.no(sp, "a static method is used as a value");
                }
                if self.cs.method(c, n).is_some() {
                    return self.wrap(Callee::Method(n.clone()), None, sp, addr);
                }
                if self.cs.v[c as usize].opaque || n.starts_with("__") {
                    return self.no(sp, "it looks inside a class");
                }
                let k = self.cs.v[c as usize].name.clone();
                self.err("E407", sp, format!("`{k}` has no attribute `{n}`"));
                return val(E::Null, Ty::Bot);
            }
            Some(Res::Builtin(i)) => {
                let b = self.m.builtins[i as usize].clone();
                if &**n == "__name__" {
                    return val(E::S(b), Ty::Str);
                }
                if matches!(&*b, "str" | "int" | "list" | "dict" | "set" | "float") {
                    return self.wrap(Callee::Method(n.clone()), None, sp, addr);
                }
            }
            _ => {}
        }
        let key = self.path(e);
        // `cls.unit` inside a class method
        let v = self.expr(o, None);
        self.field(v, o, n, key, sp, addr)
    }

    fn field(&mut self, v: Val, o: &Expr, n: &Rc<str>, key: Option<String>, sp: Span, addr: usize) -> Val {
        match self.c.r(&v.t) {
            Ty::Class(c) => {
                if let Some(i) = self.cs.field(c, n) {
                    let t = self.fields[c as usize][i].clone();
                    return self.boxed_load(v.e, 8 + 8 * i as i32, &t, &key.unwrap_or_default());
                }
                if let Some((k, i)) = self.cs.static_var(c, n) {
                    let kinds = self.descend(c).iter().filter(|d| self.cs.static_var(**d, n) != Some((k, i))).count();
                    if kinds > 0 {
                        return self.no(sp, "a subclass overrides a class variable");
                    }
                    let (t, g) = self.statics[k as usize][i].clone();
                    let t = self.c.r(&t);
                    return val(E::G(g), t);
                }
                match self.cs.method(c, n) {
                    Some((_, MKind::Property, _)) => return self.method(v, n, vec![], vec![], sp, addr),
                    Some(_) => return self.wrap(Callee::Bound(Box::new(v), n.clone()), None, sp, addr),
                    None => {}
                }
                match &**n {
                    "__class__" | "__dict__" => return self.no(sp, "it inspects an object's class"),
                    _ => {}
                }
                let below: Vec<u32> = self.descend(c).into_iter().filter(|d| self.cs.field(*d, n).is_some()).collect();
                if !below.is_empty() {
                    return self.no(sp, "only some subclasses have this field");
                }
                let k = &self.cs.v[c as usize];
                let mut d = Diag::err("E407", sp, format!("`{}` has no attribute `{n}`", k.name));
                let names = k.fields.iter().map(|x| &**x).chain(k.methods.keys().map(|x| &**x));
                if let Some(x) = crate::resolve::closest(n, names) {
                    let at = Span { s: sp.e - n.len() as u32, e: sp.e };
                    d = d.hint(format!("did you mean `{x}`?")).edit(at, x);
                } else {
                    let have: Vec<&str> = k.fields.iter().map(|x| &**x).collect();
                    d = d.hint(format!("its fields are: {}", have.join(", ")));
                }
                self.push(d);
                val(E::Null, Ty::Bot)
            }
            Ty::Union(u) => {
                let rest: Vec<Ty> = u.iter().filter(|t| **t != Ty::None).cloned().collect();
                if rest.len() < u.len() {
                    self.maybe_none(o, n);
                }
                if rest.len() == 1 {
                    // Null faults on load, which hands over to the exact engine.
                    return self.field(val(v.e, rest[0].clone()), o, n, None, sp, addr);
                }
                if !rest.iter().all(|t| matches!(t, Ty::Class(_))) {
                    return self.no(sp, "it reads an attribute of a mixed value");
                }
                let mut st = vec![];
                let v = self.hold(v, &mut st);
                let t = self.site(addr, 0);
                let mut arms = vec![];
                for c in &rest {
                    let Ty::Class(c) = c else { unreachable!() };
                    let x = self.field(val(v.e.clone(), Ty::Class(*c)), o, n, None, sp, addr + 1);
                    self.flow(&x.t, &t, sp);
                    arms.push((self.descend(*c), x));
                }
                let r = self.c.r(&t);
                let (_, last) = arms.pop().unwrap();
                let mut acc = self.conv(last, &r, sp);
                for (cs, x) in arms.into_iter().rev() {
                    let test = class_test(&v.e, &cs);
                    let x = self.conv(x, &r, sp);
                    acc = E::If(bx(test), bx(x), bx(acc));
                }
                val(block(st, acc), r)
            }
            Ty::Var(_) | Ty::Bot => val(E::Null, Ty::Bot),
            Ty::Any => self.no(sp, "it reads an attribute of a dynamic value"),
            Ty::None => {
                self.err("E417", sp, format!("this is None, which has no `{n}`"));
                val(E::Null, Ty::Bot)
            }
            Ty::Fn(_) => {
                self.unsup(sp, "it reads an attribute of a function");
                val(E::Null, if matches!(&**n, "__name__" | "__qualname__" | "__module__") { Ty::Str } else { Ty::Any })
            }
            _ => self.wrap(Callee::Bound(Box::new(v), n.clone()), None, sp, addr),
        }
    }

    // ------------------------------------------------------------ indexing

    fn index(&mut self, e: &Expr, o: &Expr, i: &Expr) -> Val {
        let sp = e.span;
        if let Some(Res::Class(_)) = self.res(o) {
            return self.no(sp, "it looks up an enum member by name");
        }
        let v = self.expr(o, None);
        self.index_val(v, i, sp, e as *const Expr as usize)
    }
    fn index_val(&mut self, v: Val, i: &Expr, sp: Span, addr: usize) -> Val {
        match self.c.r(&v.t) {
            Ty::List(el, _) => {
                let ix = self.expr(i, None);
                let nn = self.is_nonneg(&ix.e);
                let ix = self.index_int(ix, i.span);
                let r = self.rep(&el);
                let t = self.c.r(&el);
                val(E::ListGet(bx(v.e), bx(ix), r, nn), t)
            }
            Ty::Str => {
                let ix = self.expr(i, None);
                let ix = self.index_int(ix, i.span);
                val(rt("str_at", vec![v.e, ix]), Ty::Str)
            }
            Ty::Dict(k, dv, _) => {
                let kv = self.expr(i, Some(&k));
                if self.c.known(&kv.t) && self.c.known(&k) && self.c.fits(&kv.t, &k) == Fit::No {
                    let (a, b) = (self.show(&kv.t), self.show(&k));
                    self.err("E418", i.span, format!("this dict's keys are {b}, not {a}"));
                    return val(E::Null, Ty::Bot);
                }
                self.key_ok(&kv.t, i.span);
                let kb = self.slot(kv, &k, i.span);
                let t = self.c.r(&dv);
                val(self.from_bits(rt("dict_at", vec![v.e, kb]), &dv), t)
            }
            Ty::Tuple(ts) => {
                let ix = self.expr(i, None);
                if let E::I(k) = ix.e {
                    let n = ts.len() as i64;
                    let j = if k < 0 { k + n } else { k };
                    if j < 0 || j >= n {
                        self.err("E419", sp, format!("index {k} is outside a tuple of {n}"));
                        return val(E::Null, Ty::Bot);
                    }
                    let t = self.c.r(&ts[j as usize]);
                    let r = self.rep(&t);
                    return val(E::Load(bx(v.e), 8 + 8 * j as i32, r), t);
                }
                let el = self.site(addr, 0);
                for t in ts.iter() {
                    self.flow(t, &el, sp);
                }
                let l = self.conv(v, &vtuple(el.clone()), sp);
                let ix = self.index_int(ix, i.span);
                let r = self.rep(&el);
                let t = self.c.r(&el);
                val(E::ListGet(bx(l), bx(ix), r, false), t)
            }
            Ty::Class(c) if self.cs.v[c as usize].named_tuple => {
                let v = self.fields_tuple(v, c);
                self.index_val(v, i, sp, addr)
            }
            Ty::Class(_) => {
                let ix = self.expr(i, None);
                self.method(v, "__getitem__", vec![ix], vec![], sp, addr)
            }
            Ty::Any => {
                let ix = self.expr(i, None);
                let ix = self.conv(ix, &Ty::Any, sp);
                val(rt("dyn_index", vec![v.e, ix]), Ty::Any)
            }
            Ty::Union(u) => {
                let rest: Vec<Ty> = u.iter().filter(|t| **t != Ty::None).cloned().collect();
                if rest.len() == 1 && rest.len() < u.len() {
                    self.push(Diag::warn("W401", sp, "this may be None, which cannot be indexed").hint("check for None first"));
                    let e = self.unwrap(v.e, &rest[0], false).e;
                    return self.index_val(val(e, rest[0].clone()), i, sp, addr);
                }
                let ix = self.expr(i, None);
                let ix = self.conv(ix, &Ty::Any, sp);
                if rest.iter().all(|t| self.dyn_ok(t)) {
                    return val(rt("dyn_index", vec![v.e, ix]), Ty::Any);
                }
                self.no(sp, "it indexes a mixed value")
            }
            Ty::Var(_) | Ty::Bot => {
                self.expr(i, None);
                val(E::Null, Ty::Bot)
            }
            t => {
                self.expr(i, None);
                let t = self.show(&t);
                self.err("E420", sp, format!("{t} cannot be indexed"));
                val(E::Null, Ty::Bot)
            }
        }
    }
    /// Types whose contents the dynamic runtime helpers can box up.
    fn dyn_ok(&self, t: &Ty) -> bool {
        match self.c.r(t) {
            Ty::List(..) | Ty::Dict(..) | Ty::Str | Ty::Tuple(_) => true,
            _ => false,
        }
    }

    fn slice(&mut self, o: &Expr, a: &Option<Box<Expr>>, b: &Option<Box<Expr>>, c: &Option<Box<Expr>>, sp: Span, addr: usize) -> Val {
        let v = self.expr(o, None);
        let (x, y) = (self.bound(a), self.bound(b));
        let z = match self.bound(c) {
            E::I(i64::MIN) => E::I(1),
            e => e,
        };
        let v = match self.c.r(&v.t) {
            Ty::Union(u) if u.len() == 2 && u.contains(&Ty::None) => {
                let t = self.c.without(&v.t, |t| *t == Ty::None);
                self.push(Diag::warn("W401", sp, "this may be None, which cannot be sliced").hint("check for None first"));
                val(self.conv(v, &t, sp), t)
            }
            _ => v,
        };
        match self.c.r(&v.t) {
            Ty::Str => val(rt("str_slice", vec![v.e, x, y, z]), Ty::Str),
            t @ Ty::List(..) => {
                let t = if let Ty::List(e, LK::Iter) = t { Ty::List(e, LK::List) } else { t };
                if let Ty::List(_, LK::Deque) = t {
                    self.err("E420", sp, "a deque cannot be sliced");
                }
                val(rt("list_slice", vec![v.e, x, y, z]), t)
            }
            Ty::Tuple(ts) => {
                if let (E::I(a), E::I(b), E::I(c)) = (&x, &y, &z) {
                    let f = |x: i64| (x != i64::MIN).then_some(x);
                    if *c != 0 {
                        let (s, st, n) = crate::num::slice_ix(ts.len() as i64, f(*a), f(*b), *c);
                        let mut out = vec![];
                        let v = self.hold(v, &mut out);
                        let vs = (0..n)
                            .map(|i| {
                                let j = (s + i * st) as usize;
                                val(E::Load(bx(v.e.clone()), 8 + 8 * j as i32, self.rep(&ts[j])), ts[j].clone())
                            })
                            .collect();
                        let t = self.make_tuple(vs);
                        return Val { e: block(out, t.e), ..t };
                    }
                }
                let el = self.site(addr, 0);
                for t in ts.iter() {
                    self.flow(t, &el, sp);
                }
                let t = vtuple(el);
                let l = self.conv(v, &t, sp);
                val(rt("list_slice", vec![l, x, y, z]), t)
            }
            Ty::Var(_) | Ty::Bot => val(E::Null, Ty::Bot),
            Ty::Any | Ty::Union(_) => self.no(sp, "it slices a mixed value"),
            t => {
                let t = self.show(&t);
                self.err("E420", sp, format!("{t} cannot be sliced"));
                val(E::Null, Ty::Bot)
            }
        }
    }

    // ------------------------------------------------------------ operators

    fn unary(&mut self, op: UnOp, v: Val, sp: Span, addr: usize) -> Val {
        match (op, self.c.r(&v.t)) {
            (UnOp::Neg, Ty::Int | Ty::Bool) => match v.e {
                E::I(i) => val(E::I(i.wrapping_neg()), Ty::Int),
                e => val(E::NegI(bx(e)), Ty::Int),
            },
            (UnOp::Neg, t @ (Ty::Float | Ty::Num)) => match v.e {
                E::F(f) => val(E::F(-f), Ty::Float),
                e if t == Ty::Num => {
                    // -0 differs from -0.0
                    let n = v.n.clone();
                    Val { e: E::NegF(bx(e)), t, n }
                }
                e => val(E::NegF(bx(e)), t),
            },
            (UnOp::Pos, Ty::Int | Ty::Bool) => val(v.e, Ty::Int),
            (UnOp::Pos, Ty::Float | Ty::Num) => v,
            (UnOp::Inv, Ty::Int | Ty::Bool) => val(E::BinI(IOp::Xor, bx(v.e), bx(E::I(-1))), Ty::Int),
            (UnOp::Neg, Ty::Class(_)) => self.method(v, "__neg__", vec![], vec![], sp, addr),
            (_, Ty::Var(_) | Ty::Bot) => val(E::Null, Ty::Bot),
            (UnOp::Neg, Ty::Any | Ty::Union(_)) => {
                let v = self.conv(v, &Ty::Any, sp);
                val(rt("dyn_bin", vec![E::I(Op::Sub as i64), rt("box_int", vec![E::I(0)]), v]), Ty::Any)
            }
            (_, t) => {
                let t = self.show(&t);
                self.err("E421", sp, format!("cannot negate {t}"));
                val(E::Null, Ty::Bot)
            }
        }
    }

    pub fn bin(&mut self, op: Op, a: Val, b: Val, sp: Span, addr: usize) -> Val {
        use Ty::*;
        let (x, y) = (self.c.r(&a.t), self.c.r(&b.t));
        if matches!(x, Var(_) | Bot) || matches!(y, Var(_) | Bot) {
            // Guess from the side we know, so recursion can get going.
            return val(E::Null, Bot);
        }
        let num = |t: &Ty| matches!(t, Int | Bool | Float | Num);
        if num(&x) && num(&y) {
            return self.arith(op, a, b, sp);
        }
        match (op, &x, &y) {
            (Op::Add, Str, Str) => {
                let mut v = vec![];
                for e in [a.e, b.e] {
                    match e {
                        E::Cat(w) => v.extend(w),
                        e => v.push(e),
                    }
                }
                return val(E::Cat(v), Str);
            }
            (Op::Mul, Str, Int | Bool) => return val(rt("str_mul", vec![a.e, b.e]), Str),
            (Op::Mul, Int | Bool, Str) => return val(rt("str_mul", vec![b.e, a.e]), Str),
            (Op::Mod, Str, _) => return self.percent(a, b, sp),
            (Op::Add, List(p, k), List(q, l)) if k == l => {
                if self.c.eqv(p, q) || self.c.unify(p, q) {
                    return val(rt("list_cat", vec![a.e, b.e]), x.clone());
                }
                let el = self.site(addr, 0);
                self.flow(p, &el, sp);
                self.flow(q, &el, sp);
                let mut st = vec![];
                let b = self.hold(b, &mut st);
                let i = self.iter_val(a, sp, addr, &mut st);
                let l = self.collect(i, &el, sp, &mut st);
                let i = self.iter_val(b, sp, addr, &mut st);
                self.fill(l.clone(), i, &el, sp, &mut st);
                return val(block(st, l.e), Ty::List(Rc::new(el), *k));
            }
            (Op::Mul, List(..), Int | Bool) => return val(rt("list_mul", vec![a.e, b.e]), x.clone()),
            (Op::Mul, Int | Bool, List(..)) => return val(rt("list_mul", vec![b.e, a.e]), y.clone()),
            (Op::Add, Tuple(p), Tuple(q)) => {
                let mut st = vec![];
                let (a, b) = (self.hold(a, &mut st), self.hold(b, &mut st));
                let mut vs = vec![];
                for (v, ts) in [(&a, p), (&b, q)] {
                    for (i, t) in ts.iter().enumerate() {
                        vs.push(val(E::Load(bx(v.e.clone()), 8 + 8 * i as i32, self.rep(t)), t.clone()));
                    }
                }
                let t = self.make_tuple(vs);
                return Val { e: block(st, t.e), ..t };
            }
            (Op::Add, List(_, LK::Tuple), Tuple(ts)) | (Op::Add, Tuple(ts), List(_, LK::Tuple)) => {
                let el = self.site(addr, 0);
                let l = if let List(e, _) = &x { e.clone() } else if let List(e, _) = &y { e.clone() } else { unreachable!() };
                self.flow(&l, &el, sp);
                ts.iter().for_each(|t| {
                    self.flow(t, &el, sp);
                });
                let t = vtuple(el);
                let (a, b) = (self.conv(a, &t, sp), self.conv(b, &t, sp));
                return val(rt("list_cat", vec![a, b]), t);
            }
            (Op::Mul, Tuple(ts), Int) => {
                let el = self.site(addr, 0);
                ts.iter().for_each(|t| {
                    self.flow(t, &el, sp);
                });
                let t = vtuple(el);
                let a = self.conv(a, &t, sp);
                return val(rt("list_mul", vec![a, b.e]), t);
            }
            (Op::BitOr | Op::BitAnd | Op::Sub | Op::BitXor, Set(p, k), Set(q, _)) => {
                if self.c.unify(p, q) {
                    return val(rt("set_op", vec![E::I(op as i64), a.e, b.e]), Ty::Set(p.clone(), *k));
                }
                return self.no(sp, "it combines sets of different types");
            }
            // `a.keys() & b.keys()`
            (Op::BitAnd | Op::BitOr | Op::Sub | Op::BitXor, List(p, LK::Iter), List(..) | Set(..) | Dict(..)) | (Op::BitAnd | Op::BitOr | Op::Sub | Op::BitXor, Set(p, _), List(_, LK::Iter)) => {
                self.unsup(sp, "it combines dict views like sets");
                return val(E::Null, Set(p.clone(), false));
            }
            (Op::BitOr, Dict(p, q, k), Dict(r, s, l)) if (*k, *l) != (DKind::Counter, DKind::Counter) => {
                if self.c.unify(p, r) && self.c.unify(q, s) {
                    let l = self.local(Rep::P);
                    let st = vec![St::Let(l, rt("dict_copy", vec![a.e])), St::Do(rt("dict_upd", vec![E::L(l), b.e]))];
                    return val(block(st, E::L(l)), x.clone());
                }
                return self.no(sp, "it merges dicts of different types");
            }
            (Op::Add | Op::Sub | Op::BitAnd | Op::BitOr, Dict(p, _, DKind::Counter), Dict(q, _, DKind::Counter)) => {
                self.c.unify(p, q);
                return val(rt("counter_op", vec![E::I(op as i64), a.e, b.e]), x.clone());
            }
            _ => {}
        }
        let d = crate::interp::dunder(op);
        if let Class(c) = &x {
            if self.cs.method(*c, d).is_some() {
                return self.method(a, d, vec![b], vec![], sp, addr);
            }
        }
        if let Class(c) = &y {
            let r = format!("__r{}", &d[2..]);
            if self.cs.method(*c, &r).is_some() {
                let mut st = vec![];
                let a = self.hold(a, &mut st);
                let v = self.method(b, &r, vec![a], vec![], sp, addr);
                return Val { e: block(st, v.e), ..v };
            }
        }
        let dynish = |t: &Ty| matches!(t, Any | Union(_));
        for (t, u, d) in [(&x, &y, d.to_string()), (&y, &x, format!("__r{}", &d[2..]))] {
            // `x - "1"` fails whatever `x` is, unless some class says otherwise.
            let hopeless = match t {
                Ty::None | Fn(_) => true,
                Str => !matches!(op, Op::Add | Op::Mul | Op::Mod),
                List(_, LK::List | LK::Tuple) | Tuple(_) => !matches!(op, Op::Add | Op::Mul | Op::Mod | Op::BitAnd | Op::BitOr | Op::Sub | Op::BitXor),
                _ => false,
            };
            let r = format!("__r{}", d.trim_start_matches("__r").trim_start_matches("__"));
            let own = |n: &str| self.cs.v.iter().any(|k| k.methods.contains_key(n));
            if hopeless && *u == Any && !own(&d) && !own(&r) && !own(&d.replacen("__r", "__", 1)) {
                let s = self.show(t);
                let side = if std::ptr::eq(t, &x) { "on the left" } else { "on the right" };
                self.err("E422", sp, format!("`{}` does not work with {s} {side}", op.sym()));
                return val(E::Null, Any);
            }
        }
        if dynish(&x) || dynish(&y) {
            // `x + 1` where x may be None: assume it is not, and check.
            let strip = |me: &mut Self, v: Val, t: &Ty| -> Val {
                if me.c.has_none(t) && *t != Ty::None {
                    let o = me.c.without(t, |x| *x == Ty::None);
                    if !matches!(o, Union(_)) {
                        me.push(Diag::warn("W401", sp, format!("one side of `{}` may be None", op.sym())).hint("check for None first"));
                        return me.unwrap(v.e, &o, true);
                    }
                }
                v
            };
            let (a2, b2) = (strip(self, a.clone(), &x), strip(self, b.clone(), &y));
            if a2.t != a.t || b2.t != b.t {
                return self.bin(op, a2, b2, sp, addr);
            }
            let ok = |me: &Self, t: &Ty| match t {
                Union(v) => v.iter().all(|t| matches!(t, Int | Float | Bool | Str | None)) || v.iter().all(|t| me.dyn_ok(t)),
                Any | Int | Float | Bool | Str => true,
                _ => false,
            };
            if ok(self, &x) && ok(self, &y) {
                let (p, q) = (self.conv(a, &Any, sp), self.conv(b, &Any, sp));
                // Numbers in, number out.
                let numeric = |t: &Ty| match t {
                    Union(v) => v.iter().all(|t| matches!(t, Int | Float | Bool)),
                    Int | Float | Bool => true,
                    _ => false,
                };
                let r = rt("dyn_bin", vec![E::I(op as i64), p, q]);
                if numeric(&x) && numeric(&y) {
                    return val(r, Union(Rc::new(vec![Int, Float])));
                }
                return val(r, Any);
            }
            return self.no(sp, "it does arithmetic on a mixed value");
        }
        let (p, q) = (self.show(&x), self.show(&y));
        let mut g = Diag::err("E422", sp, format!("cannot use `{}` on {p} and {q}", op.sym()));
        if op == Op::Add && (x == Str || y == Str) {
            let num = |t: &Ty| matches!(t, Int | Float);
            g = g.hint(if num(&x) || num(&y) {
                "to add numbers, turn the text into one with `int(...)` or `float(...)`; to join text, use `str(...)` or an f-string"
            } else {
                "turn the other side into text with `str(...)`, or use an f-string"
            });
        }
        self.push(g);
        val(E::Null, Bot)
    }

    pub fn arith(&mut self, op: Op, a: Val, b: Val, sp: Span) -> Val {
        use Ty::*;
        let (x, y) = (self.c.r(&a.t), self.c.r(&b.t));
        let int = |t: &Ty| matches!(t, Int | Bool);
        if int(&x) && int(&y) {
            let bools = x == Bool && y == Bool;
            if let (E::I(p), E::I(q)) = (&a.e, &b.e) {
                if let Some(v) = fold(op, *p, *q) {
                    return v;
                }
            }
            let io = match op {
                Op::Add => IOp::Add,
                Op::Sub => IOp::Sub,
                Op::Mul => IOp::Mul,
                Op::FloorDiv => IOp::Div,
                Op::Mod => IOp::Mod,
                Op::BitAnd => IOp::And,
                Op::BitOr => IOp::Or,
                Op::BitXor => IOp::Xor,
                Op::Shl => IOp::Shl,
                Op::Shr => IOp::Shr,
                Op::Div => return val(E::DivII(bx(a.e), bx(b.e)), Float),
                Op::MatMul => {
                    self.unsup(sp, "it uses `@`");
                    return val(E::Null, Any);
                }
                Op::Pow => {
                    return match b.e {
                        E::I(2) => {
                            let mut st = vec![];
                            let l = self.temp(a.e, Rep::I, &mut st);
                            val(block(st, E::BinI(IOp::Mul, bx(l.clone()), bx(l))), Int)
                        }
                        E::I(k) if k < 0 => val(rt("pow_neg", vec![a.e, E::I(k)]), Float),
                        e => val(rt("pow_int", vec![a.e, e]), Int),
                    }
                }
            };
            if matches!(io, IOp::Mod | IOp::And) {
                if let E::BinI(IOp::Mul, p, q) = a.e {
                    return val(E::MulThen(io, p, q, bx(b.e)), Int);
                }
            }
            let bit = matches!(op, Op::BitAnd | Op::BitOr | Op::BitXor);
            return val(E::BinI(io, bx(a.e), bx(b.e)), if bools && bit { Bool } else { Int });
        }
        if matches!(op, Op::BitAnd | Op::BitOr | Op::BitXor | Op::Shl | Op::Shr) {
            let (p, q) = (self.show(&x), self.show(&y));
            self.push(Diag::err("E422", sp, format!("cannot use `{}` on {p} and {q}", op.sym())));
            return val(E::Null, Bot);
        }
        // At least one side is a float (or a number that may be one).
        let sure = x == Float || y == Float;
        let mut st = vec![];
        let (a, b) = if sure { (a, b) } else { (self.hold(a, &mut st), self.hold(b, &mut st)) };
        let flag = if sure { E::I(0) } else { both(self.numness(&a), self.numness(&b)) };
        let conv = |v: Val, t: &Ty| -> E {
            match (t, v.e) {
                (Int | Bool, E::I(i)) if i.abs() <= 1 << 53 => E::F(i as f64),
                (Int | Bool, e) if sure => E::I2F(bx(e)),
                (Int | Bool, e) => E::I2N(bx(e)),
                (_, e) => e,
            }
        };
        let (p, q) = (conv(a, &x), conv(b, &y));
        let e = match op {
            Op::Add => E::BinF(FOp::Add, bx(p), bx(q)),
            Op::Sub => E::BinF(FOp::Sub, bx(p), bx(q)),
            Op::Mul => E::BinF(FOp::Mul, bx(p), bx(q)),
            Op::Div => return val(block(st, E::BinF(FOp::Div, bx(p), bx(q))), Float),
            Op::FloorDiv => rt("f_floordiv", vec![p, q]),
            Op::Mod => rt("f_mod", vec![p, q]),
            Op::Pow => match (&q, sure) {
                (E::F(k), true) if *k == 2.0 => {
                    let l = self.temp(p, Rep::F, &mut st);
                    E::BinF(FOp::Mul, bx(l.clone()), bx(l))
                }
                (E::F(k), _) if *k == 0.5 => return val(block(st, rt("f_pow", vec![p, q])), Float),
                (_, true) => rt("f_pow", vec![p, q]),
                // An int power of a maybe-int: only exact arithmetic knows.
                _ => rt("num_pow", vec![p, q, flag.clone()]),
            },
            _ => unreachable!(),
        };
        if sure {
            return val(block(st, e), Float);
        }
        Val { e: block(st, E::ChkN(bx(e))), t: Num, n: Some(bx(flag)) }
    }

    // ------------------------------------------------------------ comparison

    fn cmp1(&mut self, a: &Expr, op: CmpOp, b: &Expr, sp: Span) -> E {
        let eq = matches!(op, CmpOp::Eq | CmpOp::Is);
        if matches!(op, CmpOp::Eq | CmpOp::Ne | CmpOp::Is | CmpOp::IsNot) {
            // `type(x) == int`
            for (p, q) in [(a, b), (b, a)] {
                let EK::Call(f, args, _) = &p.k else { continue };
                if self.m.builtin(f) != Some("type") || args.len() != 1 {
                    continue;
                }
                let v = self.expr(&args[0], None);
                if let EK::Call(g, a2, _) = &q.k {
                    if self.m.builtin(g) == Some("type") && a2.len() == 1 {
                        let w = self.expr(&a2[0], None);
                        let (x, y) = (self.conv(v, &Ty::Any, sp), self.conv(w, &Ty::Any, sp));
                        let e = E::CmpI(Cc::Eq, bx(rt("dyn_tid", vec![x])), bx(rt("dyn_tid", vec![y])));
                        return if eq { e } else { not(e) };
                    }
                }
                let Some(t) = self.type_test(q) else {
                    self.unsup(sp, "it compares types in an unusual way");
                    return E::I(0);
                };
                let t: Vec<Test> = t.into_iter().map(|t| if let Test::Int = t { Test::Ty(Ty::Int) } else { t }).collect();
                if let [Test::Ty(Ty::Class(c))] = t[..] {
                    if let Ty::Class(_) = self.c.r(&v.t) {
                        let e = class_test(&v.e, &[c]);
                        return if eq { e } else { not(e) };
                    }
                }
                let e = self.instance_test(&v, &t, sp);
                return if eq { e } else { not(e) };
            }
        }
        if matches!(op, CmpOp::In | CmpOp::NotIn) {
            let neg = op == CmpOp::NotIn;
            // Membership in a short literal is a few comparisons.
            if let EK::Tuple(v) | EK::List(v) | EK::Set(v) = &b.k {
                if v.len() <= 8 && v.iter().all(|x| matches!(x.k, EK::Int(_) | EK::Str(_) | EK::None | EK::Float(_) | EK::Bool(_) | EK::Name(..) | EK::Attr(..))) {
                    let mut st = vec![];
                    let x = self.expr(a, None);
                    let x = self.freeze(x, &mut st);
                    let mut e = E::I(0);
                    for y in v {
                        let y = self.expr(y, None);
                        let c = self.compare(CmpOp::Eq, x.clone(), y, sp);
                        e = or(e, c);
                    }
                    let e = block(st, e);
                    return if neg { not(e) } else { e };
                }
            }
            if let EK::Call(f, r, _) = &b.k {
                if self.m.builtin(f) == Some("range") && (1..=2).contains(&r.len()) {
                    let x = self.expr(a, None);
                    if self.c.r(&x.t) == Ty::Int {
                        let mut st = vec![];
                        let x = self.freeze(x, &mut st);
                        let mut v: Vec<E> = vec![];
                        for y in r {
                            let y = self.expr(y, None);
                            let y = self.index_int(y, sp);
                            v.push(self.temp(y, Rep::I, &mut st));
                        }
                        let hi = v.pop().unwrap();
                        let lo = v.pop().unwrap_or(E::I(0));
                        let c = and(E::CmpI(Cc::Ge, bx(x.e.clone()), bx(lo)), E::CmpI(Cc::Lt, bx(x.e), bx(hi)));
                        let e = block(st, c);
                        return if neg { not(e) } else { e };
                    }
                }
            }
        }
        // Comparing one character needs no string.
        if matches!(op, CmpOp::Eq | CmpOp::Ne) {
            for (p, q) in [(a, b), (b, a)] {
                let (EK::Index(o, i), EK::Str(s)) = (&p.k, &q.k) else { continue };
                let mut cs = s.chars();
                let (Some(c), None) = (cs.next(), cs.next()) else { continue };
                if self.peek_str(o) {
                    let o = self.expr(o, None);
                    let i = self.expr(i, None);
                    let i = self.index_int(i, sp);
                    return E::CmpI(if eq { Cc::Eq } else { Cc::Ne }, bx(E::StrCode(bx(o.e), bx(i))), bx(E::I(c as i64)));
                }
            }
        }
        let x = self.expr(a, None);
        let y = self.expr(b, None);
        self.compare(op, x, y, sp)
    }

    pub fn compare(&mut self, op: CmpOp, a: Val, b: Val, sp: Span) -> E {
        use Ty::*;
        let (x, y) = (self.c.r(&a.t), self.c.r(&b.t));
        if matches!(x, Var(_) | Bot) || matches!(y, Var(_) | Bot) {
            return E::Block(vec![St::Do(a.e), St::Do(b.e)], bx(E::BinI(IOp::And, bx(E::I(1)), bx(E::I(1)))));
        }
        let cc = match op {
            CmpOp::Eq | CmpOp::Is => Cc::Eq,
            CmpOp::Ne | CmpOp::IsNot => Cc::Ne,
            CmpOp::Lt => Cc::Lt,
            CmpOp::Le => Cc::Le,
            CmpOp::Gt => Cc::Gt,
            CmpOp::Ge => Cc::Ge,
            CmpOp::In | CmpOp::NotIn => {
                let e = self.contains(a, b, sp);
                return if op == CmpOp::In { e } else { not(e) };
            }
        };
        let neg = cc == Cc::Ne;
        let flip = |e: E| if neg { not(e) } else { e };
        let int = |t: &Ty| matches!(t, Int | Bool);
        let flt = |t: &Ty| matches!(t, Float | Num);
        let seq = |a: E, b: E, r: E| E::Block(vec![St::Do(a), St::Do(b)], bx(r));
        if matches!(op, CmpOp::Is | CmpOp::IsNot) {
            let none = |t: &Ty| *t == None;
            if none(&x) || none(&y) {
                let t = if none(&x) { &y } else { &x };
                if none(&x) && none(&y) {
                    return seq(a.e, b.e, E::I(!neg as i64)).simple();
                }
                if !matches!(t, Union(_) | Any) || !self.c.has_none(t) && *t != Any {
                    return seq(a.e, b.e, E::I(neg as i64)).simple();
                }
                return E::CmpI(cc, bx(a.e), bx(b.e));
            }
            return match (&x, &y) {
                (Bool, Bool) => E::CmpI(cc, bx(a.e), bx(b.e)),
                (Union(_) | Any, _) | (_, Union(_) | Any) => {
                    self.unsup(sp, "it uses `is` on a mixed value");
                    E::I(0)
                }
                (Class(_), Class(_)) | (List(..), List(..)) | (Dict(..), Dict(..)) | (Set(..), Set(..)) => E::CmpI(cc, bx(a.e), bx(b.e)),
                _ => {
                    self.push(Diag::warn("W403", sp, "`is` compares identity, not value").hint("use `==`"));
                    self.compare(if neg { CmpOp::Ne } else { CmpOp::Eq }, a, b, sp)
                }
            };
        }
        if int(&x) && int(&y) {
            if let (E::I(p), E::I(q)) = (&a.e, &b.e) {
                let r = match cc {
                    Cc::Eq => p == q,
                    Cc::Ne => p != q,
                    Cc::Lt => p < q,
                    Cc::Le => p <= q,
                    Cc::Gt => p > q,
                    Cc::Ge => p >= q,
                };
                return E::I(r as i64);
            }
            return E::CmpI(cc, bx(a.e), bx(b.e));
        }
        if (int(&x) || flt(&x)) && (int(&y) || flt(&y)) {
            let f = |t: &Ty, e: E| match e {
                E::I(i) if i.abs() <= 1 << 53 => E::F(i as f64),
                e if matches!(t, Int | Bool) => E::I2N(bx(e)),
                e => e,
            };
            return E::CmpF(cc, bx(f(&x, a.e)), bx(f(&y, b.e)));
        }
        let order = !matches!(cc, Cc::Eq | Cc::Ne);
        if x == Str && y == Str {
            if order {
                return E::CmpI(cc, bx(rt("str_cmp", vec![a.e, b.e])), bx(E::I(0)));
            }
            return flip(rt("str_eq", vec![a.e, b.e]));
        }
        if let (Class(c), true) = (&x, order) {
            let (m, r) = match cc {
                Cc::Lt => ("__lt__", "__gt__"),
                Cc::Le => ("__le__", "__ge__"),
                Cc::Gt => ("__gt__", "__lt__"),
                _ => ("__ge__", "__le__"),
            };
            if self.cs.method(*c, m).is_some() {
                let v = self.method(a, m, vec![b], vec![], sp, 2);
                return self.truth(v, sp);
            }
            if let Class(d) = &y {
                if self.cs.method(*d, r).is_some() {
                    let mut st = vec![];
                    let a = self.hold(a, &mut st);
                    let v = self.method(b, r, vec![a], vec![], sp, 2);
                    let t = self.truth(v, sp);
                    return block(st, t);
                }
                if self.cs.v[*c as usize].ordered && c == d {
                    let id = self.tid(&x);
                    return order_of(cc, rt("cmp", vec![a.e, b.e, E::I(id as i64)]));
                }
                // `total_ordering`
                let lt = self.cs.method(*c, "__lt__").is_some();
                let total = self.cs.v[*c as usize].decl.as_ref().is_some_and(|d| {
                    d.decorators.iter().any(|d| matches!(&d.k, EK::Name(n, _) if &**n == "total_ordering"))
                });
                if total && lt {
                    let mut st = vec![];
                    let (a, b) = (self.hold(a, &mut st), self.hold(b, &mut st));
                    let less = self.method(a.clone(), "__lt__", vec![b.clone()], vec![], sp, 2).e;
                    let same = self.compare(CmpOp::Eq, a, b, sp);
                    return block(
                        st,
                        match cc {
                            Cc::Le => or(less, same),
                            Cc::Gt => and(not(less), not(same)),
                            _ => not(less),
                        },
                    );
                }
            }
            let (p, q) = (self.show(&x), self.show(&y));
            self.push(
                Diag::err("E423", sp, format!("cannot order {p} and {q} with `{}`", op.sym()))
                    .hint(format!("add `{m}` to `{p}`, or use `@dataclass(order=True)`")),
            );
            return E::I(0);
        }
        if let (Set(..), Set(..), true) = (&x, &y, order) {
            return rt("set_cmp", vec![E::I(cc as i64), a.e, b.e]);
        }
        if let (true, Class(c)) = (!order, &x) {
            if self.descend(*c).iter().any(|c| self.cs.method(*c, "__eq__").is_some()) && self.cs.method(*c, "__eq__").is_some() {
                if matches!(y, Class(_)) {
                    let v = self.method(a, "__eq__", vec![b], vec![], sp, 3);
                    let t = self.truth(v, sp);
                    return flip(t);
                }
            }
        }
        let dynish = |t: &Ty| matches!(t, Any | Union(_));
        if dynish(&x) || dynish(&y) {
            if order {
                // `x < best` where best may be None
                for (v, t) in [(&a, &x), (&b, &y)] {
                    if self.c.has_none(t) {
                        let o = self.c.without(t, |x| *x == None);
                        if !matches!(o, Union(_)) {
                            self.push(Diag::warn("W401", sp, format!("one side of `{}` may be None", op.sym())).hint("check for None first"));
                            let w = self.unwrap(v.e.clone(), &o, true);
                            let first = std::ptr::eq(v, &a);
                            let (p, q) = if first { (w, b.clone()) } else { (a.clone(), w) };
                            return self.compare(op, p, q, sp);
                        }
                    }
                }
                let (p, q) = (self.conv(a, &Any, sp), self.conv(b, &Any, sp));
                return order_of(cc, rt("dyn_cmp", vec![p, q]));
            }
            // A value and an optional of the same type.
            let (p, q) = (self.conv(a, &Any, sp), self.conv(b, &Any, sp));
            return flip(rt("dyn_eq", vec![p, q]));
        }
        let comparable = match (&x, &y) {
            (List(_, k), List(_, l)) => k == l,
            (Tuple(_), Tuple(_)) | (Tuple(_), List(_, LK::Tuple)) | (List(_, LK::Tuple), Tuple(_)) => true,
            (Dict(..), Dict(..)) | (Set(..), Set(..)) => !order,
            (Class(_), Class(_)) | (Fn(_), Fn(_)) | (None, None) => !order,
            _ => false,
        };
        if !comparable {
            if order {
                let (p, q) = (self.show(&x), self.show(&y));
                self.push(Diag::err("E423", sp, format!("cannot order {p} and {q} with `{}`", op.sym())));
            } else if !matches!((&x, &y), (None, _) | (_, None)) {
                let (p, q) = (self.show(&x), self.show(&y));
                let said = if neg { "always different" } else { "never equal" };
                self.push(Diag::warn("W404", sp, format!("{p} and {q} are {said}")));
            }
            return seq(a.e, b.e, E::I(neg as i64)).simple();
        }
        // Same layout: compare by type. Otherwise the objects' own headers say what they hold.
        if order {
            return order_of(cc, rt("cmp_obj", vec![a.e, b.e]));
        }
        flip(rt("eq_obj", vec![a.e, b.e]))
    }

    fn contains(&mut self, x: Val, c: Val, sp: Span) -> E {
        let seq = |a: E, b: E, e: E| if crate::calls::simple(&a) && crate::calls::simple(&b) { e } else { block(vec![St::Do(a), St::Do(b)], e) };
        // The left side is worked out first.
        if !crate::calls::simple(&x.e) && !crate::calls::simple(&c.e) {
            let mut st = vec![];
            let x = self.freeze(x, &mut st);
            let e = self.contains(x, c, sp);
            return block(st, e);
        }
        match self.c.r(&c.t) {
            Ty::List(el, _) => {
                if self.c.fits(&x.t, &el) == Fit::No {
                    let (a, b) = (self.show(&x.t), self.show(&el));
                    self.push(Diag::warn("W404", sp, format!("{a} is never in a list of {b}")));
                    return seq(x.e, c.e, E::I(0));
                }
                let (xt, et) = (self.c.r(&x.t), self.c.r(&el));
                if self.rep(&xt) != self.rep(&et) || matches!(xt, Ty::Union(_)) && !matches!(et, Ty::Union(_)) {
                    if matches!((&xt, &et), (Ty::Int, Ty::Num | Ty::Union(_)) | (Ty::Float | Ty::Bool, Ty::Union(_) | Ty::Any) | (Ty::Int, Ty::Any)) {
                    } else {
                        self.unsup(sp, "it looks for a value of another type");
                        return seq(x.e, c.e, E::I(0));
                    }
                }
                let k = self.conv(x, &et, sp);
                let k = self.bits(k, &et);
                rt("list_has", vec![c.e, k])
            }
            Ty::Str => {
                if self.c.r(&x.t) != Ty::Str {
                    if self.c.known(&x.t) {
                        let t = self.show(&x.t);
                        self.err("E424", sp, format!("`in` on text needs text on the left, not {t}"));
                    }
                    return seq(x.e, c.e, E::I(0));
                }
                rt("str_has", vec![c.e, x.e])
            }
            Ty::Dict(k, ..) | Ty::Set(k, _) => {
                if self.c.known(&k) && self.c.fits(&x.t, &k) != Fit::Yes {
                    let (a, b) = (self.show(&x.t), self.show(&k));
                    if self.c.fits(&x.t, &k) == Fit::No {
                        self.push(Diag::warn("W404", sp, format!("the keys are {b}, so {a} is never found")));
                        return seq(x.e, c.e, E::I(0));
                    }
                    self.unsup(sp, "it looks up a value that may have another type");
                    return seq(x.e, c.e, E::I(0));
                }
                self.key_ok(&x.t, sp);
                let k = self.slot(x, &k, sp);
                rt("dict_has", vec![c.e, k])
            }
            Ty::Tuple(ts) => {
                let mut st = vec![];
                let (x, c) = (self.freeze(x, &mut st), self.hold(c, &mut st));
                let mut e = E::I(0);
                for (i, t) in ts.iter().enumerate() {
                    let y = val(E::Load(bx(c.e.clone()), 8 + 8 * i as i32, self.rep(t)), t.clone());
                    let r = self.compare(CmpOp::Eq, x.clone(), y, sp);
                    e = or(e, r);
                }
                block(st, e)
            }
            Ty::Class(_) => {
                let v = self.method(c, "__contains__", vec![x], vec![], sp, 4);
                self.truth(v, sp)
            }
            Ty::Any => {
                let x = self.conv(x, &Ty::Any, sp);
                rt("dyn_has", vec![c.e, x])
            }
            Ty::Union(u) => {
                let rest: Vec<Ty> = u.iter().filter(|t| **t != Ty::None).cloned().collect();
                if rest.len() == 1 {
                    self.push(Diag::warn("W401", sp, "the right side of `in` may be None").hint("check for None first"));
                    let c = self.unwrap(c.e, &rest[0], true);
                    return self.contains(x, c, sp);
                }
                self.unsup(sp, "it searches a mixed value");
                seq(x.e, c.e, E::I(0))
            }
            Ty::Var(_) | Ty::Bot => seq(x.e, c.e, E::I(0)),
            t => {
                let t = self.show(&t);
                self.err("E425", sp, format!("`in` does not work on {t}"));
                seq(x.e, c.e, E::I(0))
            }
        }
    }

    /// `isinstance(v, want)`
    pub fn instance_test(&mut self, v: &Val, want: &[Test], sp: Span) -> E {
        match self.c.r(&v.t) {
            Ty::Any | Ty::Union(_) => {
                let t = self.c.r(&v.t);
                if let Ty::Union(u) = &t {
                    if u.iter().all(|x| self.tests(x, want)) {
                        return E::I(1);
                    }
                    if !u.iter().any(|x| self.tests(x, want)) && !u.iter().any(|x| matches!(x, Ty::Class(_))) {
                        return E::I(0);
                    }
                }
                let mut e = E::I(0);
                let mut st = vec![];
                let l = self.temp(v.e.clone(), Rep::P, &mut st);
                for w in want {
                    let one = match w {
                        Test::Ty(Ty::Class(c)) => rt("is_a", vec![l.clone(), E::I(*c as i64)]),
                        Test::Ty(Ty::None) => E::CmpI(Cc::Eq, bx(l.clone()), bx(E::Null)),
                        Test::Ty(t) => {
                            let id = self.tid(t);
                            rt("dyn_is", vec![l.clone(), E::I(0), E::I(id as i64)])
                        }
                        Test::Int => rt("dyn_is", vec![l.clone(), E::I(1), E::I(0)]),
                        Test::List => rt("dyn_is", vec![l.clone(), E::I(2), E::I(0)]),
                        Test::Dict => rt("dyn_is", vec![l.clone(), E::I(3), E::I(0)]),
                        Test::Set => rt("dyn_is", vec![l.clone(), E::I(4), E::I(0)]),
                        Test::Tuple => rt("dyn_is", vec![l.clone(), E::I(5), E::I(0)]),
                    };
                    e = or(e, one);
                }
                block(st, e)
            }
            Ty::Class(c) => {
                let mut hit = vec![];
                for d in self.descend(c) {
                    if self.tests(&Ty::Class(d), want) {
                        hit.push(d)
                    }
                }
                if hit.contains(&c) {
                    return E::I(1);
                }
                if hit.is_empty() {
                    return E::I(0);
                }
                class_test(&v.e, &hit)
            }
            Ty::Num => {
                let n = self.numness(v);
                let (i, f) = (self.tests(&Ty::Int, want), self.tests(&Ty::Float, want));
                if i == f {
                    return E::I(i as i64);
                }
                let is_int = rt("num_is_int", vec![v.e.clone(), n]);
                if i { is_int } else { not(is_int) }
            }
            Ty::Var(_) | Ty::Bot => E::Block(vec![St::Do(v.e.clone())], bx(E::BinI(IOp::And, bx(E::I(1)), bx(E::I(1))))),
            t => {
                let _ = sp;
                E::I(self.tests(&t, want) as i64)
            }
        }
    }

    // ------------------------------------------------------------ text

    pub fn to_str(&mut self, v: Val, sp: Span) -> E {
        match self.c.r(&v.t) {
            Ty::Str => v.e,
            Ty::Int => match v.e {
                E::I(i) => E::S(i.to_string().into()),
                e => rt("int_str", vec![e]),
            },
            Ty::Float => rt("flt_str", vec![v.e]),
            Ty::Num => {
                let n = self.numness(&v);
                rt("num_str", vec![v.e, n])
            }
            Ty::Bool => E::If(bx(v.e), bx(E::S("True".into())), bx(E::S("False".into()))),
            Ty::None => E::Block(vec![St::Do(v.e)], bx(E::S("None".into()))),
            Ty::Class(c) if self.descend(c).len() == 1 && self.cs.method(c, "__str__").is_some() => {
                let v = self.method(v, "__str__", vec![], vec![], sp, 5);
                self.want_str(v, sp)
            }
            Ty::Var(_) | Ty::Bot => E::Block(vec![St::Do(v.e)], bx(E::S("".into()))),
            t => {
                let id = self.tid(&t);
                rt("str_of", vec![v.e, E::I(id as i64)])
            }
        }
    }
    fn want_str(&mut self, v: Val, sp: Span) -> E {
        if self.c.known(&v.t) && self.c.r(&v.t) != Ty::Str {
            self.unsup(sp, "`__str__` does not return text");
        }
        v.e
    }
    pub fn to_repr(&mut self, v: Val, sp: Span) -> E {
        match self.c.r(&v.t) {
            Ty::Int | Ty::Float | Ty::Num | Ty::Bool | Ty::None | Ty::Var(_) | Ty::Bot => self.to_str(v, sp),
            t => {
                let id = self.tid(&t);
                rt("repr_of", vec![v.e, E::I(id as i64)])
            }
        }
    }

    fn fstr(&mut self, ps: &[FPart], sp: Span) -> E {
        let mut out = vec![];
        for p in ps {
            match p {
                FPart::Lit(s) => out.push(E::S(s.clone())),
                FPart::Val(e, conv, spec, dbg) => {
                    if let Some(d) = dbg {
                        out.push(E::S(d.clone()));
                    }
                    let v = self.expr(e, None);
                    let conv = if dbg.is_some() && spec.is_none() && *conv == '\0' { 'r' } else { *conv };
                    let v = match conv {
                        'r' | 'a' => val(self.to_repr(v, sp), Ty::Str),
                        's' => val(self.to_str(v, sp), Ty::Str),
                        _ => v,
                    };
                    match spec {
                        None => {
                            let s = self.to_str(v, sp);
                            out.push(s)
                        }
                        Some(s) => {
                            let s = self.fstr(s, sp);
                            let e = self.format(v, s, e.span);
                            out.push(e)
                        }
                    }
                }
            }
        }
        match out.len() {
            0 => E::S("".into()),
            1 => out.pop().unwrap(),
            _ => E::Cat(out),
        }
    }
    fn formats(&self, t: &Ty) -> bool {
        matches!(self.c.r(t), Ty::Class(c) if self.descend(c).iter().any(|d| self.cs.method(*d, "__format__").is_some()))
    }
    pub fn format(&mut self, v: Val, spec: E, sp: Span) -> E {
        if let E::S(s) = &spec {
            if s.is_empty() {
                return self.to_str(v, sp);
            }
            if let Err(m) = crate::num::parse_spec(s) {
                if matches!(self.c.r(&v.t), Ty::Any | Ty::Union(_) | Ty::Var(_) | Ty::Bot) || self.formats(&v.t) {
                    self.unsup(sp, "a value has its own format");
                } else {
                    self.err("E426", sp, m);
                }
                return E::S("".into());
            }
        }
        match self.c.r(&v.t) {
            Ty::Int => rt("fmt_int", vec![v.e, spec]),
            Ty::Float => rt("fmt_flt", vec![v.e, spec]),
            Ty::Num => {
                let n = self.numness(&v);
                rt("fmt_num", vec![v.e, n, spec])
            }
            Ty::Str => rt("fmt_str", vec![v.e, spec]),
            Ty::Any | Ty::Union(_) => rt("fmt_dyn", vec![v.e, spec]),
            Ty::Var(_) | Ty::Bot => E::Block(vec![St::Do(v.e)], bx(E::S("".into()))),
            Ty::Bool => rt("fmt_int", vec![v.e, spec]),
            t if self.formats(&t) => {
                self.unsup(sp, "a value has its own format");
                E::S("".into())
            }
            t => {
                let t = self.show(&t);
                self.err("E427", sp, format!("{t} does not take a format like this"));
                E::S("".into())
            }
        }
    }

    /// `"%d items" % n`
    fn percent(&mut self, a: Val, b: Val, sp: Span) -> Val {
        let E::S(f) = &a.e else { return self.no(sp, "the text before `%` is computed") };
        let f = f.clone();
        let mut st = vec![];
        let b = self.freeze(b, &mut st);
        let args: Vec<Val> = match self.c.r(&b.t) {
            Ty::Tuple(ts) => {
                ts.iter().enumerate().map(|(i, t)| val(E::Load(bx(b.e.clone()), 8 + 8 * i as i32, self.rep(t)), t.clone())).collect()
            }
            _ => vec![b],
        };
        let mut args = args.into_iter();
        let mut out = vec![];
        let mut lit = String::new();
        let mut c = f.chars().peekable();
        while let Some(x) = c.next() {
            if x != '%' {
                lit.push(x);
                continue;
            }
            if c.peek() == Some(&'%') {
                c.next();
                lit.push('%');
                continue;
            }
            let (mut left, mut zero, mut plus) = (false, false, false);
            while let Some(k) = c.peek().copied().filter(|k| matches!(k, '-' | '0' | '+')) {
                match k {
                    '-' => left = true,
                    '0' => zero = true,
                    _ => plus = true,
                }
                c.next();
            }
            let mut rest = String::new();
            while let Some(k) = c.peek().copied().filter(|k| k.is_ascii_digit() || *k == '.') {
                rest.push(k);
                c.next();
            }
            let k = c.next().unwrap_or('?');
            let Some(v) = args.next() else {
                self.err("E428", sp, "not enough values for this format");
                break;
            };
            if !lit.is_empty() {
                out.push(E::S(std::mem::take(&mut lit).into()));
            }
            let t = self.c.r(&v.t);
            let sign = if plus { "+" } else { "" };
            let align = if left { "<" } else { ">" };
            let e = match k {
                's' | 'r' => {
                    let s = if k == 's' { self.to_str(v, sp) } else { self.to_repr(v, sp) };
                    if rest.is_empty() { s } else { rt("fmt_str", vec![s, E::S(format!("{align}{rest}").into())]) }
                }
                'd' | 'i' if matches!(t, Ty::Int | Ty::Bool) => {
                    let z = if zero && !left { "0" } else { "" };
                    let al = if z.is_empty() { align } else { "" };
                    rt("fmt_int", vec![v.e, E::S(format!("{al}{sign}{z}{rest}d").into())])
                }
                'd' | 'i' if t == Ty::Float => {
                    let z = if zero && !left { "0" } else { "" };
                    let al = if z.is_empty() { align } else { "" };
                    rt("fmt_int", vec![rt("flt_int", vec![v.e]), E::S(format!("{al}{sign}{z}{rest}d").into())])
                }
                'x' | 'X' | 'o' if t == Ty::Int => {
                    let z = if zero && !left { "0" } else { "" };
                    let al = if z.is_empty() { align } else { "" };
                    rt("fmt_int", vec![v.e, E::S(format!("{al}{sign}{z}{rest}{k}").into())])
                }
                'f' | 'e' | 'g' | 'F' | 'E' | 'G' if matches!(t, Ty::Int | Ty::Bool | Ty::Float | Ty::Num) => {
                    let z = if zero && !left { "0" } else { "" };
                    let al = if z.is_empty() { align } else { "" };
                    let x = if matches!(t, Ty::Int | Ty::Bool) { E::I2F(bx(v.e)) } else { v.e };
                    rt("fmt_flt", vec![x, E::S(format!("{al}{sign}{z}{rest}{k}").into())])
                }
                'c' if t == Ty::Str => v.e,
                _ => {
                    if self.c.known(&t) {
                        self.unsup(sp, "this `%` format is not compiled");
                    }
                    E::S("".into())
                }
            };
            out.push(e);
        }
        if args.next().is_some() {
            self.err("E428", sp, "more values than places in this format");
        }
        if !lit.is_empty() || out.is_empty() {
            out.push(E::S(lit.into()));
        }
        let e = if out.len() == 1 { out.pop().unwrap() } else { E::Cat(out) };
        val(block(st, e), Ty::Str)
    }
}

fn fold(op: Op, p: i64, q: i64) -> Option<Val> {
    let v = match op {
        Op::Add => p.checked_add(q),
        Op::Sub => p.checked_sub(q),
        Op::Mul => p.checked_mul(q),
        Op::FloorDiv if q != 0 => crate::num::idiv(p, q),
        Op::Mod if q != 0 => Some(crate::num::imod(p, q)),
        Op::Pow if (0..64).contains(&q) => p.checked_pow(q as u32),
        Op::BitAnd => Some(p & q),
        Op::BitOr => Some(p | q),
        Op::BitXor => Some(p ^ q),
        Op::Shl if (0..63).contains(&q) => p.checked_mul(1 << q),
        Op::Shr if (0..64).contains(&q) => Some(p >> q),
        _ => None,
    };
    v.map(|v| val(E::I(v), Ty::Int))
}
/// Combine two int-or-float flags: a float on either side makes a float.
pub fn both(a: E, b: E) -> E {
    match (&a, &b) {
        (E::I(3), _) => b,
        (_, E::I(3)) => a,
        (E::I(0), _) | (_, E::I(0)) => E::I(0),
        _ => E::BinI(IOp::And, bx(a), bx(b)),
    }
}
pub fn not(e: E) -> E {
    match e {
        E::I(i) => E::I((i == 0) as i64),
        E::Not(e) => *e,
        E::CmpI(c, a, b) => {
            let c = match c {
                Cc::Eq => Cc::Ne,
                Cc::Ne => Cc::Eq,
                Cc::Lt => Cc::Ge,
                Cc::Le => Cc::Gt,
                Cc::Gt => Cc::Le,
                Cc::Ge => Cc::Lt,
            };
            E::CmpI(c, a, b)
        }
        E::Block(s, e) => E::Block(s, bx(not(*e))),
        e => E::Not(bx(e)),
    }
}
/// Order from a three-way result, where 2 means unordered (NaN inside).
fn order_of(cc: Cc, e: E) -> E {
    match cc {
        Cc::Lt | Cc::Le => E::CmpI(cc, bx(e), bx(E::I(0))),
        Cc::Gt => E::CmpI(Cc::Eq, bx(e), bx(E::I(1))),
        // 0 or 1
        _ => E::BinI(IOp::And, bx(E::I(1)), bx(E::BinI(IOp::Shr, bx(E::I(0b110)), bx(E::BinI(IOp::AddW, bx(e), bx(E::I(1))))))),
    }
}
/// Is this object exactly one of these classes?
pub fn class_test(e: &E, cs: &[u32]) -> E {
    let mut r = E::I(0);
    for c in cs {
        r = or(r, E::CmpI(Cc::Eq, bx(E::TypeId(bx(e.clone()))), bx(E::I((T_CLASS0 + c) as i64))));
    }
    r
}

impl E {
    /// Drop statements that only read variables or constants.
    pub fn simple(self) -> E {
        match self {
            E::Block(mut s, e) => {
                s.retain(|s| !matches!(s, St::Do(E::L(_) | E::I(_) | E::F(_) | E::S(_) | E::Null | E::G(_))));
                block(s, *e)
            }
            e => e,
        }
    }
}
