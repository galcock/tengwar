//! Calls: user functions, classes, builtins and methods of built-in types.
use crate::ast::*;
use crate::check::*;
use crate::classes::*;
use crate::exprs::{both, class_test, not};
use crate::ir::*;
use crate::ty::*;
use std::rc::Rc;

type Kw = Vec<(Rc<str>, Val)>;

pub fn then(mut a: Vec<St>, b: Vec<St>) -> Vec<St> {
    a.extend(b);
    a
}
/// Cannot fail, change anything or notice a change.
pub fn simple(e: &E) -> bool {
    match e {
        E::I(_) | E::F(_) | E::S(_) | E::Null | E::L(_) => true,
        E::Rt("list_new" | "dict_new", _) => true,
        E::Obj(_, v) => v.iter().all(simple),
        _ => false,
    }
}
/// Where an annotation is used by one particular call.
fn spot(a: &Expr, sp: Span) -> usize {
    (a as *const Expr as usize) ^ (sp.s as usize + 1).wrapping_mul(0x9E37_79B9_7F4A_7C15_u64 as usize) | 1 << (usize::BITS - 1)
}
pub const STR_MAP: &[&str] = &["upper", "lower", "casefold", "capitalize", "title", "swapcase"];
pub const STR_TEST: &[&str] = &[
    "isalpha", "isdigit", "isalnum", "isspace", "isupper", "islower", "isnumeric", "isdecimal", "isidentifier", "istitle", "isascii",
    "isprintable",
];
pub const MATH1: &[&str] = &[
    "sqrt", "floor", "ceil", "trunc", "sin", "cos", "tan", "asin", "acos", "atan", "sinh", "cosh", "tanh", "exp", "log", "log2", "log10",
    "fabs", "isnan", "isinf", "isfinite",
];
pub const MATH2: &[&str] = &["atan2", "pow", "fmod", "hypot", "copysign", "log"];

impl<'a> Ck<'a> {
    /// What a callable expression means.
    pub fn callee(&mut self, f: &Expr, arity: usize, out: &mut Vec<St>) -> Callee {
        match self.res(f) {
            Some(Res::Func(i)) => return Callee::Func(i),
            Some(Res::Class(c)) => return Callee::Class(c),
            Some(Res::Builtin(i)) => return Callee::Builtin(self.m.builtins[i as usize].clone()),
            Some(r) => {
                if let Some((p, g)) = self.known_def(r) {
                    let v = self.expr(f, None);
                    let env = if self.insts[self.fx.inst].is_func(&g) { E::L(self.fx.envl.unwrap()) } else { self.temp(v.e, Rep::P, out) };
                    return Callee::Nested(p, g, env);
                }
            }
            None => {}
        }
        if let EK::Lambda(g) = &f.k {
            let v = self.closure(g, None);
            let e = self.temp(v.e, Rep::P, out);
            return Callee::Nested(self.fx.inst, g.clone(), e);
        }
        if let EK::Attr(o, n) = &f.k {
            match self.res(o) {
                Some(Res::Builtin(i)) if matches!(&*self.m.builtins[i as usize], "str" | "int" | "float" | "list" | "dict" | "set") => {
                    return Callee::Method(n.clone())
                }
                Some(Res::Class(c)) if self.cs.method(c, n).is_some_and(|m| m.1 == MKind::Normal) => return Callee::Method(n.clone()),
                Some(Res::Class(_)) => {}
                _ => {
                    let v = self.expr(o, None);
                    let v = self.freeze(v, out);
                    let field = matches!(self.c.r(&v.t), Ty::Class(c) if self.cs.field(c, n).is_some());
                    if !field {
                        return Callee::Bound(Box::new(v), n.clone());
                    }
                }
            }
        }
        let v = self.expr(f, None);
        let v = self.freeze(v, out);
        match self.c.r(&v.t) {
            Ty::Fn(t) => Callee::Ptr(v.e, t),
            t => {
                if self.c.known(&t) {
                    let s = self.show(&t);
                    if matches!(t, Ty::Any | Ty::Union(_)) {
                        self.unsup(f.span, "it calls a value that may not be a function");
                        return Callee::Unknown;
                    } else if matches!(t, Ty::Class(c) if self.cs.method(c, "__call__").is_some()) {
                        return Callee::Bound(Box::new(v), "__call__".into());
                    } else {
                        self.err("E430", f.span, format!("{s} is not callable"));
                    }
                }
                Callee::Ptr(E::Null, Rc::new((vec![Ty::Bot; arity], Ty::Bot)))
            }
        }
    }

    /// Call something with values already in hand.
    pub fn call_vals(&mut self, c: &Callee, args: Vec<Val>, kw: Kw, sp: Span, addr: usize) -> Val {
        match c {
            Callee::Unknown => self.no(sp, "it calls a value that may not be a function"),
            Callee::Func(i) => {
                let f = self.m.funcs[*i as usize].clone();
                self.call_user(&f, None, args, kw, None, sp, addr)
            }
            Callee::Class(c) => self.construct(*c, args, kw, sp),
            Callee::Builtin(b) => {
                let b = b.clone();
                self.builtin(&b, args, kw, sp, addr)
            }
            Callee::Method(n) => {
                let mut a = args.into_iter();
                match a.next() {
                    Some(r) => {
                        let n = n.clone();
                        self.method(r, &n, a.collect(), kw, sp, addr)
                    }
                    None => self.no(sp, "an unbound method is called without its object"),
                }
            }
            Callee::Bound(v, n) => {
                let (v, n) = ((**v).clone(), n.clone());
                self.method(v, &n, args, kw, sp, addr)
            }
            Callee::Inst(i, env) => {
                let es = args.into_iter().map(|v| v.e).chain(env.clone()).collect();
                val(E::Call(*i as u32, es), self.insts[*i].ret.clone())
            }
            Callee::Nested(p, f, env) => self.call_nested(*p, f, env.clone(), args, kw, sp),
            Callee::Ptr(e, t) => {
                if !kw.is_empty() {
                    return self.no(sp, "a function value is called with named arguments");
                }
                if t.0.len() != args.len() {
                    if self.flex {
                        return self.no(sp, "a function value is called with optional arguments");
                    }
                    if self.c.known(&t.1) {
                        self.err("E431", sp, format!("this function takes {} arguments, got {}", t.0.len(), args.len()));
                    }
                    return val(E::Null, Ty::Bot);
                }
                let es = args.into_iter().zip(&t.0).map(|(v, t)| self.coerce(v, t, sp)).collect();
                let r = self.rep(&t.1);
                let rt = self.c.r(&t.1);
                val(E::CallPtr(bx(e.clone()), es, r), rt)
            }
        }
    }

    fn call_nested(&mut self, parent: usize, f: &Rc<Func>, env: E, args: Vec<Val>, kw: Kw, sp: Span) -> Val {
        let mut st = vec![];
        let Some((mut vs, given)) = self.arrange(f, 0, args, kw, None, sp, &mut st) else { return val(E::Null, Ty::Bot) };
        // Trailing defaults come from the closure object.
        let star = f.params.iter().any(|p| p.star);
        let arity = if star { f.params.len() } else { given.iter().rposition(|g| *g).map_or(0, |i| i + 1).max(f.params.iter().filter(|p| p.default.is_none()).count()) };
        if given[..arity].iter().any(|g| !g) && !star {
            return self.no(sp, "a nested function skips a default argument");
        }
        vs.truncate(arity);
        let i = self.nested(parent, f, arity);
        if self.insts[i].caps.is_empty() {
            // Defined later in this walk; use what its siblings captured.
            let sib = self.siblings(f, parent);
            if let Some(c) = sib {
                self.insts[i].caps = c;
            }
        }
        let ps = self.insts[i].params.clone();
        let mut es: Vec<E> = vs.into_iter().zip(&ps).map(|(v, t)| self.coerce(v, t, sp)).collect();
        self.visit(i);
        es.push(env);
        let ret = self.c.r(&self.insts[i].ret.clone());
        val(block(st, E::Call(i as u32, es)), ret)
    }

    /// Put arguments in parameter order. `given` is false where a default was used.
    fn arrange(&mut self, f: &Rc<Func>, skip: usize, args: Vec<Val>, kw: Kw, rest: Option<Val>, sp: Span, st: &mut Vec<St>) -> Option<(Vec<Val>, Vec<bool>)> {
        let ps = &f.params[skip..];
        let mut out: Vec<Option<Val>> = vec![None; ps.len()];
        let star = ps.iter().position(|p| p.star);
        let npos = star.unwrap_or_else(|| ps.iter().take_while(|p| !p.kwonly).count());
        let total = args.len();
        let mut extra = vec![];
        for (i, a) in args.into_iter().enumerate() {
            if i < npos {
                out[i] = Some(a);
            } else {
                extra.push(a);
            }
        }
        let nm = &f.name;
        if !extra.is_empty() && star.is_none() {
            let want = if npos == 1 { "1 argument".to_string() } else { format!("{npos} arguments") };
            self.err("E431", sp, format!("`{nm}` takes {want}, got {total}"));
            return None;
        }
        for (k, v) in kw {
            match ps.iter().position(|p| p.name == k && !p.star) {
                Some(i) if out[i].is_some() => {
                    self.err("E432", sp, format!("`{nm}` gets `{k}` twice"));
                    return None;
                }
                Some(i) => out[i] = Some(v),
                None => {
                    let mut d = Diag::err("E432", sp, format!("`{nm}` has no parameter `{k}`"));
                    if let Some(c) = crate::resolve::closest(&k, ps.iter().map(|p| &*p.name)) {
                        d = d.hint(format!("did you mean `{c}`?"));
                    }
                    self.push(d);
                    return None;
                }
            }
        }
        if let Some(s) = star {
            // One element type per call, not per function.
            let at = 1 << (usize::BITS - 24) | sp.s as usize;
            let el = self.site(at, 3);
            if let Some(a) = &ps[s].ann {
                let w = self.ann_at(a, spot(a, sp));
                self.c.unify(&el, &w);
            }
            let t = vtuple(el.clone());
            let e = match rest {
                Some(r) if extra.is_empty() => {
                    let r = self.as_list(r, sp, at, st);
                    if let Ty::List(e2, k) = self.c.r(&r.t) {
                        self.flow(&e2, &el, sp);
                        if self.rep(&e2) != self.rep(&el) {
                            self.unsup(sp, "star arguments change type");
                        }
                        let id = self.tid(&t);
                        if k == LK::Tuple { r.e } else { rt("list_as", vec![r.e, E::I(id as i64)]) }
                    } else {
                        E::Null
                    }
                }
                Some(_) => {
                    self.unsup(sp, "it mixes plain and starred arguments");
                    E::Null
                }
                None => {
                    for x in &extra {
                        self.flow(&x.t, &el, sp);
                    }
                    let id = self.tid(&t);
                    self.build_list(extra, &el, id, sp)
                }
            };
            out[s] = Some(val(e, t));
        } else if rest.is_some() {
            self.unsup(sp, "it spreads a list into fixed parameters");
            return None;
        }
        let mut given = vec![];
        let mut vs = vec![];
        for (i, (p, v)) in ps.iter().zip(out).enumerate() {
            given.push(v.is_some());
            let _ = i;
            match (v, &p.default) {
                (Some(v), _) => vs.push(v),
                (None, Some(d)) => {
                    if matches!(d.k, EK::List(_) | EK::Dict(_) | EK::Set(_) | EK::Comp(..) | EK::Call(..)) && f.span.s < self.m.user_len {
                        self.push(
                            Diag::warn("W402", d.span, format!("every call of `{nm}` shares this one default object"))
                                .hint(format!("use `{}=None` and create it inside", p.name)),
                        );
                        self.unsup(d.span, "a default argument is a shared object");
                    }
                    vs.push(self.expr(d, None))
                }
                (None, None) => {
                    let missing: Vec<String> = ps
                        .iter()
                        .enumerate()
                        .filter(|(j, p)| *j >= i && p.default.is_none() && !p.star && *j >= total)
                        .map(|(_, p)| format!("`{}`", p.name))
                        .collect();
                    self.err("E431", sp, format!("`{nm}` is missing {}", missing.join(", ")));
                    return None;
                }
            }
        }
        Some((vs, given))
    }

    /// Call a top-level function or method (`me` is the receiver and the class that defines it).
    pub fn call_user(&mut self, f: &Rc<Func>, me: Option<(Val, u32)>, args: Vec<Val>, kw: Kw, rest: Option<Val>, sp: Span, addr: usize) -> Val {
        if std::mem::take(&mut self.spread) || f.params.iter().any(|p| p.dstar) || self.exact_only(f) {
            self.unsup(sp, "it calls a function only the exact engine can run");
            // Nothing is known about the arguments, but what comes back may be declared.
            let t = match &f.ret {
                Some(a) => self.ann_at(a, a as *const Expr as usize),
                None => Ty::Any,
            };
            let t = self.c.r(&t);
            return val(E::Null, if self.c.known(&t) { t } else { Ty::Any });
        }
        let skip = me.is_some() as usize;
        let mut st = vec![];
        let Some((vs, _)) = self.arrange(f, skip, args, kw, rest, sp, &mut st) else { return val(E::Null, Ty::Bot) };
        let mut tys = vec![];
        let owner = me.as_ref().map(|m| m.1).or_else(|| self.cs.owner.get(&f.id).copied());
        for (p, v) in f.params[skip..].iter().zip(&vs) {
            let vt = self.c.r(&v.t);
            let t = match &p.ann {
                Some(a) if !p.star => {
                    let t = self.ann_at(a, spot(a, sp));
                    if self.c.known(&vt) && self.c.fits(&vt, &t) == Fit::No {
                        let is_default = p.default.as_ref().is_some_and(|d| matches!(d.k, EK::None)) && vt == Ty::None;
                        let widens = self.is_float_ann(a) && matches!(vt, Ty::Int | Ty::Bool | Ty::Num);
                        if !is_default && !widens {
                            let (g, w) = (self.show(&vt), self.show(&t));
                            self.err("E433", sp, format!("`{}` expects {w} for `{}`, got {g}", f.name, p.name));
                            return val(E::Null, Ty::Bot);
                        }
                        vt
                    } else if self.c.solved(&t) && !matches!(self.c.r(&t), Ty::Any) {
                        self.c.r(&t)
                    } else {
                        vt
                    }
                }
                _ => vt,
            };
            // An iterator is just a list to whoever receives it.
            tys.push(match t {
                Ty::List(e, LK::Iter) => Ty::List(e, LK::List),
                t => t,
            });
        }
        let mut key = vec![];
        let mut es = vec![];
        if let Some((m, c)) = me {
            key.push(Ty::Class(c));
            es.push(m.e);
        }
        key.extend(tys.iter().cloned());
        for (v, t) in vs.into_iter().zip(&tys) {
            es.push(self.coerce(v, t, sp));
        }
        let Some(i) = self.instance(f, key, owner) else { return val(E::Null, self.site(addr, 40)) };
        self.visit(i);
        let ret = self.insts[i].ret.clone();
        let r = self.c.r(&ret);
        let memo = f.decorators.iter().any(|d| {
            let n = match &d.k {
                EK::Call(f, ..) => &f.k,
                k => k,
            };
            matches!(n, EK::Name(n, _) | EK::Attr(_, n) if matches!(&**n, "cache" | "lru_cache"))
        });
        if !memo {
            return val(block(st, E::Call(i as u32, es)), r);
        }
        // Remember results: look the arguments up before calling.
        let ps = self.insts[i].params.clone();
        let g = match self.memo.get(&i) {
            Some(g) => *g,
            None => {
                let g = self.nglobals;
                self.nglobals += 1;
                self.memo.insert(i, g);
                g
            }
        };
        let mut hs = vec![];
        for (e, t) in es.into_iter().zip(&ps) {
            let rp = self.rep(t);
            hs.push(val(self.temp(e, rp, &mut st), t.clone()));
        }
        for h in &hs {
            self.key_ok(&h.t, sp);
        }
        let k = if hs.len() == 1 { hs[0].clone() } else { self.make_tuple(hs.clone()) };
        let kt = k.t.clone();
        let kb = self.bits(k.e, &kt);
        let kb = self.temp(kb, Rep::I, &mut st);
        let id = self.tid(&dict(kt, ret.clone()));
        let d = self.local(Rep::P);
        st.push(St::Let(d, rt("memo", vec![E::I(g as i64), E::I(id as i64)])));
        let p = self.local(Rep::P);
        st.push(St::Let(p, rt("dict_find", vec![E::L(d), kb.clone()])));
        let rp = self.rep(&ret);
        let res = self.local(rp);
        let call = E::Call(i as u32, hs.into_iter().map(|h| h.e).collect());
        let bits = self.bits(E::L(res), &ret);
        st.push(St::If(
            E::CmpI(Cc::Eq, bx(E::L(p)), bx(E::Null)),
            vec![St::Let(res, call), St::Do(rt("dict_set", vec![E::L(d), kb, bits]))],
            vec![St::Let(res, E::Load(bx(E::L(p)), 0, rp))],
        ));
        val(block(st, E::L(res)), r)
    }

    /// Work a default out now unless nobody could tell the difference.
    fn eager(&mut self, d: Val, st: &mut Vec<St>) -> Val {
        if simple(&d.e) { d } else { self.freeze(d, st) }
    }
    /// Evaluate arguments, letting parameter annotations steer literals.
    /// Mark work Python would put off, so that nothing it does can be seen early.
    fn ahead(&mut self, r: Val, a: &[Expr], sp: Span, addr: usize) -> Val {
        if self.eager.contains(&addr) {
            return r;
        }
        let m = self.m;
        if a.iter().any(|e| self.movers.stirs(m, e)) {
            return self.no(sp, "an iterator changes things as it goes");
        }
        let l = self.local(Rep::P);
        let st = vec![St::Do(rt("lazy", vec![E::I(1)])), St::Let(l, r.e), St::Do(rt("lazy", vec![E::I(-1)]))];
        val(block(st, E::L(l)), r.t)
    }
    fn args(&mut self, f: Option<(&Rc<Func>, usize)>, a: &[Expr], kw: &[(Rc<str>, Expr)]) -> (Vec<Val>, Kw, Option<Val>) {
        self.spread = false;
        let mut spread = false;
        let mut vs = vec![];
        let mut rest = None;
        let hint = |me: &mut Self, p: Option<&Param>, sp: Span| -> Option<Ty> {
            let a = p?.ann.as_ref()?;
            Some(me.ann_at(a, spot(a, sp)))
        };
        for (i, x) in a.iter().enumerate() {
            if let EK::Star(y) = &x.k {
                let v = self.expr(y, None);
                if let Ty::Tuple(ts) = self.c.r(&v.t) {
                    // Splice a fixed-size tuple into the argument list.
                    let mut st = vec![];
                    let v = self.freeze(v, &mut st);
                    let mut first = Some(st);
                    for (j, t) in ts.iter().enumerate() {
                        let e = E::Load(bx(v.e.clone()), 8 + 8 * j as i32, self.rep(t));
                        let e = match first.take() {
                            Some(st) => block(st, e),
                            None => e,
                        };
                        vs.push(val(e, t.clone()));
                    }
                } else if rest.is_none() && i + 1 == a.len() {
                    rest = Some(v);
                } else if self.c.known(&v.t) {
                    self.unsup(x.span, "it spreads a list in the middle of its arguments");
                    spread = true;
                }
                continue;
            }
            let w = f.and_then(|(f, s)| f.params.get(i + s).filter(|p| !p.star));
            let w = hint(self, w, x.span);
            let v = self.expr(x, w.as_ref());
            vs.push(v);
        }
        let mut ks = vec![];
        for (k, x) in kw {
            if &**k == "**" || k.is_empty() {
                self.unsup(x.span, "it spreads a dict into named arguments");
                self.expr(x, None);
                spread = true;
                continue;
            }
            let w = f.and_then(|(f, _)| f.params.iter().find(|p| p.name == *k));
            let w = hint(self, w, x.span);
            let v = self.expr(x, w.as_ref());
            ks.push((k.clone(), v));
        }
        self.spread = spread;
        (vs, ks, rest)
    }

    pub fn call(&mut self, e: &Expr, f: &Expr, a: &[Expr], kw: &[(Rc<str>, Expr)], want: Option<&Ty>) -> Val {
        let sp = e.span;
        let addr = e as *const Expr as usize;
        // These read all of an iterator at once, so working it out just before changes nothing.
        let whole = match (&f.k, self.m.builtin(f)) {
            _ if matches!(self.res(f), Some(Res::Func(i)) if self.m.funcs[i as usize].name.split_once("__").is_some_and(|(m, _)| m != "itertools" && crate::prelude::known_module(m))) => true,
            (_, Some(b)) => !matches!(b, "iter" | "next" | "enumerate" | "zip" | "map" | "filter" | "reversed" | "print"),
            (EK::Attr(_, n), None) if self.res(f).is_none() => matches!(
                &**n,
                "join" | "extend" | "update" | "union" | "intersection" | "difference" | "symmetric_difference" | "issubset" | "issuperset" | "writelines" | "extendleft"
            ),
            _ => false,
        };
        if whole {
            for x in a {
                self.eager.insert(x as *const Expr as usize);
            }
        }
        match self.res(f) {
            Some(Res::Func(i)) => {
                let g = self.m.funcs[i as usize].clone();
                let (vs, ks, rest) = self.args(Some((&g, 0)), a, kw);
                let r = self.call_user(&g, None, vs, ks, rest, sp, addr);
                if g.name.starts_with("itertools__") {
                    return self.ahead(r, a, sp, addr);
                }
                return r;
            }
            Some(Res::Class(c)) => {
                let init = self.cs.method(c, "__init__").map(|m| m.0);
                let (vs, ks, rest) = match &init {
                    Some(g) => self.args(Some((g, 1)), a, kw),
                    None => {
                        // Dataclass fields steer literals too.
                        let fs: Vec<Rc<str>> = self.cs.v[c as usize].init_fields.iter().map(|f| f.name.clone()).collect();
                        let ty = |me: &Self, n: &str| me.cs.field(c, n).map(|i| me.fields[c as usize][i].clone());
                        let mut vs = vec![];
                        for (i, x) in a.iter().enumerate() {
                            if matches!(x.k, EK::Star(_)) {
                                return self.no(sp, "it spreads a list into a class");
                            }
                            let w = fs.get(i).and_then(|n| ty(self, n)).filter(|t| self.c.known(t));
                            vs.push(self.expr(x, w.as_ref()));
                        }
                        let mut ks = vec![];
                        for (k, x) in kw {
                            let w = ty(self, k).filter(|t| self.c.known(t));
                            ks.push((k.clone(), self.expr(x, w.as_ref())));
                        }
                        (vs, ks, None)
                    }
                };
                if rest.is_some() {
                    return self.no(sp, "it spreads a list into a class");
                }
                return self.construct(c, vs, ks, sp);
            }
            Some(Res::Builtin(i)) => {
                let b = self.m.builtins[i as usize].clone();
                if let Some(v) = self.builtin_expr(&b, a, kw, sp, addr, want) {
                    return v;
                }
                // `list(Color)`, `len(Color)`: the members, in order.
                let members = match (&*b, a) {
                    ("len", [x]) => match self.res(x) {
                        Some(Res::Class(c)) if self.cs.v[c as usize].is_enum => Some(self.members(c)),
                        _ => None,
                    },
                    _ => None,
                };
                let (mut vs, ks, rest) = self.args(None, if members.is_some() { &[] } else { a }, kw);
                if rest.is_some() || std::mem::take(&mut self.spread) {
                    return self.no(sp, "it spreads a list into a builtin");
                }
                vs.extend(members);
                return self.builtin(&b, vs, ks, sp, addr);
            }
            _ => {}
        }
        if let EK::Attr(o, n) = &f.k {
            if let EK::Call(sf, ..) = &o.k {
                if self.m.builtin(sf) == Some("super") {
                    return self.super_call(n, a, kw, sp, addr);
                }
            }
            if let Some(t) = self.m.builtin(o) {
                if matches!(t, "str" | "int" | "float" | "list" | "dict" | "set" | "tuple" | "bytes" | "bytearray" | "frozenset" | "object" | "type") || t.contains('.') {
                    let (mut vs, ks, rest) = self.args(None, a, kw);
                    if matches!(t, "str" | "int" | "float" | "list" | "dict" | "set")
                        && !matches!(&**n, "maketrans" | "fromkeys" | "from_bytes" | "fromhex" | "mro")
                        && !n.starts_with("__")
                        && !vs.is_empty()
                        && rest.is_none()
                    {
                        let m = vs.remove(0);
                        return self.method(m, n, vs, ks, sp, addr);
                    }
                    self.unsup(sp, "it calls a method of a built-in type");
                    return val(E::Null, if &**n == "from_bytes" { Ty::Int } else { Ty::Any });
                }
            }
            if let Some(Res::Class(c)) = self.res(o) {
                if self.cs.v[c as usize].opaque {
                    self.args(None, a, kw);
                    self.of(c, sp);
                    return val(E::Null, Ty::Any);
                }
                // `Stack.of(xs)`, `Base.__init__(self, x)`
                if let Some((g, k, own)) = self.cs.method(c, n) {
                    let skip = (k != MKind::Static) as usize;
                    let (mut vs, ks, rest) = self.args(Some((&g, if k == MKind::Class { 1 } else { 0 })), a, kw);
                    let _ = skip;
                    return match k {
                        MKind::Static => self.call_user(&g, None, vs, ks, rest, sp, addr),
                        MKind::Class => self.class_method(&g, c, vs, ks, sp, addr),
                        _ => {
                            if vs.is_empty() {
                                self.err("E431", sp, format!("`{n}` needs an object"));
                                return val(E::Null, Ty::Bot);
                            }
                            let m = vs.remove(0);
                            self.call_user(&g, Some((m, own)), vs, ks, rest, sp, addr)
                        }
                    };
                }
                if self.cs.static_var(c, n).is_none() {
                    let k = self.cs.v[c as usize].name.clone();
                    self.err("E407", sp, format!("`{k}` has no method `{n}`"));
                    return val(E::Null, Ty::Bot);
                }
            }
            let v = self.expr(o, None);
            let v = self.strip_none(v, o, n);
            if let Ty::Class(c) = self.c.r(&v.t) {
                if let Some((g, MKind::Normal, _)) = self.cs.method(c, n) {
                    let mut st = vec![];
                    let v = self.hold(v, &mut st);
                    let (vs, ks, rest) = self.args(Some((&g, 1)), a, kw);
                    if rest.is_some() && !g.params.iter().any(|p| p.star) {
                        return self.no(sp, "it spreads a list into a method");
                    }
                    let r = self.dispatch(v, c, n, vs, ks, rest, sp, addr);
                    return Val { e: block(st, r.e), ..r };
                }
                if self.cs.method(c, n).is_none() && self.cs.field(c, n).is_some() {
                    let mut st = vec![];
                    let c = self.callee(f, a.len(), &mut st);
                    let (vs, ks, _) = self.args(None, a, kw);
                    let r = self.call_vals(&c, vs, ks, sp, addr);
                    return Val { e: block(st, r.e), ..r };
                }
            }
            if let Some(r) = self.method_expr(&v, n, a, kw, sp, addr) {
                return r;
            }
            let mut st = vec![];
            let v = self.hold(v, &mut st);
            let (vs, ks, rest) = self.args(None, a, kw);
            if rest.is_some() || std::mem::take(&mut self.spread) {
                return self.no(sp, "it spreads a list into a method");
            }
            let r = self.method(v, n, vs, ks, sp, addr);
            return Val { e: block(st, r.e), ..r };
        }
        let mut st = vec![];
        let c = self.callee(f, a.len(), &mut st);
        let g = match &c {
            Callee::Nested(_, g, _) => Some(g.clone()),
            _ => None,
        };
        let (vs, ks, rest) = self.args(g.as_ref().map(|g| (g, 0)), a, kw);
        if rest.is_some() || std::mem::take(&mut self.spread) {
            return self.no(sp, "it spreads a list into a function value");
        }
        let r = self.call_vals(&c, vs, ks, sp, addr);
        Val { e: block(st, r.e), ..r }
    }

    fn strip_none(&mut self, v: Val, o: &Expr, n: &str) -> Val {
        let t = self.c.r(&v.t);
        if let Ty::Union(_) = &t {
            if self.c.has_none(&t) {
                self.maybe_none(o, n);
                let rest = self.c.without(&t, |x| *x == Ty::None);
                if !matches!(rest, Ty::Union(_)) {
                    return val(rt("not_none", vec![v.e]), rest);
                }
            }
        }
        v
    }

    fn class_method(&mut self, g: &Rc<Func>, c: u32, vs: Vec<Val>, ks: Kw, sp: Span, addr: usize) -> Val {
        self.call_user(g, Some((val(E::Null, Ty::None), c)), vs, ks, None, sp, addr)
    }

    fn super_call(&mut self, n: &Rc<str>, a: &[Expr], kw: &[(Rc<str>, Expr)], sp: Span, addr: usize) -> Val {
        let Some(own) = self.insts[self.fx.inst].owner else { return self.no(sp, "`super()` outside a method") };
        let me = self.self_val();
        let Some(b) = self.cs.v[own as usize].base else {
            if &**n == "__init__" {
                return val(E::Null, Ty::None);
            }
            self.err("E407", sp, format!("the parent class has no `{n}`"));
            return val(E::Null, Ty::Bot);
        };
        if let Some((g, _, k)) = self.cs.method(b, n) {
            let (vs, ks, rest) = self.args(Some((&g, 1)), a, kw);
            return self.call_user(&g, Some((me, k)), vs, ks, rest, sp, addr);
        }
        if &**n == "__init__" {
            let (vs, ks, _) = self.args(None, a, kw);
            let st = self.init_fields(b, me.e, vs, ks, sp);
            return val(block(st, E::Null), Ty::None);
        }
        if self.cs.v[b as usize].is_exc && matches!(&**n, "__str__" | "__repr__") {
            return val(rt("exc_str", vec![me.e]), Ty::Str);
        }
        self.err("E407", sp, format!("the parent class has no `{n}`"));
        val(E::Null, Ty::Bot)
    }

    // ------------------------------------------------------------ objects

    /// Store constructor arguments of a dataclass or exception into an existing object.
    fn init_fields(&mut self, c: u32, me: E, args: Vec<Val>, kw: Kw, sp: Span) -> Vec<St> {
        let k = &self.cs.v[c as usize];
        let mut st = vec![];
        if k.is_exc && !k.dataclass {
            for v in args {
                st.push(v);
            }
            let id = self.tid(&vtuple(Ty::Any));
            let l = self.build_list(st, &Ty::Any, id, sp);
            return vec![St::Store(me, 8, l)];
        }
        if !k.dataclass {
            if !args.is_empty() || !kw.is_empty() {
                self.err("E431", sp, format!("`{}` takes no arguments", k.name));
            }
            return st.into_iter().map(|v: Val| St::Do(v.e)).collect();
        }
        let vs = self.dataclass_args(c, args, kw, sp);
        vs.into_iter().map(|(i, e)| St::Store(me.clone(), 8 + 8 * i as i32, e)).collect()
    }

    fn dataclass_args(&mut self, c: u32, args: Vec<Val>, kw: Kw, sp: Span) -> Vec<(usize, E)> {
        let cs = self.cs;
        let k = &cs.v[c as usize];
        let opts = |f: &FieldDecl| crate::classes::field_opts(&f.default).map_or(true, |o| o.init);
        // The fields the constructor takes; the others get their default.
        let taken: Vec<usize> = (0..k.init_fields.len()).filter(|i| opts(&k.init_fields[*i])).collect();
        let n = taken.len();
        if args.len() > n {
            self.err("E431", sp, format!("`{}` takes {n} arguments, got {}", k.name, args.len()));
            return vec![];
        }
        let mut vals: Vec<Option<Val>> = vec![None; k.init_fields.len()];
        for (i, v) in taken.iter().zip(args) {
            vals[*i] = Some(v);
        }
        for (kn, v) in kw {
            match k.init_fields.iter().position(|f| f.name == kn && opts(f)) {
                Some(i) => vals[i] = Some(v),
                None => {
                    let mut d = Diag::err("E432", sp, format!("`{}` has no field `{kn}`", k.name));
                    if let Some(c) = crate::resolve::closest(&kn, k.init_fields.iter().map(|f| &*f.name)) {
                        d = d.hint(format!("did you mean `{c}`?"));
                    }
                    self.push(d);
                }
            }
        }
        let mut out = vec![];
        for (f, v) in k.init_fields.iter().zip(vals) {
            let i = cs.field(c, &f.name).unwrap();
            let t = self.fields[c as usize][i].clone();
            let v = match (v, &f.default) {
                (Some(v), _) => v,
                // Set by `__post_init__`.
                (None, _) if !opts(f) && f.default.as_ref().is_none_or(|d| default_factory(d).is_none() && field_default(d).is_none()) => continue,
                (None, Some(d)) => {
                    if let Some(fac) = default_factory(d) {
                        let mut st = vec![];
                        let c = self.callee(fac, 0, &mut st);
                        let v = self.call_vals(&c, vec![], vec![], sp, d as *const Expr as usize);
                        Val { e: block(st, v.e), ..v }
                    } else if let Some(d) = field_default(d) {
                        self.expr(d, Some(&t))
                    } else {
                        self.unsup(d.span, "this field default is not compiled");
                        continue;
                    }
                }
                (None, None) => {
                    self.err("E431", sp, format!("`{}` is missing `{}`", k.name, f.name));
                    continue;
                }
            };
            let vt = self.c.r(&v.t);
            if self.c.flow(&vt, &t) == Fit::No {
                let (g, w) = (self.show(&vt), self.show(&t));
                self.err("E433", sp, format!("`{}` expects {w} for `{}`, got {g}", k.name, f.name));
                continue;
            }
            out.push((i, self.conv(v, &t, sp)));
        }
        out
    }

    pub fn construct(&mut self, c: u32, args: Vec<Val>, kw: Kw, sp: Span) -> Val {
        if self.of(c, sp) == Ty::Any || std::mem::take(&mut self.spread) {
            return self.no(sp, "it spreads arguments into a class");
        }
        let k = &self.cs.v[c as usize];
        let t = Ty::Class(c);
        let id = T_CLASS0 + c;
        let n = k.fields.len();
        if k.is_enum {
            // Look a member up by its value.
            let Some(v) = args.into_iter().next() else { return self.no(sp, "an enum is called without a value") };
            let mut st = vec![];
            let v = self.freeze(v, &mut st);
            let vt = self.fields[c as usize][1].clone();
            let mut acc = E::Block(vec![St::Do(rt("fail", vec![E::I(self.cs.exc("ValueError") as i64), E::S("not a valid member".into())]))], bx(E::Null));
            for i in (0..k.statics.len()).rev() {
                let g = self.statics[c as usize][i].1;
                let r = self.rep(&vt);
                let m = val(E::Load(bx(E::G(g)), 16, r), vt.clone());
                let q = self.compare(CmpOp::Eq, v.clone(), m, sp);
                acc = E::If(bx(q), bx(E::G(g)), bx(acc));
            }
            return val(block(st, acc), t);
        }
        if self.cs.method(c, "__new__").is_some() {
            return self.no(sp, "`__new__` is not compiled");
        }
        let abs = k.decl.as_ref().is_some() && self.abstract_methods(c);
        if abs {
            self.err("E434", sp, format!("`{}` still has abstract methods", k.name));
        }
        if let Some((g, _, own)) = self.cs.method(c, "__init__") {
            let l = self.local(Rep::P);
            let mut st = vec![St::Let(l, E::Obj(id, vec![E::I(0); n]))];
            if k.is_exc {
                let aid = self.tid(&vtuple(Ty::Any));
                st.push(St::Store(E::L(l), 8, rt("list_new", vec![E::I(aid as i64), E::I(0)])));
            }
            let r = self.call_user(&g, Some((val(E::L(l), t.clone()), own)), args, kw, None, sp, 0);
            st.push(St::Do(r.e));
            return val(block(st, E::L(l)), t);
        }
        if k.dataclass && !k.is_exc {
            let mut es = vec![E::I(0); n];
            for (i, e) in self.dataclass_args(c, args, kw, sp) {
                let ft = self.fields[c as usize][i].clone();
                es[i] = self.bits(e, &ft);
            }
            let o = E::Obj(id, es);
            if let Some((g, _, own)) = self.cs.method(c, "__post_init__") {
                let l = self.local(Rep::P);
                let mut st = vec![St::Let(l, o)];
                let r = self.call_user(&g, Some((val(E::L(l), t.clone()), own)), vec![], vec![], None, sp, 0);
                st.push(St::Do(r.e));
                return val(block(st, E::L(l)), t);
            }
            return val(o, t);
        }
        let l = self.local(Rep::P);
        let mut st = vec![St::Let(l, E::Obj(id, vec![E::I(0); n]))];
        st.extend(self.init_fields(c, E::L(l), args, kw, sp));
        val(block(st, E::L(l)), t)
    }

    fn abstract_methods(&self, c: u32) -> bool {
        let mut names: Vec<Rc<str>> = vec![];
        let mut k = Some(c);
        while let Some(i) = k {
            names.extend(self.cs.v[i as usize].methods.keys().cloned());
            k = self.cs.v[i as usize].base;
        }
        names.iter().any(|n| self.cs.method(c, n).is_some_and(|m| is_abstract(&m.0)))
    }

    /// Call a method on a user object, choosing by its actual class when subclasses override it.
    fn dispatch(&mut self, v: Val, c: u32, n: &str, args: Vec<Val>, kw: Kw, rest: Option<Val>, sp: Span, addr: usize) -> Val {
        let mut impls: Vec<(Vec<u32>, Rc<Func>, u32)> = vec![];
        for d in self.descend(c) {
            let Some((f, k, own)) = self.cs.method(d, n) else { continue };
            if k == MKind::Class || k == MKind::Static {
                return self.no(sp, "a class method is called through an object");
            }
            if is_abstract(&f) {
                continue;
            }
            match impls.iter_mut().find(|i| i.1.id == f.id) {
                Some(i) => i.0.push(d),
                None => impls.push((vec![d], f, own)),
            }
        }
        if impls.is_empty() {
            self.unsup(sp, "nothing implements this method");
            return val(E::Null, Ty::Bot);
        }
        if impls.len() == 1 {
            let (_, f, own) = impls.pop().unwrap();
            return self.call_user(&f, Some((v, own)), args, kw, rest, sp, addr);
        }
        let mut st = vec![];
        let v = self.hold(v, &mut st);
        let args: Vec<Val> = args.into_iter().map(|a| self.hold(a, &mut st)).collect();
        let kw: Kw = kw.into_iter().map(|(k, a)| (k, self.hold(a, &mut st))).collect();
        let t = self.site(addr, 41);
        let mut arms = vec![];
        // Test the smallest groups first and let the biggest be the fall-through.
        impls.sort_by_key(|i| i.0.len());
        for (cs, f, own) in impls {
            let r = self.call_user(&f, Some((v.clone(), own)), args.clone(), kw.clone(), rest.clone(), sp, addr);
            self.flow(&r.t, &t, sp);
            arms.push((cs, r));
        }
        let r = self.c.r(&t);
        let (_, last) = arms.pop().unwrap();
        let mut acc = self.conv(last, &r, sp);
        for (cs, x) in arms.into_iter().rev() {
            let x = self.conv(x, &r, sp);
            acc = E::If(bx(class_test(&v.e, &cs)), bx(x), bx(acc));
        }
        val(block(st, acc), r)
    }

    // ------------------------------------------------------------ builtins that need the expression

    fn builtin_expr(&mut self, b: &str, a: &[Expr], kw: &[(Rc<str>, Expr)], sp: Span, addr: usize, want: Option<&Ty>) -> Option<Val> {
        let find = |n: &str| kw.iter().find(|k| &*k.0 == n).map(|k| &k.1);
        let star = a.iter().any(|x| matches!(x.k, EK::Star(_)));
        Some(match b {
            "print" => {
                let mut st = vec![];
                let sep = match find("sep") {
                    None => None,
                    Some(e) => {
                        let v = self.expr(e, None);
                        if v.t == Ty::None { None } else { Some(self.freeze(v, &mut st).e) }
                    }
                };
                let end = match find("end") {
                    None => E::S("\n".into()),
                    Some(e) => {
                        let v = self.expr(e, None);
                        if v.t == Ty::None { E::S("\n".into()) } else { self.freeze(v, &mut st).e }
                    }
                };
                if find("file").is_some() {
                    return Some(self.no(sp, "`print(file=...)` is not compiled"));
                }
                let sep = sep.unwrap_or(E::S(" ".into()));
                if star {
                    if a.len() != 1 {
                        let id = self.tid(&list(Ty::Str));
                        let l = self.local(Rep::P);
                        st.push(St::Let(l, rt("list_new", vec![E::I(id as i64), E::I(a.len() as i64)])));
                        for x in a {
                            let EK::Star(x) = &x.k else {
                                let v = self.expr(x, None);
                                let s = self.to_str(v, sp);
                                st.push(St::Push(E::L(l), s));
                                continue;
                            };
                            let it = self.iter(x, &mut st);
                            let (out, mut head) = (it.head, vec![]);
                            let v = self.item_val(it.item, &mut head);
                            let s = self.to_str(v, sp);
                            head.push(St::Push(E::L(l), s));
                            self.fx.nloop += 1;
                            st.push(St::Loop(self.fx.nloop, it.cond, guard(out, it.guards, head), it.step));
                        }
                        st.push(St::Do(rt("print", vec![rt("join", vec![sep, E::L(l)])])));
                        st.push(St::Do(rt("print", vec![end])));
                        return Some(val(block(st, E::Null), Ty::None));
                    }
                    let EK::Star(x) = &a[0].k else { unreachable!() };
                    let it = if matches!(x.k, EK::Call(..) | EK::Comp(..)) {
                        // Finish the work before writing anything.
                        let v = self.builtin_expr("list", std::slice::from_ref(&**x), &[], sp, addr, None)?;
                        self.iter_val(v, sp, addr, &mut st)
                    } else {
                        self.iter(x, &mut st)
                    };
                    let first = self.local(Rep::I);
                    st.push(St::Let(first, E::I(1)));
                    let (out, mut head) = (it.head, vec![]);
                    let v = self.item_val(it.item, &mut head);
                    let s = self.to_str(v, sp);
                    let body = vec![
                        St::If(E::L(first), vec![St::Let(first, E::I(0))], vec![St::Do(rt("print", vec![sep]))]),
                        St::Do(rt("print", vec![s])),
                    ];
                    let body = guard(out, it.guards, then(head, body));
                    self.fx.nloop += 1;
                    st.push(St::Loop(self.fx.nloop, it.cond, body, it.step));
                    st.push(St::Do(rt("print", vec![end])));
                    return Some(val(block(st, E::Null), Ty::None));
                }
                let mut parts = vec![];
                let vs: Vec<Val> = a.iter().map(|x| self.expr(x, None)).collect();
                let many = vs.len() > 1;
                for (i, v) in vs.into_iter().enumerate() {
                    if i > 0 {
                        parts.push(sep.clone());
                    }
                    // Values are read before any of them is turned into text.
                    let v = if many { self.hold(v, &mut st) } else { v };
                    parts.push(self.to_str(v, sp));
                }
                parts.push(end);
                // Merge neighbouring constants.
                let mut out: Vec<E> = vec![];
                for p in parts {
                    if let (Some(E::S(x)), E::S(y)) = (out.last_mut(), &p) {
                        *x = format!("{x}{y}").into();
                    } else {
                        out.push(p);
                    }
                }
                let out: Vec<E> = out.into_iter().flat_map(|p| if let E::Cat(v) = p { v } else { vec![p] }).collect();
                // Everything is worked out before the first piece is written: it may fail or print something itself.
                let mut put = vec![];
                let last = out.iter().rposition(|p| !matches!(p, E::S(_) | E::L(_))).unwrap_or(0);
                for (i, p) in out.into_iter().enumerate() {
                    // Nothing is written before the first piece, so it needs no safekeeping if all others are plain.
                    let alone = i == 0 && last == 0;
                    put.push(St::Do(match p {
                        E::Rt("int_str", mut v) => {
                            let n = v.pop().unwrap();
                            rt("print_int", vec![if alone || simple(&n) { n } else { self.temp(n, Rep::I, &mut st) }])
                        }
                        p => rt("print", vec![if alone || simple(&p) { p } else { self.temp(p, Rep::P, &mut st) }]),
                    }))
                }
                st.extend(put);
                val(block(st, E::Null), Ty::None)
            }
            "isinstance" if a.len() == 2 => {
                let v = self.expr(&a[0], None);
                match self.type_test(&a[1]) {
                    Some(t) => {
                        let e = self.instance_test(&v, &t, sp);
                        val(e, Ty::Bool)
                    }
                    None => return Some(self.no(sp, "it tests for an unusual type")),
                }
            }
            "any" | "all" if a.len() == 1 && !star => {
                let any = b == "any";
                let mut st = vec![];
                let r = self.local(Rep::I);
                st.push(St::Let(r, E::I(!any as i64)));
                let it = self.iter(&a[0], &mut st);
                let (out, mut head) = (it.head, vec![]);
                let v = self.item_val(it.item, &mut head);
                let c = self.truth(v, sp);
                self.fx.nloop += 1;
                let id = self.fx.nloop;
                let hit = vec![St::Let(r, E::I(any as i64)), St::Break(id)];
                let body = if any { vec![St::If(c, hit, vec![])] } else { vec![St::If(c, vec![], hit)] };
                let body = guard(out, it.guards, then(head, body));
                st.push(St::Loop(id, it.cond, body, it.step));
                val(block(st, E::L(r)), Ty::Bool)
            }
            "sum" if !a.is_empty() && !star => {
                let mut st = vec![];
                let start = match a.get(1).or(find("start")) {
                    Some(x) => self.expr(x, None),
                    None => val(E::I(0), Ty::Int),
                };
                let start = self.freeze(start, &mut st);
                let it = self.iter(&a[0], &mut st);
                self.sum(it, start, st, sp, addr)
            }
            "min" | "max" if a.len() == 1 && !star => {
                let mut st = vec![];
                let key = match find("key") {
                    Some(Expr { k: EK::None, .. }) | None => None,
                    Some(k) => Some(self.callee(k, 1, &mut st)),
                };
                let def = find("default").map(|d| self.expr(d, None));
                let it = self.iter(&a[0], &mut st);
                self.best(b == "min", it, key, def, st, sp, addr)
            }
            "min" | "max" if a.len() > 1 && !star && find("key").is_some() => {
                let mut st = vec![];
                let key = self.callee(find("key").unwrap(), 1, &mut st);
                let el = self.site(addr, 6);
                let vs: Vec<Val> = a.iter().map(|x| self.expr(x, None)).collect();
                for v in &vs {
                    self.flow(&v.t, &el, sp);
                }
                let lt = list(el.clone());
                let id = self.tid(&lt);
                let l = self.build_list(vs, &el, id, sp);
                let it = self.iter_val(val(l, lt), sp, addr, &mut st);
                self.best(b == "min", it, Some(key), None, st, sp, addr)
            }
            "list" | "tuple" | "sorted" | "set" | "frozenset" | "iter" | "collections.deque" if !a.is_empty() && !star => {
                let mut st = vec![];
                let members = match self.res(&a[0]) {
                    Some(Res::Class(c)) if self.cs.v[c as usize].is_enum => Some(self.members(c)),
                    _ => None,
                };
                if let (Some(v), "tuple") = (&members, b) {
                    return Some(v.clone());
                }
                if b == "tuple" {
                    let v = if matches!(a[0].k, EK::Call(..) | EK::Comp(..)) { None } else { Some(self.expr(&a[0], None)) };
                    if let Some(v) = v {
                        if matches!(self.c.r(&v.t), Ty::Tuple(_) | Ty::List(_, LK::Tuple)) {
                            return Some(v);
                        }
                    }
                }
                if b == "iter" {
                    let v = self.expr(&a[0], None);
                    if let Ty::List(e, LK::Iter) = self.c.r(&v.t) {
                        return Some(val(v.e, Ty::List(e, LK::Iter)));
                    }
                    let it = self.iter_val(v, sp, addr, &mut st);
                    return Some(self.gather(it, "iter", None, st, sp, addr));
                }
                let el = self.site(addr, 0);
                if let Some(Ty::List(w, _) | Ty::Set(w, _)) = want.map(|t| self.c.r(t)) {
                    self.c.unify(&el, &w);
                }
                let key = match find("key") {
                    Some(Expr { k: EK::None, .. }) | None => None,
                    Some(k) => Some(self.callee(k, 1, &mut st)),
                };
                let rev = match find("reverse") {
                    Some(r) => self.cond(r),
                    None => E::I(0),
                };
                // Copying a whole list is one memory copy.
                if b != "set" && b != "frozenset" && members.is_none() && matches!(a[0].k, EK::Name(..) | EK::Attr(..) | EK::Index(..) | EK::List(_)) {
                    let v = self.expr(&a[0], None);
                    if let Ty::List(e, _) = self.c.r(&v.t) {
                        if self.c.unify(&e, &el) {
                            let k = match b {
                                "tuple" => LK::Tuple,
                                "collections.deque" => LK::Deque,
                                _ => LK::List,
                            };
                            let t = Ty::List(e, k);
                            let id = self.tid(&t);
                            let l = val(rt("list_as", vec![v.e, E::I(id as i64)]), t);
                            let r = if b == "sorted" { self.sorted(l, key, rev, &mut st, sp, addr) } else { l };
                            return Some(self.maxlen(r, a.get(1).or(find("maxlen")), st));
                        }
                    }
                    let it = self.iter_val(v, sp, addr, &mut st);
                    let g = self.gather(it, b, Some((key, rev)), st, sp, addr);
                    return Some(self.maxlen(g, a.get(1).or(find("maxlen")).filter(|_| b == "collections.deque"), vec![]));
                }
                let it = self.iter(&a[0], &mut st);
                let g = self.gather(it, b, Some((key, rev)), st, sp, addr);
                self.maxlen(g, a.get(1).or(find("maxlen")).filter(|_| b == "collections.deque"), vec![])
            }
            "dict" | "collections.OrderedDict" if !star => {
                let (kt, vt) = (self.site(addr, 0), self.site(addr, 1));
                if let Some(Ty::Dict(x, y, _)) = want.map(|t| self.c.r(t)) {
                    self.c.unify(&kt, &x);
                    self.c.unify(&vt, &y);
                }
                let t = dict(kt.clone(), vt.clone());
                let l = self.local(Rep::P);
                let mut st = vec![St::Do(E::Null)];
                if let Some(x) = a.first() {
                    let direct = !matches!(x.k, EK::Call(..) | EK::Comp(..) | EK::List(_));
                    let v = if direct { Some(self.expr(x, None)) } else { None };
                    match v.as_ref().map(|v| self.c.r(&v.t)) {
                        Some(d @ Ty::Dict(..)) => {
                            self.c.unify(&d, &t);
                            st.push(St::Do(rt("dict_upd", vec![E::L(l), v.unwrap().e])));
                        }
                        _ => {
                            let it = match v {
                                Some(v) => self.iter_val(v, x.span, addr, &mut st),
                                None => self.iter(x, &mut st),
                            };
                            let (out, mut head) = (it.head, vec![]);
                            let (k, v) = match it.item {
                                Item::Tup(mut v) if v.len() == 2 => {
                                    let b = v.pop().unwrap();
                                    let a = v.pop().unwrap();
                                    (self.item_val(a, &mut head), self.item_val(b, &mut head))
                                }
                                i => {
                                    let p = self.item_val(i, &mut head);
                                    let p = self.freeze(p, &mut head);
                                    match self.c.r(&p.t) {
                                        Ty::Tuple(ts) if ts.len() == 2 => {
                                            let f = |me: &Self, i: usize| val(E::Load(bx(p.e.clone()), 8 + 8 * i as i32, me.rep(&ts[i])), ts[i].clone());
                                            (f(self, 0), f(self, 1))
                                        }
                                        Ty::List(e, _) => {
                                            let r = self.rep(&e);
                                            let f = |i: i64| val(E::ListGet(bx(p.e.clone()), bx(E::I(i)), r, true), (*e).clone());
                                            (f(0), f(1))
                                        }
                                        Ty::Var(_) | Ty::Bot => (val(E::I(0), Ty::Bot), val(E::I(0), Ty::Bot)),
                                        _ => return Some(self.no(sp, "`dict(...)` needs pairs")),
                                    }
                                }
                            };
                            self.key_ok(&k.t, sp);
                            let k = self.slot(k, &kt, sp);
                            let v = self.slot(v, &vt, sp);
                            let body = guard(out, it.guards, then(head, vec![St::Do(rt("dict_set", vec![E::L(l), k, v]))]));
                            self.fx.nloop += 1;
                            st.push(St::Loop(self.fx.nloop, it.cond, body, it.step));
                        }
                    }
                }
                for (k, x) in kw {
                    self.flow(&Ty::Str, &kt, sp);
                    let v = self.expr(x, None);
                    let v = self.slot(v, &vt, sp);
                    st.push(St::Do(rt("dict_set", vec![E::L(l), E::S(k.clone()), v])));
                }
                let id = self.tid(&t);
                st[0] = St::Let(l, rt("dict_new", vec![E::I(id as i64)]));
                val(block(st, E::L(l)), t)
            }
            "collections.defaultdict" => {
                let (kt, vt) = (self.site(addr, 0), self.site(addr, 1));
                if let Some(Ty::Dict(x, y, _)) = want.map(|t| self.c.r(t)) {
                    self.c.unify(&kt, &x);
                    self.c.unify(&vt, &y);
                }
                let t = dict(kt, vt.clone());
                let Some(f) = a.first() else { return Some(self.no(sp, "`defaultdict` needs a function")) };
                if a.len() > 1 {
                    return Some(self.no(sp, "`defaultdict` with initial contents is not compiled"));
                }
                // The factory is compiled as a function without arguments.
                let c = match self.res(f) {
                    Some(Res::Builtin(i)) => Callee::Builtin(self.m.builtins[i as usize].clone()),
                    Some(Res::Class(i)) => Callee::Class(i),
                    Some(Res::Func(i)) => Callee::Func(i),
                    _ => {
                        let v = self.expr(f, None);
                        let Ty::Fn(ft) = self.c.r(&v.t) else {
                            return Some(self.no(sp, "this `defaultdict` factory is not compiled"));
                        };
                        self.flow(&ft.1, &vt, sp);
                        if self.rep(&ft.1) != self.rep(&vt) {
                            self.unsup(sp, "a `defaultdict` holds more than its factory makes");
                        }
                        let id = self.tid(&t);
                        let r = self.rep(&vt);
                        return Some(val(rt("ddict_new", vec![E::I(id as i64), v.e, E::I((r == Rep::F) as i64), E::S("<function>".into())]), t));
                    }
                };
                let label: Rc<str> = match &c {
                    Callee::Builtin(b) => format!("<class '{b}'>").into(),
                    Callee::Class(k) => format!("<class '__main__.{}'>", self.cs.v[*k as usize].name).into(),
                    _ => "<function>".into(),
                };
                let me = self.fx.inst;
                let i = match self.wrapped(me, addr) {
                    Some(i) => i,
                    None => self.new_wrap(c, me, addr, 0),
                };
                self.visit(i);
                let ret = self.insts[i].ret.clone();
                // Ints and floats added to a default 0 share one slot type.
                if self.c.r(&ret) == Ty::Int && matches!(self.c.r(&vt), Ty::Num | Ty::Float) {
                    self.c.flow(&Ty::Float, &ret);
                }
                if matches!(self.c.r(&ret), Ty::List(..) | Ty::Dict(..) | Ty::Set(..)) {
                    self.c.unify(&ret, &vt);
                } else {
                    self.flow(&ret, &vt, sp);
                }
                if self.rep(&ret) != self.rep(&vt) {
                    self.unsup(sp, "a `defaultdict` holds more than its factory makes");
                }
                let id = self.tid(&t);
                let r = self.rep(&vt);
                val(rt("ddict_new", vec![E::I(id as i64), E::Closure(i as u32, vec![]), E::I((r == Rep::F) as i64), E::S(label)]), t)
            }
            "collections.Counter" if !star => {
                let kt = self.site(addr, 0);
                let t = Ty::Dict(Rc::new(kt.clone()), Rc::new(Ty::Int), DKind::Counter);
                let l = self.local(Rep::P);
                let mut st = vec![St::Do(E::Null)];
                if let Some(x) = a.first() {
                    self.count(E::L(l), &kt, x, 1, &mut st);
                }
                let id = self.tid(&t);
                st[0] = St::Let(l, rt("counter_new", vec![E::I(id as i64)]));
                val(block(st, E::L(l)), t)
            }
            "enumerate" | "zip" | "map" | "filter" | "reversed" | "range" if !a.is_empty() => {
                if star {
                    let [Expr { k: EK::Star(x), .. }] = a else {
                        return Some(self.no(sp, "it spreads a list into a builtin"));
                    };
                    if b != "zip" {
                        return Some(self.no(sp, "it spreads a list into a builtin"));
                    }
                    // `zip(*rows)`: columns
                    let v = self.expr(x, None);
                    let Ty::List(row, _) = self.c.r(&v.t) else {
                        return Some(if self.c.known(&v.t) { self.no(sp, "`zip(*x)` needs a list") } else { val(E::Null, Ty::Bot) });
                    };
                    let (el, rk) = match self.c.r(&row) {
                        Ty::List(e, _) => ((*e).clone(), v),
                        Ty::Str => (Ty::Str, v),
                        Ty::Tuple(ts) if ts.len() == 2 => {
                            // Pairs come apart into two typed columns only when both match.
                            if !ts.iter().all(|t| self.c.eqv(t, &ts[0])) {
                                return Some(self.no(sp, "`zip(*pairs)` with mixed types is not compiled"));
                            }
                            return Some(self.no(sp, "`zip(*pairs)` is not compiled"));
                        }
                        Ty::Var(_) | Ty::Bot => return Some(val(E::Null, Ty::Bot)),
                        _ => return Some(self.no(sp, "`zip(*x)` needs rows")),
                    };
                    let inner = vtuple(el);
                    let id = self.tid(&inner);
                    let t = Ty::List(Rc::new(inner), LK::Iter);
                    let id2 = self.tid(&t);
                    return Some(val(rt("transpose", vec![rk.e, E::I(id as i64), E::I(id2 as i64)]), t));
                }
                let mut st = vec![];
                if b == "range" {
                    // A range as a value is just its numbers.
                    let vs: Vec<E> = a
                        .iter()
                        .map(|x| {
                            let v = self.expr(x, None);
                            let e = self.index_int(v, x.span);
                            self.temp(e, Rep::I, &mut st)
                        })
                        .collect();
                    let it = self.range(vs, &mut st);
                    let r = self.gather(it, "list", None, st, sp, addr);
                    // Printing one shows `range(...)`, so keep it from being mistaken for a list.
                    return Some(match self.c.r(&r.t) {
                        Ty::List(e, _) => val(r.e, Ty::List(e, LK::Iter)),
                        t => val(r.e, t),
                    });
                }
                let it = self.iter_call(b, a, kw, sp, addr, &mut st);
                let r = self.gather(it, "iter", None, st, sp, addr);
                self.ahead(r, a, sp, addr)
            }
            "functools.reduce" if a.len() >= 2 => {
                let mut st = vec![];
                let f = self.callee(&a[0], 2, &mut st);
                let xs = self.expr(&a[1], None);
                let xs = self.as_list(xs, sp, addr, &mut st);
                let xs = self.hold(xs, &mut st);
                let Ty::List(el, _) = self.c.r(&xs.t) else { return Some(val(E::Null, Ty::Bot)) };
                let acc = self.site(addr, 0);
                let l0 = self.local(Rep::I);
                let init = match a.get(2) {
                    Some(x) => {
                        st.push(St::Let(l0, E::I(0)));
                        self.expr(x, None)
                    }
                    None => {
                        st.push(St::Let(l0, E::I(1)));
                        let bad = rt("fail", vec![E::I(self.cs.exc("TypeError") as i64), E::S("reduce() of empty iterable with no initial value".into())]);
                        st.push(St::If(E::ListLen(bx(xs.e.clone())), vec![], vec![St::Do(bad)]));
                        val(E::ListGet(bx(xs.e.clone()), bx(E::I(0)), self.rep(&el), true), (*el).clone())
                    }
                };
                self.flow(&init.t, &acc, sp);
                let r = self.rep(&acc);
                let l = self.local(r);
                let at = st.len();
                st.push(St::Do(E::Null));
                let cur = self.c.r(&acc);
                if cur == Ty::Num {
                    self.unsup(sp, "`reduce` mixes ints and floats");
                }
                let x = val(E::ListGet(bx(xs.e.clone()), bx(E::L(l0)), self.rep(&el), true), (*el).clone());
                let v = self.call_vals(&f, vec![val(E::L(l), cur), x], vec![], sp, addr);
                let e = self.coerce(v, &acc, sp);
                st[at] = St::Let(l, self.conv(init, &acc, sp));
                self.fx.nloop += 1;
                st.push(St::Loop(
                    self.fx.nloop,
                    Some(E::CmpI(Cc::Lt, bx(E::L(l0)), bx(E::ListLen(bx(xs.e))))),
                    vec![St::Let(l, e)],
                    vec![St::Let(l0, E::BinI(IOp::AddW, bx(E::L(l0)), bx(E::I(1))))],
                ));
                let t = self.c.r(&acc);
                val(block(st, E::L(l)), t)
            }
            "next" if !a.is_empty() => {
                if let EK::Comp(CompKind::Gen, ..) = &a[0].k {
                    // First match, without running the rest.
                    let mut st = vec![];
                    let t = self.site(addr, 0);
                    let def = a.get(1).map(|d| self.expr(d, None));
                    if let Some(d) = &def {
                        self.flow(&d.t, &t, sp);
                    }
                    let it = self.iter(&a[0], &mut st);
                    let (out, mut head) = (it.head, vec![]);
                    let v = self.item_val(it.item, &mut head);
                    self.flow(&v.t, &t, sp);
                    let r = self.rep(&t);
                    let (l, ok) = (self.local(r), self.local(Rep::I));
                    st.push(St::Let(ok, E::I(0)));
                    let v = self.conv(v, &t, sp);
                    self.fx.nloop += 1;
                    let id = self.fx.nloop;
                    let body = guard(out, it.guards, then(head, vec![St::Let(l, v), St::Let(ok, E::I(1)), St::Break(id)]));
                    st.push(St::Loop(id, it.cond, body, it.step));
                    let miss = match def {
                        Some(d) => St::Let(l, self.conv(d, &t, sp)),
                        None => St::Do(rt("fail", vec![E::I(self.cs.exc("StopIteration") as i64), E::S("".into())])),
                    };
                    st.push(St::If(E::L(ok), vec![], vec![miss]));
                    let t = self.c.r(&t);
                    return Some(val(block(st, E::L(l)), t));
                }
                return None;
            }
            "super" => self.no(sp, "`super()` is used without a method"),
            "type" => self.no(sp, "it uses a type as a value"),
            _ => return None,
        })
    }

    fn maxlen(&mut self, v: Val, m: Option<&Expr>, mut st: Vec<St>) -> Val {
        let Some(m) = m else { return Val { e: block(st, v.e), ..v } };
        let n = self.expr(m, None);
        if self.c.r(&n.t) == Ty::None {
            return Val { e: block(st, v.e), ..v };
        }
        let n = self.index_int(n, m.span);
        let v = self.hold(v, &mut st);
        st.push(St::Do(rt("deque_max", vec![v.e.clone(), n])));
        Val { e: block(st, v.e), ..v }
    }

    /// Add up occurrences (or another mapping's counts).
    fn count(&mut self, d: E, kt: &Ty, x: &Expr, sign: i64, st: &mut Vec<St>) {
        let direct = matches!(x.k, EK::Name(..) | EK::Attr(..) | EK::Dict(_));
        let v = if direct { Some(self.expr(x, None)) } else { None };
        if let Some(Ty::Dict(k, dv, _)) = v.as_ref().map(|v| self.c.r(&v.t)) {
            self.c.unify(&k, kt);
            self.flow(&dv, &Ty::Int, x.span);
            st.push(St::Do(rt("counter_upd", vec![d, v.unwrap().e, E::I(sign)])));
            return;
        }
        let it = match v {
            Some(v) => self.iter_val(v, x.span, x as *const _ as usize, st),
            None => self.iter(x, st),
        };
        let (out, mut head) = (it.head, vec![]);
        let v = self.item_val(it.item, &mut head);
        self.key_ok(&v.t, x.span);
        let k = self.slot(v, kt, x.span);
        let body = guard(out, it.guards, then(head, vec![St::Do(rt("counter_add", vec![d, k, E::I(sign)]))]));
        self.fx.nloop += 1;
        st.push(St::Loop(self.fx.nloop, it.cond, body, it.step));
    }

    /// Finish `list(...)`, `sorted(...)`, `set(...)` and friends.
    fn gather(&mut self, it: It, b: &str, how: Option<(Option<Callee>, E)>, mut st: Vec<St>, sp: Span, addr: usize) -> Val {
        let el = self.site(addr, 0);
        if matches!(b, "set" | "frozenset") {
            let t = Ty::Set(Rc::new(el.clone()), b == "frozenset");
            let l = self.local(Rep::P);
            let at = st.len();
            st.push(St::Do(E::Null));
            let (out, mut head) = (it.head, vec![]);
            let v = self.item_val(it.item, &mut head);
            self.key_ok(&v.t, sp);
            let v = self.slot(v, &el, sp);
            let body = guard(out, it.guards, then(head, vec![St::Do(rt("dict_set", vec![E::L(l), v, E::I(0)]))]));
            self.fx.nloop += 1;
            st.push(St::Loop(self.fx.nloop, it.cond, body, it.step));
            let id = self.tid(&t);
            st[at] = St::Let(l, rt("dict_new", vec![E::I(id as i64)]));
            return val(block(st, E::L(l)), t);
        }
        let k = match b {
            "tuple" => LK::Tuple,
            "iter" => LK::Iter,
            "collections.deque" => LK::Deque,
            _ => LK::List,
        };
        let l = self.collect(it, &el, sp, &mut st);
        let t = Ty::List(Rc::new(el), k);
        let mut l = val(l.e, t.clone());
        if k != LK::List {
            // Same storage under another type id.
            let id = self.tid(&t);
            l = val(rt("list_tag", vec![l.e, E::I(id as i64)]), t);
        }
        if b == "sorted" {
            let (key, rev) = how.unwrap_or((None, E::I(0)));
            l = self.sorted(l, key, rev, &mut st, sp, addr);
        }
        Val { e: block(st, l.e), ..l }
    }

    /// Sort a list we own, in place.
    fn sorted(&mut self, l: Val, key: Option<Callee>, rev: E, st: &mut Vec<St>, sp: Span, addr: usize) -> Val {
        let l = self.freeze(l, st);
        let Ty::List(el, _) = self.c.r(&l.t) else { return l };
        match key {
            None => {
                self.orderable(&el, sp);
                st.push(St::Do(rt("sort", vec![l.e.clone(), rev])));
            }
            Some(Callee::Builtin(b)) if &*b == "functools.cmp_to_key" => {
                self.unsup(sp, "`cmp_to_key` is not compiled");
            }
            Some(c) => {
                let kt = self.site(addr, 42);
                let it = self.iter_val(l.clone(), sp, addr, st);
                let mut head = it.head;
                let v = self.item_val(it.item, &mut head);
                let k = self.call_vals(&c, vec![v], vec![], sp, addr + 1);
                let k = self.freeze(k, &mut head);
                let ks = self.collect(
                    It { cond: it.cond, head, guards: it.guards, item: Item::Val(k), step: it.step, plain: false, len: it.len },
                    &kt,
                    sp,
                    st,
                );
                self.orderable(&kt, sp);
                st.push(St::Do(rt("sort_by", vec![l.e.clone(), ks.e, rev])));
            }
        }
        l
    }
    fn orderable(&mut self, t: &Ty, sp: Span) {
        match self.c.r(t) {
            Ty::Int | Ty::Float | Ty::Num | Ty::Bool | Ty::Str | Ty::Var(_) | Ty::Bot => {}
            // Later parts are only compared when the earlier ones are equal.
            Ty::Tuple(v) => v.iter().take(1).for_each(|t| self.orderable(t, sp)),
            Ty::List(e, _) => self.orderable(&e, sp),
            Ty::Class(c) => {
                let k = &self.cs.v[c as usize];
                if !k.ordered && self.cs.method(c, "__lt__").is_none() {
                    let n = k.name.clone();
                    self.push(
                        Diag::err("E423", sp, format!("`{n}` objects have no order"))
                            .hint(format!("pass `key=`, or add `__lt__` to `{n}`")),
                    );
                }
            }
            Ty::Any | Ty::Union(_) => {}
            t => {
                let t = self.show(&t);
                self.err("E423", sp, format!("{t} values have no order"))
            }
        }
    }

    fn sum(&mut self, it: It, start: Val, mut st: Vec<St>, sp: Span, addr: usize) -> Val {
        let (out, mut head) = (it.head, vec![]);
        let v = self.item_val(it.item, &mut head);
        let (vt, s) = (self.c.r(&v.t), self.c.r(&start.t));
        self.fx.nloop += 1;
        let id = self.fx.nloop;
        if matches!(vt, Ty::Float | Ty::Num) && matches!(s, Ty::Int | Ty::Float) || vt == Ty::Int && s == Ty::Float {
            // CPython keeps the rounding error of float sums and adds it back at the end.
            let (acc, c, any, x, t) = (self.local(Rep::F), self.local(Rep::F), self.local(Rep::I), self.local(Rep::F), self.local(Rep::F));
            let n0 = self.numness(&start);
            let nv = if vt == Ty::Num { self.numness(&v) } else if vt == Ty::Int { E::I(3) } else { E::I(0) };
            let s0 = self.conv(start, &Ty::Num, sp);
            let xv = self.conv(v, &Ty::Num, sp);
            st.extend([St::Let(acc, s0), St::Let(c, E::F(0.0)), St::Let(any, n0)]);
            let sum = |a: u32, b: u32| E::BinF(FOp::Add, bx(E::L(a)), bx(E::L(b)));
            let fix = |a: u32, b: u32| E::BinF(FOp::Add, bx(E::L(c)), bx(E::BinF(FOp::Add, bx(E::BinF(FOp::Sub, bx(E::L(a)), bx(E::L(t)))), bx(E::L(b)))));
            head.extend([St::Let(x, xv), St::Let(any, both(E::L(any), nv)), St::Let(t, sum(acc, x))]);
            let body = vec![
                St::If(
                    E::CmpF(Cc::Ge, bx(E::AbsF(bx(E::L(acc)))), bx(E::AbsF(bx(E::L(x))))),
                    vec![St::Let(c, fix(acc, x))],
                    vec![St::Let(c, fix(x, acc))],
                ),
                St::Let(acc, E::L(t)),
            ];
            let body = guard(out, it.guards, then(head, body));
            st.push(St::Loop(id, it.cond, body, it.step));
            st.push(St::Let(acc, rt("sum_end", vec![E::L(acc), E::L(c)])));
            return if vt == Ty::Float && s == Ty::Float || s == Ty::Float {
                val(block(st, E::L(acc)), Ty::Float)
            } else {
                Val { e: block(st, E::ChkN(bx(E::L(acc)))), t: Ty::Num, n: Some(bx(E::L(any))) }
            };
        }
        let acc = self.site(addr, 0);
        self.flow(&s, &acc, sp);
        let cur = self.c.r(&acc);
        let r = self.rep(&acc);
        let l = self.local(r);
        let at = st.len();
        st.push(St::Do(E::Null));
        let x = self.bin(Op::Add, val(E::L(l), cur.clone()), v, sp, addr + 1);
        let e = self.coerce(x, &acc, sp);
        if self.c.r(&acc) == Ty::Num {
            self.unsup(sp, "`sum` mixes ints and floats");
        }
        st[at] = St::Let(l, self.conv(start, &acc, sp));
        let body = guard(out, it.guards, then(head, vec![St::Let(l, e)]));
        st.push(St::Loop(id, it.cond, body, it.step));
        let t = self.c.r(&acc);
        val(block(st, E::L(l)), t)
    }

    /// `min`/`max` over an iterator.
    fn best(&mut self, min: bool, it: It, key: Option<Callee>, def: Option<Val>, mut st: Vec<St>, sp: Span, addr: usize) -> Val {
        let (out, mut head) = (it.head, vec![]);
        let v = self.item_val(it.item, &mut head);
        let v = self.freeze(v, &mut head);
        let k = key.map(|c| {
            let k = self.call_vals(&c, vec![v.clone()], vec![], sp, addr + 1);
            self.freeze(k, &mut head)
        });
        let kv = k.clone().unwrap_or(v.clone());
        self.orderable(&kv.t, sp);
        let (vt, kt) = (self.c.r(&v.t), self.c.r(&kv.t));
        let (rv, rk) = (self.rep(&vt), self.rep(&kt));
        let bv = self.local(rv);
        let bk = if k.is_some() { self.local(rk) } else { bv };
        let have = self.local(Rep::I);
        st.push(St::Let(have, E::I(0)));
        let nf = (vt == Ty::Num).then(|| self.local(Rep::I));
        let better = self.compare(if min { CmpOp::Lt } else { CmpOp::Gt }, kv.clone(), val(E::L(bk), kt), sp);
        let mut take = vec![St::Let(bv, v.e.clone()), St::Let(have, E::I(1))];
        if k.is_some() {
            take.push(St::Let(bk, kv.e));
        }
        if let Some(f) = nf {
            take.push(St::Let(f, self.numness(&v)));
        }
        self.fx.nloop += 1;
        let body = guard(out, it.guards, then(head, vec![St::If(or(not(E::L(have)), better), take, vec![])]));
        st.push(St::Loop(self.fx.nloop, it.cond, body, it.step));
        let res = Val { e: E::L(bv), t: vt, n: nf.map(|f| bx(E::L(f))) };
        match def {
            None => {
                let m = format!("{}() iterable argument is empty", if min { "min" } else { "max" });
                let bad = rt("fail", vec![E::I(self.cs.exc("ValueError") as i64), E::S(m.into())]);
                st.push(St::If(E::L(have), vec![], vec![St::Do(bad)]));
                Val { e: block(st, res.e), ..res }
            }
            Some(d) => {
                let t = self.site(addr, 43);
                let mut first = vec![];
                let d = self.eager(d, &mut first);
                st.splice(0..0, first);
                let r = self.pick2(E::L(have), res, d, &t, sp);
                Val { e: block(st, r.e), ..r }
            }
        }
    }

    // ------------------------------------------------------------ builtins on values

    pub fn builtin(&mut self, b: &str, mut a: Vec<Val>, kw: Kw, sp: Span, addr: usize) -> Val {
        use Ty::*;
        if a.iter().any(|v| !self.c.known(&v.t)) {
            return val(E::Null, Bot);
        }
        let n = a.len();
        let t0 = a.first().map_or(None, |v| self.c.r(&v.t));
        // Optional numbers and text: assume the value is there, and check.
        if n > 0 && matches!(b, "int" | "float" | "len" | "abs" | "round" | "ord" | "chr") {
            if let Union(_) = &t0 {
                if self.c.has_none(&t0) {
                    let o = self.c.without(&t0, |x| *x == None);
                    if !matches!(o, Union(_)) {
                        self.push(Diag::warn("W401", sp, format!("`{b}` may get None")).hint("check for None first"));
                        a[0] = self.unwrap(a[0].e.clone(), &o, true);
                        return self.builtin(b, a, kw, sp, addr);
                    }
                }
            }
        }
        let kwv = |k: &str| kw.iter().find(|x| &*x.0 == k).map(|x| x.1.clone());
        macro_rules! bad {
            () => {{
                if t0 == Any {
                    return self.no(sp, "it hands a builtin something it knows nothing about");
                }
                let t = self.show(&t0);
                self.err("E435", sp, format!("`{b}` does not take {t}"));
                return val(E::Null, Bot);
            }};
        }
        if n == 0 {
            match b {
                "int" => return val(E::I(0), Int),
                "float" => return val(E::F(0.0), Float),
                "str" => return val(E::S("".into()), Str),
                "bool" => return val(E::I(0), Bool),
                "list" | "tuple" | "set" | "dict" | "frozenset" | "collections.deque" | "collections.Counter" => {
                    let (x, y) = (self.site(addr, 0), self.site(addr, 1));
                    let (t, f) = match b {
                        "list" => (list(x), "list_new"),
                        "tuple" => (tuple(vec![]), ""),
                        "collections.deque" => (List(Rc::new(x), LK::Deque), "list_new"),
                        "set" => (set(x), "dict_new"),
                        "frozenset" => (Set(Rc::new(x), true), "dict_new"),
                        "dict" => (dict(x, y), "dict_new"),
                        _ => (Dict(Rc::new(x), Rc::new(Int), DKind::Counter), "counter_new"),
                    };
                    let id = self.tid(&t);
                    let e = match f {
                        "" => E::Obj(id, vec![]),
                        "list_new" => rt(f, vec![E::I(id as i64), E::I(0)]),
                        _ => rt(f, vec![E::I(id as i64)]),
                    };
                    let mut v = val(e, t);
                    if let (Some(m), "collections.deque") = (kwv("maxlen"), b) {
                        let mut st = vec![];
                        v = self.freeze(v, &mut st);
                        if m.t != None {
                            st.push(St::Do(rt("deque_max", vec![v.e.clone(), m.e])));
                        }
                        v.e = block(st, v.e);
                    }
                    return v;
                }
                "input" => return val(rt("input", vec![]), Str),
                "exit" | "quit" | "sys.exit" => {
                    let e = rt("exit", vec![E::I(0)]);
                    self.fx.env.dead = true;
                    return val(e, None);
                }
                "random.random" => return val(rt("rand", vec![]), Float),
                "random.seed" => {
                    self.unsup(sp, "it seeds `random` from the clock");
                    return val(E::Null, None);
                }
                "time.time" => return val(rt("now", vec![E::I(1)]), Float),
                "time.perf_counter" | "time.monotonic" => return val(rt("now", vec![E::I(0)]), Float),
                "sys.stdin.read" => return val(rt("stdin_all", vec![]), Str),
                "sys.stdin.readline" => return val(rt("stdin_line", vec![]), Str),
                "sys.stdin.readlines" | "sys.stdin" => return val(rt("lines_keep", vec![rt("stdin_all", vec![])]), list(Str)),
                "sys.stdout.flush" => return val(rt("flush", vec![]), None),
                "len" | "abs" | "round" | "ord" | "chr" | "sum" | "min" | "max" | "sorted" | "reversed" | "enumerate" | "range" | "any" | "all" | "repr" | "iter" | "next" | "map"
                | "filter" | "divmod" | "pow" | "bin" | "hex" | "oct" | "isinstance" | "open" | "hash" | "id" | "callable" | "getattr" | "setattr" | "hasattr" => {
                    self.err("E431", sp, format!("`{b}` needs an argument"));
                    return val(E::Null, Bot);
                }
                _ => return self.no(sp, &format!("`{b}` is not compiled")),
            }
        }
        let mut it = a.into_iter();
        let x = it.next().unwrap();
        let mut y = it.next();
        let z = it.next();
        match b {
            "divmod" | "pow" | "round" | "abs" | "int" | "float" | "math.floor" | "math.ceil" | "math.trunc" if matches!(&t0, Class(c) if self.cs.method(*c, &format!("__{}__", b.trim_start_matches("math."))).is_some()) => {
                let n = format!("__{}__", b.trim_start_matches("math."));
                self.method(x, &n, y.into_iter().chain(z).collect(), vec![], sp, addr)
            }
            "len" => match &t0 {
                Str => val(E::Load(bx(x.e), 24, Rep::I), Int),
                List(..) => val(E::ListLen(bx(x.e)), Int),
                Dict(..) | Set(..) => val(E::Load(bx(x.e), 24, Rep::I), Int),
                Tuple(t) => val(E::Block(vec![St::Do(x.e)], bx(E::I(t.len() as i64))).simple(), Int),
                Class(_) => self.method(x, "__len__", vec![], vec![], sp, addr),
                Any | Union(_) => val(rt("dyn_len", vec![x.e]), Int),
                _ => bad!(),
            },
            "abs" => match &t0 {
                Int | Bool => val(rt("abs", vec![x.e]), Int),
                Float | Num => {
                    let n = x.n.clone();
                    Val { e: E::AbsF(bx(x.e)), t: t0, n }
                }
                Class(_) => self.method(x, "__abs__", vec![], vec![], sp, addr),
                _ => bad!(),
            },
            "int" => match &t0 {
                Int => x,
                Bool => val(x.e, Int),
                Float | Num => val(rt("flt_int", vec![x.e]), Int),
                Str => {
                    let base = y.or(kwv("base")).map_or(E::I(10), |v| v.e);
                    val(rt("str_int", vec![x.e, base]), Int)
                }
                Any | Union(_) => val(rt("dyn_to_int", vec![x.e]), Int),
                Class(_) => self.method(x, "__int__", vec![], vec![], sp, addr),
                _ => bad!(),
            },
            "float" => match &t0 {
                Int | Bool => val(E::I2F(bx(x.e)), Float),
                Float | Num => val(x.e, Float),
                Str => val(rt("str_flt", vec![x.e]), Float),
                Any | Union(_) => val(rt("dyn_to_flt", vec![x.e]), Float),
                Class(_) => self.method(x, "__float__", vec![], vec![], sp, addr),
                _ => bad!(),
            },
            "str" => {
                let e = self.to_str(x, sp);
                val(e, Str)
            }
            "repr" => {
                let e = self.to_repr(x, sp);
                val(e, Str)
            }
            "bool" => {
                let e = self.truth(x, sp);
                val(e, Bool)
            }
            "ord" if t0 == Str => match x.e {
                // `ord(s[i])` needs no one-character string.
                E::Rt("str_at", mut v) => {
                    let i = v.pop().unwrap();
                    val(E::StrCode(bx(v.pop().unwrap()), bx(i)), Int)
                }
                e => val(rt("ord", vec![e]), Int),
            },
            "chr" if matches!(t0, Int | Bool) => val(rt("chr", vec![x.e]), Str),
            "hash" => {
                self.key_ok(&t0, sp);
                let id = self.tid(&t0);
                let e = self.bits(x.e, &t0);
                val(rt("hash", vec![e, E::I(id as i64)]), Int)
            }
            "round" => {
                let nd = y.or(kwv("ndigits")).filter(|v| v.t != None);
                match (&t0, nd) {
                    (Int | Bool, Option::None) => val(x.e, Int),
                    (Int | Bool, Some(d)) => val(rt("round_int", vec![x.e, d.e]), Int),
                    (Float | Num, Option::None) => val(rt("round0", vec![x.e]), Int),
                    (Float | Num, Some(d)) => {
                        let n = x.n.clone();
                        Val { e: rt("round_n", vec![x.e, d.e]), t: t0, n }
                    }
                    _ => bad!(),
                }
            }
            "divmod" if y.is_some() => {
                let mut st = vec![];
                let x = self.freeze(x, &mut st);
                let y = self.freeze(y.unwrap(), &mut st);
                let q = self.bin(Op::FloorDiv, x.clone(), y.clone(), sp, addr);
                let q = self.freeze(q, &mut st);
                let r = self.bin(Op::Mod, x, y, sp, addr);
                let t = self.make_tuple(vec![q, r]);
                Val { e: block(st, t.e), ..t }
            }
            "pow" if z.is_some() => {
                let (y, z) = (y.unwrap(), z.unwrap());
                for v in [&x, &y, &z] {
                    self.flow(&v.t, &Int, sp);
                }
                val(rt("pow_mod", vec![x.e, y.e, z.e]), Int)
            }
            "pow" if y.is_some() => self.bin(Op::Pow, x, y.unwrap(), sp, addr),
            "operator.add" | "operator.sub" | "operator.mul" if y.is_some() => {
                let op = match b {
                    "operator.add" => Op::Add,
                    "operator.sub" => Op::Sub,
                    _ => Op::Mul,
                };
                self.bin(op, x, y.unwrap(), sp, addr)
            }
            "min" | "max" if y.is_some() => {
                let mut st = vec![];
                let t = self.site(addr, 0);
                let mut acc = self.freeze(x, &mut st);
                let mut rest = vec![y.take().unwrap()];
                rest.extend(z);
                rest.extend(it);
                let rest: Vec<Val> = rest.into_iter().map(|v| self.freeze(v, &mut st)).collect();
                for v in rest {
                    let c = self.compare(if b == "min" { CmpOp::Lt } else { CmpOp::Gt }, v.clone(), acc.clone(), sp);
                    acc = self.pick2(c, v, acc, &t, sp);
                    acc = self.freeze(acc, &mut st);
                }
                Val { e: block(st, acc.e), ..acc }
            }
            "bin" | "hex" | "oct" if matches!(t0, Int | Bool) => {
                val(rt("radix", vec![x.e, E::I(if b == "bin" { 2 } else if b == "hex" { 16 } else { 8 })]), Str)
            }
            "format" => {
                let s = y.map_or(E::S("".into()), |v| v.e);
                let e = self.format(x, s, sp);
                val(e, Str)
            }
            "callable" => val(E::I(matches!(t0, Fn(_)) as i64), Bool),
            "input" => {
                let p = self.to_str(x, sp);
                val(E::Block(vec![St::Do(rt("print", vec![p]))], bx(rt("input", vec![]))), Str)
            }
            "next" => match &t0 {
                List(el, LK::Iter) => {
                    let r = self.rep(el);
                    let e = rt("list_popleft", vec![x.e.clone()]);
                    let v = val(self.from_bits(e, el), self.c.r(el));
                    let _ = r;
                    match y {
                        Some(d) => {
                            let mut st = vec![];
                            let l = self.temp(x.e, Rep::P, &mut st);
                            let d = self.eager(d, &mut st);
                            let v = val(self.from_bits(rt("list_popleft", vec![l.clone()]), el), self.c.r(el));
                            let t = self.site(addr, 0);
                            let r = self.pick2(E::CmpI(Cc::Ne, bx(E::ListLen(bx(l))), bx(E::I(0))), v, d, &t, sp);
                            Val { e: block(st, r.e), ..r }
                        }
                        Option::None => {
                            let mut st = vec![];
                            let l = self.temp(x.e, Rep::P, &mut st);
                            let bad = rt("fail", vec![E::I(self.cs.exc("StopIteration") as i64), E::S("".into())]);
                            st.push(St::If(E::ListLen(bx(l.clone())), vec![], vec![St::Do(bad)]));
                            let e = self.from_bits(rt("list_popleft", vec![l]), el);
                            val(block(st, e), v.t)
                        }
                    }
                }
                Class(_) => self.method(x, "__next__", vec![], vec![], sp, addr),
                _ => self.no(sp, "`next` on this value is not compiled"),
            },
            "iter" => {
                let mut st = vec![];
                let it = self.iter_val(x, sp, addr, &mut st);
                self.gather(it, "iter", Option::None, st, sp, addr)
            }
            "list" | "tuple" | "set" | "frozenset" | "sorted" | "collections.deque" => {
                if b == "tuple" && matches!(t0, Tuple(_)) {
                    return x;
                }
                let mut st = vec![];
                let it = self.iter_val(x, sp, addr, &mut st);
                self.gather(it, b, Option::None, st, sp, addr)
            }
            "sum" => {
                let mut st = vec![];
                let it = self.iter_val(x, sp, addr, &mut st);
                self.sum(it, y.unwrap_or(val(E::I(0), Int)), st, sp, addr)
            }
            "min" | "max" => {
                let mut st = vec![];
                let it = self.iter_val(x, sp, addr, &mut st);
                self.best(b == "min", it, Option::None, Option::None, st, sp, addr)
            }
            "range" => {
                let mut st = vec![];
                let mut v = vec![x.e];
                v.extend(y.map(|y| y.e));
                v.extend(z.map(|y| y.e));
                let v = v.into_iter().map(|e| self.temp(e, Rep::I, &mut st)).collect();
                let it = self.range(v, &mut st);
                self.gather(it, "iter", Option::None, st, sp, addr)
            }
            "print" => {
                let s = self.to_str(x, sp);
                val(E::Block(vec![St::Do(rt("print", vec![s])), St::Do(rt("print", vec![E::S("\n".into())]))], bx(E::Null)), None)
            }
            "exit" | "quit" | "sys.exit" => {
                let e = match &t0 {
                    Int => rt("exit", vec![x.e]),
                    None => rt("exit", vec![E::I(0)]),
                    _ => return self.no(sp, "it exits with a message"),
                };
                self.fx.env.dead = true;
                val(e, None)
            }
            "open" => {
                let m = y.or(kwv("mode")).map_or(E::S("r".into()), |v| v.e);
                self.flow(&t0, &Str, sp);
                val(rt("open", vec![x.e, m]), File)
            }
            "random.getrandbits" => val(rt("randbits", vec![x.e]), Int),
            "random.seed" => match &t0 {
                Int => val(rt("seed", vec![x.e]), None),
                _ => self.no(sp, "this seed is not compiled"),
            },
            "time.sleep" => {
                let e = self.conv(x, &Num, sp);
                val(rt("sleep", vec![e]), None)
            }
            "sys.stdout.write" => {
                let mut st = vec![];
                let x = self.hold(x, &mut st);
                st.push(St::Do(rt("print", vec![x.e.clone()])));
                val(block(st, E::Load(bx(x.e), 24, Rep::I)), Int)
            }
            "sys.setrecursionlimit" => val(E::Null, None),
            "json.loads" => val(rt("json_loads", vec![x.e]), Any),
            "json.dumps" => {
                let mut ind = E::I(-1);
                let mut flags = 2;
                for (k, v) in kw {
                    match (&*k, v.e) {
                        ("indent", E::I(i)) => ind = E::I(i),
                        ("indent", E::Null) => {}
                        ("sort_keys", E::I(i)) => flags |= i,
                        ("ensure_ascii", E::I(0)) => flags &= !2,
                        ("ensure_ascii", E::I(_)) => {}
                        _ => return self.no(sp, "this `json.dumps` option is not compiled"),
                    }
                }
                let id = self.tid(&t0);
                let e = self.bits(x.e, &t0);
                val(rt("json_dumps", vec![e, E::I(id as i64), ind, E::I(flags)]), Str)
            }
            "copy.copy" => match &t0 {
                List(..) => val(rt("list_copy", vec![x.e]), t0),
                Dict(..) | Set(..) => val(rt("dict_copy", vec![x.e]), t0),
                Int | Float | Str | Bool | None => x,
                _ => self.no(sp, "copying this is not compiled"),
            },
            "copy.deepcopy" => {
                if matches!(self.rep(&t0), Rep::I | Rep::F) || t0 == Str {
                    return x;
                }
                val(rt("deepcopy", vec![x.e]), t0)
            }
            "os.path.exists" => val(rt("exists", vec![x.e]), Bool),
            "os.getenv" => {
                let g = val(rt("getenv", vec![x.e]), Union(Rc::new(vec![Str, None])));
                match y {
                    Option::None => g,
                    Some(d) => {
                        let mut st = vec![];
                        let g = self.freeze(g, &mut st);
                        let d = self.eager(d, &mut st);
                        let t = self.site(addr, 0);
                        let r = self.pick2(E::CmpI(Cc::Ne, bx(g.e.clone()), bx(E::Null)), val(g.e, Str), d, &t, sp);
                        Val { e: block(st, r.e), ..r }
                    }
                }
            }
            _ if crate::prelude::exc_base(b).is_some() => {
                let c = self.cs.exc(b);
                let mut v = vec![x];
                v.extend(y);
                v.extend(z);
                self.construct(c, v, kw, sp)
            }
            "math.fsum" | "math._norm" if matches!(&t0, List(e, LK::List | LK::Iter) if self.c.r(e) == Float) => val(rt("fsum", vec![x.e, E::I((b == "math._norm") as i64)]), Float),
            _ if b.starts_with("math.") => {
                let f = &b[5..];
                if matches!((f, &t0), ("floor" | "ceil" | "trunc", Int | Bool)) {
                    return val(x.e, Int);
                }
                if !matches!(t0, Int | Bool | Float | Num) {
                    bad!();
                }
                let num = |v: Val| match v.t {
                    Int | Bool => E::I2F(bx(v.e)),
                    _ => v.e,
                };
                let x = Val { t: t0.clone(), ..x };
                if let Some(mut y) = y {
                    y.t = self.c.r(&y.t);
                    let Some(k) = MATH2.iter().position(|m| *m == f) else { return self.no(sp, "this math function is not compiled") };
                    return val(rt("math2", vec![E::I(k as i64), num(x), num(y)]), Float);
                }
                let Some(k) = MATH1.iter().position(|m| *m == f) else { return self.no(sp, "this math function is not compiled") };
                match f {
                    "sqrt" => val(rt("sqrt", vec![num(x)]), Float),
                    "fabs" => val(E::AbsF(bx(num(x))), Float),
                    "floor" | "ceil" | "trunc" => val(rt("fround", vec![E::I(k as i64), num(x)]), Int),
                    "isnan" | "isinf" | "isfinite" => val(rt("ftest", vec![E::I(k as i64), num(x)]), Bool),
                    _ => val(rt("math1", vec![E::I(k as i64), num(x)]), Float),
                }
            }
            _ => {
                if matches!(b, "ord" | "chr" | "bin" | "hex" | "oct") && !matches!(t0, Any | Union(_)) {
                    bad!();
                }
                self.no(sp, &format!("`{b}` is not compiled for this"))
            }
        }
    }

    // ------------------------------------------------------------ methods

    /// Methods whose arguments are better seen as expressions.
    fn method_expr(&mut self, v: &Val, n: &str, a: &[Expr], kw: &[(Rc<str>, Expr)], sp: Span, addr: usize) -> Option<Val> {
        let find = |n: &str| kw.iter().find(|k| &*k.0 == n).map(|k| &k.1);
        let mut st = vec![];
        let none = |st: Vec<St>| Some(val(block(st, E::Null), Ty::None));
        match (self.c.r(&v.t), n) {
            (Ty::List(el, k), "append" | "appendleft") if a.len() == 1 => {
                let l = self.hold(v.clone(), &mut st);
                let w = self.c.known(&el).then(|| (*el).clone());
                let x = self.expr(&a[0], w.as_ref());
                let x = self.slot(x, &el, sp);
                st.push(match (k, n) {
                    (LK::Deque, "append") => St::Do(rt("deque_push", vec![l.e, x])),
                    (LK::Deque, _) => St::Do(rt("deque_pushleft", vec![l.e, x])),
                    _ => St::Push(l.e, x),
                });
                none(st)
            }
            (Ty::List(el, k), "extend") if a.len() == 1 => {
                let l = self.hold(v.clone(), &mut st);
                self.extend(l.clone(), &a[0], &el, &mut st);
                if k == LK::Deque {
                    st.push(St::Do(rt("deque_trim", vec![l.e])));
                }
                none(st)
            }
            (Ty::List(_, LK::List), "sort") => {
                let key = match find("key") {
                    Some(Expr { k: EK::None, .. }) | None => None,
                    Some(k) => Some(self.callee(k, 1, &mut st)),
                };
                let rev = match find("reverse") {
                    Some(r) => self.cond(r),
                    None => E::I(0),
                };
                self.sorted(v.clone(), key, rev, &mut st, sp, addr);
                none(st)
            }
            (Ty::Set(el, false), "update") => {
                let l = self.hold(v.clone(), &mut st);
                for x in a {
                    let it = self.iter(x, &mut st);
                    let (out, mut head) = (it.head, vec![]);
                    let k = self.item_val(it.item, &mut head);
                    self.key_ok(&k.t, sp);
                    let k = self.slot(k, &el, sp);
                    let body = guard(out, it.guards, then(head, vec![St::Do(rt("dict_set", vec![l.e.clone(), k, E::I(0)]))]));
                    self.fx.nloop += 1;
                    st.push(St::Loop(self.fx.nloop, it.cond, body, it.step));
                }
                none(st)
            }
            (Ty::Dict(k, _, DKind::Counter), "update" | "subtract") if a.len() == 1 => {
                let l = self.hold(v.clone(), &mut st);
                self.count(l.e, &k, &a[0], if n == "update" { 1 } else { -1 }, &mut st);
                none(st)
            }
            (Ty::Dict(_, dv, _), "setdefault") if a.len() == 2 => {
                let l = self.hold(v.clone(), &mut st);
                let Ty::Dict(k, ..) = self.c.r(&v.t) else { unreachable!() };
                let kv = self.expr(&a[0], None);
                self.key_ok(&kv.t, sp);
                let kb = self.slot(kv, &k, sp);
                let w = self.c.known(&dv).then(|| (*dv).clone());
                let x = self.expr(&a[1], w.as_ref());
                let x = self.slot(x, &dv, sp);
                let t = self.c.r(&dv);
                let e = self.from_bits(rt("dict_setdefault", vec![l.e, kb, x]), &dv);
                Some(val(block(st, e), t))
            }
            (Ty::Str, "join") if a.len() == 1 => {
                let l = self.hold(v.clone(), &mut st);
                let direct = matches!(a[0].k, EK::Name(..) | EK::Attr(..) | EK::Index(..) | EK::List(_));
                let xs = if direct {
                    let x = self.expr(&a[0], None);
                    self.as_list(x, sp, addr, &mut st)
                } else {
                    let it = self.iter(&a[0], &mut st);
                    let el = self.site(addr, 0);
                    self.collect(it, &el, sp, &mut st)
                };
                if let Ty::List(e, _) = self.c.r(&xs.t) {
                    let e = self.c.r(&e);
                    if self.c.known(&e) && e != Ty::Str {
                        let t = self.show(&e);
                        if matches!(&e, Ty::Union(v) if v.contains(&Ty::Str)) {
                            // It works as long as only text turns up.
                            self.push(Diag::warn("W405", sp, format!("`join` needs text, but these items may be {t}")));
                            self.unsup(sp, "it joins mixed values");
                            return Some(val(E::Null, Ty::Str));
                        }
                        self.push(
                            Diag::err("E436", sp, format!("`join` needs text, but these items are {t}"))
                                .hint("convert each one: `sep.join(str(x) for x in xs)`"),
                        );
                    }
                }
                Some(val(block(st, rt("join", vec![l.e, xs.e])), Ty::Str))
            }
            _ => None,
        }
    }

    pub fn method(&mut self, v: Val, n: &str, a: Vec<Val>, kw: Kw, sp: Span, addr: usize) -> Val {
        use Ty::*;
        let t = self.c.r(&v.t);
        if !self.c.known(&t) {
            return val(E::Null, Bot);
        }
        let argc = a.len();
        let kwv = |k: &str| kw.iter().find(|x| &*x.0 == k).map(|x| x.1.clone());
        macro_rules! need {
            ($k:expr) => {
                if argc < $k {
                    self.err("E431", sp, format!("`{n}` needs {} argument{}", $k, if $k == 1 { "" } else { "s" }));
                    return val(E::Null, Bot);
                }
            };
        }
        let none = |e: E| val(E::Block(vec![St::Do(e)], bx(E::Null)), None);
        match &t {
            Class(c) => {
                if self.cs.method(*c, n).is_some() {
                    return self.dispatch(v, *c, n, a, kw, Option::None, sp, addr);
                }
                if self.cs.v[*c as usize].is_exc && matches!(n, "__str__" | "__repr__") {
                    return val(rt("exc_str", vec![v.e]), Str);
                }
                let below = self.descend(*c).iter().any(|d| self.cs.method(*d, n).is_some());
                if below {
                    return self.no(sp, "only some subclasses have this method");
                }
                let k = &self.cs.v[*c as usize];
                let what = match n {
                    "__getitem__" | "__setitem__" | "__delitem__" => format!("`{}` objects cannot be indexed", k.name),
                    "__contains__" => format!("`in` does not work on `{}`", k.name),
                    "__len__" => format!("`{}` has no length", k.name),
                    "__neg__" | "__abs__" | "__int__" | "__float__" => format!("`{}` does not define `{n}`", k.name),
                    _ => format!("`{}` has no method `{n}`", k.name),
                };
                let mut d = Diag::err("E407", sp, what);
                if let Some(x) = crate::resolve::closest(n, k.methods.keys().map(|x| &**x).chain(k.fields.iter().map(|x| &**x))) {
                    d = d.hint(format!("did you mean `{x}`?"));
                }
                self.push(d);
                val(E::Null, Bot)
            }
            Union(u) => {
                let rest: Vec<Ty> = u.iter().filter(|t| **t != None).cloned().collect();
                if rest.len() == 1 && rest.len() < u.len() {
                    let e = rt("not_none", vec![v.e]);
                    let w = if self.rep(&rest[0]) == Rep::P { val(e, rest[0].clone()) } else { self.unwrap(e, &rest[0], false) };
                    return self.method(w, n, a, kw, sp, addr);
                }
                if !rest.iter().all(|t| matches!(t, Class(_))) {
                    return self.no(sp, "it calls a method on a mixed value");
                }
                let mut st = vec![];
                let v = self.hold(v, &mut st);
                let a: Vec<Val> = a.into_iter().map(|x| self.hold(x, &mut st)).collect();
                let out = self.site(addr, 44);
                let mut arms = vec![];
                for (i, t) in rest.iter().enumerate() {
                    let Class(c) = t else { unreachable!() };
                    let r = self.method(val(v.e.clone(), t.clone()), n, a.clone(), kw.clone(), sp, addr + 1 + i % 7);
                    self.flow(&r.t, &out, sp);
                    arms.push((self.descend(*c), r));
                }
                let r = self.c.r(&out);
                let (_, last) = arms.pop().unwrap();
                let mut acc = self.conv(last, &r, sp);
                for (cs, x) in arms.into_iter().rev() {
                    let x = self.conv(x, &r, sp);
                    acc = E::If(bx(class_test(&v.e, &cs)), bx(x), bx(acc));
                }
                val(block(st, acc), r)
            }
            Any => self.no(sp, "it calls a method on a dynamic value"),
            List(el, k) => {
                let et = self.c.r(el);
                let deque = *k == LK::Deque;
                if matches!(k, LK::Tuple | LK::Iter) && !matches!(n, "index" | "count") {
                    return self.no_method(&t, n, sp);
                }
                let mut a = a;
                match n {
                    "append" | "appendleft" => {
                        need!(1);
                        let x = self.slot(a.remove(0), el, sp);
                        if deque {
                            return none(rt(if n == "append" { "deque_push" } else { "deque_pushleft" }, vec![v.e, x]));
                        }
                        val(E::Block(vec![St::Push(v.e, x)], bx(E::Null)), None)
                    }
                    "pop" if argc == 0 => val(self.from_bits(rt("list_pop", vec![v.e]), el), et),
                    "pop" => {
                        let i = self.index_int(a.remove(0), sp);
                        val(self.from_bits(rt("list_pop_at", vec![v.e, i]), el), et)
                    }
                    "popleft" if deque => val(self.from_bits(rt("deque_popleft", vec![v.e]), el), et),
                    "extend" | "extendleft" => {
                        need!(1);
                        let mut st = vec![];
                        let v = self.hold(v, &mut st);
                        let it = self.iter_val(a.remove(0), sp, addr, &mut st);
                        if n == "extend" {
                            self.fill(v.clone(), it, el, sp, &mut st);
                            if deque {
                                st.push(St::Do(rt("deque_trim", vec![v.e])));
                            }
                        } else {
                            let (out, mut head) = (it.head, vec![]);
                            let x = self.item_val(it.item, &mut head);
                            let x = self.slot(x, el, sp);
                            let body = guard(out, it.guards, then(head, vec![St::Do(rt("deque_pushleft", vec![v.e, x]))]));
                            self.fx.nloop += 1;
                            st.push(St::Loop(self.fx.nloop, it.cond, body, it.step));
                        }
                        val(block(st, E::Null), None)
                    }
                    "rotate" if deque => {
                        let k = if argc == 0 { E::I(1) } else { self.index_int(a.remove(0), sp) };
                        none(rt("deque_rotate", vec![v.e, k]))
                    }
                    "insert" => {
                        need!(2);
                        let i = self.index_int(a.remove(0), sp);
                        let x = self.slot(a.remove(0), el, sp);
                        none(rt("list_insert", vec![v.e, i, x]))
                    }
                    "reverse" => none(rt("list_reverse", vec![v.e])),
                    "clear" => none(rt("list_clear", vec![v.e])),
                    "copy" => val(rt("list_copy", vec![v.e]), t.clone()),
                    "sort" => {
                        let mut st = vec![];
                        self.sorted(v, Option::None, E::I(0), &mut st, sp, addr);
                        val(block(st, E::Null), None)
                    }
                    "index" | "count" | "remove" => {
                        need!(1);
                        let x = a.remove(0);
                        if self.c.fits(&x.t, el) != Fit::Yes {
                            return self.no(sp, "it searches a list for another type");
                        }
                        let x = self.conv(x, el, sp);
                        let x = self.bits(x, el);
                        match n {
                            "index" => {
                                let from = if argc > 1 { self.index_int(a.remove(0), sp) } else { E::I(0) };
                                val(rt("list_index", vec![v.e, x, from]), Int)
                            }
                            "count" => val(rt("list_count", vec![v.e, x]), Int),
                            _ => none(rt("list_remove", vec![v.e, x])),
                        }
                    }
                    _ => self.no_method(&t, n, sp),
                }
            }
            Tuple(ts) => match n {
                "index" | "count" => {
                    let el = self.site(addr, 0);
                    ts.iter().for_each(|t| {
                        self.flow(t, &el, sp);
                    });
                    let lt = vtuple(el);
                    let e = self.conv(v, &lt, sp);
                    self.method(val(e, lt), n, a, kw, sp, addr)
                }
                _ => self.no_method(&t, n, sp),
            },
            Dict(k, dv, kind) => {
                let mut a = a;
                let vt = self.c.r(dv);
                let mut st = vec![];
                let key = |me: &mut Self, x: Val| -> E {
                    me.key_ok(&x.t, sp);
                    if me.c.known(k) && me.c.fits(&x.t, k) == Fit::No {
                        let (p, q) = (me.show(&x.t), me.show(k));
                        me.err("E418", sp, format!("this dict's keys are {q}, not {p}"));
                        return E::Null;
                    }
                    me.slot(x, k, sp)
                };
                match n {
                    "get" => {
                        need!(1);
                        let kb = key(self, a.remove(0));
                        let p = self.local(Rep::P);
                        let r = self.rep(dv);
                        let hit = val(E::Load(bx(E::L(p)), 0, r), vt);
                        // The default is worked out first, whether or not it is needed.
                        let miss = if a.is_empty() { val(E::Null, None) } else { a.remove(0) };
                        let (mut ve, mut kb) = (v.e, kb);
                        let miss = if simple(&miss.e) {
                            miss
                        } else {
                            ve = self.temp(ve, Rep::P, &mut st);
                            kb = self.temp(kb, Rep::I, &mut st);
                            self.freeze(miss, &mut st)
                        };
                        st.push(St::Let(p, rt("dict_find", vec![ve, kb])));
                        let o = self.site(addr, 0);
                        let r = self.pick2(E::CmpI(Cc::Ne, bx(E::L(p)), bx(E::Null)), hit, miss, &o, sp);
                        Val { e: block(st, r.e), ..r }
                    }
                    "keys" | "values" | "items" | "elements" => {
                        if n == "elements" {
                            return self.no(sp, "`elements()` is not compiled");
                        }
                        let it = self.dict_parts(v, n, &mut st);
                        self.gather(it, "iter", Option::None, st, sp, addr)
                    }
                    "pop" => {
                        need!(1);
                        let kb = key(self, a.remove(0));
                        if a.is_empty() {
                            return val(self.from_bits(rt("dict_pop", vec![v.e, kb]), dv), vt);
                        }
                        let v = self.hold(v, &mut st);
                        let kb = self.temp(kb, Rep::I, &mut st);
                        let miss = a.remove(0);
                        let miss = self.freeze(miss, &mut st);
                        let hit = val(self.from_bits(rt("dict_pop", vec![v.e.clone(), kb.clone()]), dv), vt);
                        let o = self.site(addr, 0);
                        let r = self.pick2(rt("dict_has", vec![v.e, kb]), hit, miss, &o, sp);
                        Val { e: block(st, r.e), ..r }
                    }
                    "popitem" => {
                        let last = kwv("last").map_or(E::I(1), |v| v.e);
                        let i = self.local(Rep::I);
                        let v = self.hold(v, &mut st);
                        st.push(St::Let(i, rt("dict_end", vec![v.e.clone(), last])));
                        let get = |me: &mut Self, o: i64, t: &Ty| val(me.from_bits(rt("dict_entry", vec![v.e.clone(), E::L(i), E::I(o)]), t), t.clone());
                        let (x, y) = (get(self, 0, k), get(self, 1, dv));
                        let r = self.make_tuple(vec![x, y]);
                        let r = self.freeze(r, &mut st);
                        st.push(St::Do(rt("dict_drop", vec![v.e, E::L(i)])));
                        Val { e: block(st, r.e), ..r }
                    }
                    "setdefault" => {
                        need!(1);
                        let kb = key(self, a.remove(0));
                        let x = if a.is_empty() { val(E::Null, None) } else { a.remove(0) };
                        let x = self.slot(x, dv, sp);
                        let t = self.c.r(dv);
                        val(self.from_bits(rt("dict_setdefault", vec![v.e, kb, x]), dv), t)
                    }
                    "update" => {
                        let v = self.hold(v, &mut st);
                        if argc > 0 {
                            let x = a.remove(0);
                            if let Dict(..) = self.c.r(&x.t) {
                                if !self.c.unify(&x.t, &t) {
                                    self.unsup(sp, "it merges dicts of different types");
                                }
                                st.push(St::Do(rt("dict_upd", vec![v.e.clone(), x.e])));
                            } else {
                                return self.no(sp, "it updates a dict from pairs");
                            }
                        }
                        for (kn, x) in kw {
                            self.flow(&Str, k, sp);
                            let x = self.slot(x, dv, sp);
                            st.push(St::Do(rt("dict_set", vec![v.e.clone(), E::S(kn), x])));
                        }
                        val(block(st, E::Null), None)
                    }
                    "move_to_end" => {
                        need!(1);
                        let kb = key(self, a.remove(0));
                        let last = kwv("last").map_or(E::I(1), |v| v.e);
                        none(rt("dict_move", vec![v.e, kb, last]))
                    }
                    "clear" => none(rt("dict_clear", vec![v.e])),
                    "copy" => val(rt("dict_copy", vec![v.e]), t.clone()),
                    "most_common" if *kind == DKind::Counter => {
                        let n = if argc > 0 { self.index_int(a.remove(0), sp) } else { E::I(-1) };
                        let pt = tuple(vec![(**k).clone(), Int]);
                        let lt = list(pt.clone());
                        let (p, l) = (self.tid(&pt), self.tid(&lt));
                        val(rt("most_common", vec![v.e, n, E::I(p as i64), E::I(l as i64)]), lt)
                    }
                    "total" if *kind == DKind::Counter => {
                        let it = self.dict_parts(v, "values", &mut st);
                        self.sum(it, val(E::I(0), Int), st, sp, addr)
                    }
                    _ => self.no_method(&t, n, sp),
                }
            }
            Set(k, _) => {
                let mut a = a;
                match n {
                    "add" => {
                        need!(1);
                        let x = a.remove(0);
                        self.key_ok(&x.t, sp);
                        let x = self.slot(x, k, sp);
                        none(rt("dict_set", vec![v.e, x, E::I(0)]))
                    }
                    "remove" | "discard" => {
                        need!(1);
                        let x = self.slot(a.remove(0), k, sp);
                        none(rt(if n == "remove" { "dict_del" } else { "dict_discard" }, vec![v.e, x]))
                    }
                    "pop" => {
                        let mut st = vec![];
                        let v = self.hold(v, &mut st);
                        let i = self.local(Rep::I);
                        st.push(St::Let(i, rt("dict_end", vec![v.e.clone(), E::I(0)])));
                        let r = self.rep(k);
                        let l = self.local(r);
                        st.push(St::Let(l, self.from_bits(rt("dict_entry", vec![v.e.clone(), E::L(i), E::I(0)]), k)));
                        st.push(St::Do(rt("dict_drop", vec![v.e, E::L(i)])));
                        let t = self.c.r(k);
                        val(block(st, E::L(l)), t)
                    }
                    "clear" => none(rt("dict_clear", vec![v.e])),
                    "copy" => val(rt("dict_copy", vec![v.e]), t.clone()),
                    "update" => {
                        let mut st = vec![];
                        let v = self.hold(v, &mut st);
                        for x in a {
                            let it = self.iter_val(x, sp, addr, &mut st);
                            let (out, mut head) = (it.head, vec![]);
                            let x = self.item_val(it.item, &mut head);
                            let x = self.slot(x, k, sp);
                            let body = guard(out, it.guards, then(head, vec![St::Do(rt("dict_set", vec![v.e.clone(), x, E::I(0)]))]));
                            self.fx.nloop += 1;
                            st.push(St::Loop(self.fx.nloop, it.cond, body, it.step));
                        }
                        val(block(st, E::Null), None)
                    }
                    "union" | "intersection" | "difference" | "symmetric_difference" | "issubset" | "issuperset" | "isdisjoint"
                    | "intersection_update" | "difference_update" => {
                        let mut st = vec![];
                        let mut sets = vec![];
                        for (i, x) in a.into_iter().enumerate() {
                            if let Set(q, _) = self.c.r(&x.t) {
                                if self.c.unify(&q, k) {
                                    sets.push(x.e);
                                    continue;
                                }
                                return self.no(sp, "it combines sets of different types");
                            }
                            let it = self.iter_val(x, sp, addr + i, &mut st);
                            let s = self.gather(it, "set", Option::None, vec![], sp, addr);
                            self.c.unify(&s.t, &set((**k).clone()));
                            sets.push(s.e);
                        }
                        let op = match n {
                            "union" => Op::BitOr,
                            "intersection" | "intersection_update" => Op::BitAnd,
                            "difference" | "difference_update" => Op::Sub,
                            _ => Op::BitXor,
                        } as i64;
                        let r = match n {
                            "issubset" => val(rt("set_cmp", vec![E::I(Cc::Le as i64), v.e, sets.remove(0)]), Bool),
                            "issuperset" => val(rt("set_cmp", vec![E::I(Cc::Ge as i64), v.e, sets.remove(0)]), Bool),
                            "isdisjoint" => val(rt("set_disjoint", vec![v.e, sets.remove(0)]), Bool),
                            _ if n.ends_with("_update") => {
                                let v = self.hold(v, &mut st);
                                for s in sets {
                                    st.push(St::Do(rt("set_upd", vec![E::I(op), v.e.clone(), s])));
                                }
                                val(E::Null, None)
                            }
                            _ => {
                                let mut e = v.e;
                                if sets.is_empty() {
                                    e = rt("dict_copy", vec![e]);
                                }
                                for s in sets {
                                    e = rt("set_op", vec![E::I(op), e, s]);
                                }
                                val(e, t.clone())
                            }
                        };
                        Val { e: block(st, r.e), ..r }
                    }
                    _ => self.no_method(&t, n, sp),
                }
            }
            Str => self.str_method(v, n, a, kw, sp),
            Int | Bool => match n {
                "bit_length" => val(rt("bit_length", vec![v.e]), Int),
                "bit_count" => val(rt("bit_count", vec![v.e]), Int),
                _ => self.no_method(&t, n, sp),
            },
            Float | Num => match n {
                "is_integer" => val(rt("is_integer", vec![v.e]), Bool),
                _ => self.no_method(&t, n, sp),
            },
            File => match n {
                "read" => val(rt("file_read", vec![v.e]), Str),
                "readline" => val(rt("file_line", vec![v.e]), Str),
                "readlines" => val(rt("file_lines", vec![v.e]), list(Str)),
                "write" => {
                    need!(1);
                    let x = a.into_iter().next().unwrap();
                    self.flow(&x.t, &Str, sp);
                    val(rt("file_write", vec![v.e, x.e]), Int)
                }
                "close" | "flush" => none(v.e),
                _ => self.no_method(&t, n, sp),
            },
            None => {
                self.err("E417", sp, format!("this is None, which has no `{n}`"));
                val(E::Null, Bot)
            }
            _ => self.no_method(&t, n, sp),
        }
    }

    fn no_method(&mut self, t: &Ty, n: &str, sp: Span) -> Val {
        const LIST: &[&str] = &["append", "extend", "insert", "pop", "remove", "index", "count", "sort", "reverse", "clear", "copy"];
        const DICT: &[&str] = &["get", "keys", "values", "items", "pop", "popitem", "setdefault", "update", "clear", "copy"];
        const SET: &[&str] = &["add", "remove", "discard", "pop", "clear", "copy", "union", "intersection", "difference", "update", "issubset", "issuperset"];
        const STR: &[&str] = &[
            "join", "split", "strip", "lstrip", "rstrip", "lower", "upper", "replace", "startswith", "endswith", "find", "index", "count",
            "isdigit", "isalpha", "isalnum", "isspace", "isupper", "islower", "title", "capitalize", "zfill", "ljust", "rjust", "center",
            "splitlines", "format", "partition", "removeprefix", "removesuffix",
        ];
        let known = match t {
            Ty::List(..) => LIST,
            Ty::Dict(..) => DICT,
            Ty::Set(..) => SET,
            Ty::Str => STR,
            _ => &[],
        };
        if known.contains(&n) || crate::stdlib::has_method(t, n) {
            return self.no(sp, &format!("`{n}` is not compiled for this"));
        }
        let s = self.show(t);
        let mut d = Diag::err("E407", sp, format!("{s} has no method `{n}`"));
        // Names other languages use.
        let alias = match (t, n) {
            (Ty::List(..), "push" | "add") => Some("append"),
            (Ty::List(..), "length" | "size") | (Ty::Str, "length") => Some("len(...)"),
            (Ty::Str, "trim") => Some("strip"),
            (Ty::Str, "toUpperCase" | "to_upper" | "to_uppercase") => Some("upper"),
            (Ty::Str, "toLowerCase" | "to_lower" | "to_lowercase") => Some("lower"),
            (Ty::Str, "includes" | "contains") | (Ty::List(..), "includes" | "contains") => Some("in"),
            (Ty::Dict(..), "has_key" | "has" | "contains") => Some("in"),
            (Ty::Set(..), "append") => Some("add"),
            _ => None,
        };
        if let Some(x) = alias {
            d = d.hint(format!("use `{x}`"));
        } else if let Some(x) = crate::resolve::closest(n, known.iter().copied()) {
            d = d.hint(format!("did you mean `{x}`?"));
        }
        self.push(d);
        val(E::Null, Ty::Bot)
    }

    fn str_method(&mut self, v: Val, n: &str, a: Vec<Val>, kw: Kw, sp: Span) -> Val {
        use Ty::*;
        let argc = a.len();
        let kwv = |k: &str| kw.iter().find(|x| &*x.0 == k).map(|x| x.1.clone());
        if let Some(k) = STR_MAP.iter().position(|m| *m == n) {
            return val(rt("str_map", vec![v.e, E::I(k as i64)]), Str);
        }
        if let Some(k) = STR_TEST.iter().position(|m| *m == n) {
            return val(rt("str_test", vec![v.e, E::I(k as i64)]), Bool);
        }
        let text = |me: &mut Self, v: Val| -> E {
            if me.c.r(&v.t) != Str && me.c.known(&v.t) {
                let t = me.show(&v.t);
                if matches!(v.t, Union(_) | Any) {
                    me.unsup(sp, "a text method gets a mixed value");
                } else {
                    me.err("E437", sp, format!("`{n}` needs text here, got {t}"));
                }
            }
            v.e
        };
        let mut a = a.into_iter();
        let need = match n {
            "replace" => 2,
            "startswith" | "endswith" | "find" | "rfind" | "index" | "rindex" | "count" | "ljust" | "rjust" | "center" | "zfill"
            | "partition" | "rpartition" | "removeprefix" | "removesuffix" => 1,
            _ => 0,
        };
        if argc < need {
            self.err("E431", sp, format!("`{n}` needs {need} argument{}", if need == 1 { "" } else { "s" }));
            return val(E::Null, Bot);
        }
        match n {
            "split" | "rsplit" => {
                let sep = a.next().or(kwv("sep"));
                let max = a.next().or(kwv("maxsplit")).map_or(E::I(-1), |v| v.e);
                let sep = match sep {
                    Some(s) if self.c.r(&s.t) != None => text(self, s),
                    _ => E::Null,
                };
                val(rt("split", vec![v.e, sep, max, E::I((n == "rsplit") as i64)]), list(Str))
            }
            "splitlines" => {
                let keep = a.next().or(kwv("keepends")).map_or(E::I(0), |v| v.e);
                val(rt("splitlines", vec![v.e, keep]), list(Str))
            }
            "strip" | "lstrip" | "rstrip" => {
                let c = match a.next() {
                    Some(c) if self.c.r(&c.t) != None => text(self, c),
                    _ => E::Null,
                };
                let m = match n {
                    "strip" => 3,
                    "lstrip" => 1,
                    _ => 2,
                };
                val(rt("strip", vec![v.e, c, E::I(m)]), Str)
            }
            "replace" => {
                let (x, y) = (a.next().unwrap(), a.next().unwrap());
                let (x, y) = (text(self, x), text(self, y));
                let k = a.next().map_or(E::I(-1), |v| v.e);
                val(rt("replace", vec![v.e, x, y, k]), Str)
            }
            "startswith" | "endswith" => {
                let p = a.next().unwrap();
                if a.next().is_some() {
                    return self.no(sp, "`startswith` with a position is not compiled");
                }
                let end = E::I((n == "endswith") as i64);
                if let Tuple(ts) = self.c.r(&p.t) {
                    let mut st = vec![];
                    let (v, p) = (self.freeze(v, &mut st), self.hold(p, &mut st));
                    let mut e = E::I(0);
                    for i in 0..ts.len() {
                        e = or(e, rt("affix", vec![v.e.clone(), E::Load(bx(p.e.clone()), 8 + 8 * i as i32, Rep::P), end.clone()]));
                    }
                    return val(block(st, e), Bool);
                }
                let p = text(self, p);
                val(rt("affix", vec![v.e, p, end]), Bool)
            }
            "find" | "rfind" | "index" | "rindex" | "count" => {
                let x = text(self, a.next().unwrap());
                let pos = |v: Option<Val>| v.map_or(E::I(i64::MIN), |v| if v.t == None { E::I(i64::MIN) } else { v.e });
                let (s, e) = (pos(a.next()), pos(a.next()));
                let k = ["find", "rfind", "index", "rindex", "count"].iter().position(|x| *x == n).unwrap();
                val(rt("find_str", vec![v.e, x, s, e, E::I(k as i64)]), Int)
            }
            "ljust" | "rjust" | "center" => {
                let w = self.index_int(a.next().unwrap(), sp);
                let f = a.next().map_or(E::S(" ".into()), |v| v.e);
                val(rt("justify", vec![v.e, w, f, E::I(n.as_bytes()[0] as i64)]), Str)
            }
            "zfill" => {
                let w = self.index_int(a.next().unwrap(), sp);
                val(rt("zfill", vec![v.e, w]), Str)
            }
            "expandtabs" => val(rt("expandtabs", vec![v.e, a.next().map_or(E::I(8), |v| v.e)]), Str),
            "partition" | "rpartition" => {
                let x = text(self, a.next().unwrap());
                let t = tuple(vec![Str, Str, Str]);
                let id = self.tid(&t);
                val(rt("partition", vec![v.e, x, E::I((n == "rpartition") as i64), E::I(id as i64)]), t)
            }
            "removeprefix" | "removesuffix" => {
                let x = text(self, a.next().unwrap());
                val(rt("remove_affix", vec![v.e, x, E::I((n == "removesuffix") as i64)]), Str)
            }
            "format" => {
                let E::S(f) = &v.e else { return self.no(sp, "the text before `.format` is computed") };
                let f = f.clone();
                let mut st = vec![];
                let args: Vec<Val> = a.map(|v| self.hold(v, &mut st)).collect();
                let kw: Kw = kw.into_iter().map(|(k, v)| (k, self.hold(v, &mut st))).collect();
                let mut out = vec![];
                let mut lit = String::new();
                let mut auto = 0;
                let mut c = f.chars().peekable();
                while let Some(x) = c.next() {
                    if (x == '{' || x == '}') && c.peek() == Some(&x) {
                        c.next();
                        lit.push(x);
                    } else if x == '{' {
                        let s: String = c.by_ref().take_while(|c| *c != '}').collect();
                        let (nm, spec) = s.split_once(':').unwrap_or((&s, ""));
                        let (nm, conv) = nm.split_once('!').unwrap_or((nm, ""));
                        let v = if nm.is_empty() {
                            auto += 1;
                            args.get(auto - 1).cloned()
                        } else if let Ok(i) = nm.parse::<usize>() {
                            args.get(i).cloned()
                        } else {
                            kw.iter().find(|k| &*k.0 == nm).map(|k| k.1.clone())
                        };
                        let Some(v) = v else {
                            self.err("E428", sp, format!("no value for `{{{s}}}`"));
                            continue;
                        };
                        if !lit.is_empty() {
                            out.push(E::S(std::mem::take(&mut lit).into()));
                        }
                        let v = if conv == "r" { val(self.to_repr(v, sp), Str) } else { v };
                        let e = self.format(v, E::S(spec.into()), sp);
                        out.push(e);
                    } else {
                        lit.push(x)
                    }
                }
                if !lit.is_empty() || out.is_empty() {
                    out.push(E::S(lit.into()));
                }
                val(block(st, E::Cat(out)), Str)
            }
            _ => self.no_method(&Str, n, sp),
        }
    }
}

pub fn is_abstract(f: &Func) -> bool {
    f.decorators.iter().any(|d| matches!(&d.k, EK::Name(n, _) | EK::Attr(_, n) if &**n == "abstractmethod"))
}
