//! Types and the inference lattice.
//!
//! A `Var` is a cell that only ever widens (`int` to `float`, `T` to `T | None`, ...). The checker
//! re-runs a program until no cell changes, so types flow backwards as well as forwards:
//! `xs = []` learns its element type from a later `xs.append(1.5)`.
use crate::classes::Classes;
use crate::ir::LK;
use std::rc::Rc;

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum Ty {
    Var(u32),
    /// Nothing known yet.
    Bot,
    Int,
    Float,
    /// An int or a float, stored as a float. Which one it was only matters when it is displayed.
    Num,
    Bool,
    Str,
    None,
    List(Rc<Ty>, LK),
    Dict(Rc<Ty>, Rc<Ty>, DKind),
    Set(Rc<Ty>, bool),
    Tuple(Rc<Vec<Ty>>),
    Class(u32),
    Union(Rc<Vec<Ty>>),
    Any,
    Fn(Rc<(Vec<Ty>, Ty)>),
    File,
}
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum DKind {
    Plain,
    Counter,
}
use Ty::*;

#[derive(Clone)]
pub struct Cell {
    parent: u32,
    ty: Ty,
    rigid: bool,
    /// Annotated `float`: takes ints and floats, nothing else.
    num: bool,
}
#[derive(PartialEq, Clone, Copy, Debug)]
pub enum Fit {
    Yes,
    /// Legal only after a run-time check.
    Checked,
    No,
}

#[derive(Default)]
pub struct Cells {
    depth: u32,
    pub v: Vec<Cell>,
    pub changed: bool,
    /// class -> parent, for finding common bases
    pub parents: Vec<Option<u32>>,
    pub closed: bool,
}

pub fn list(t: Ty) -> Ty {
    List(Rc::new(t), LK::List)
}
pub fn vtuple(t: Ty) -> Ty {
    List(Rc::new(t), LK::Tuple)
}
pub fn dict(k: Ty, v: Ty) -> Ty {
    Dict(Rc::new(k), Rc::new(v), DKind::Plain)
}
pub fn set(t: Ty) -> Ty {
    Set(Rc::new(t), false)
}
pub fn tuple(v: Vec<Ty>) -> Ty {
    Tuple(Rc::new(v))
}

impl Cells {
    pub fn new(cs: &Classes) -> Cells {
        Cells { v: vec![], changed: false, closed: false, depth: 0, parents: cs.v.iter().map(|c| c.base).collect() }
    }
    pub fn fresh(&mut self) -> Ty {
        self.v.push(Cell { parent: self.v.len() as u32, ty: Bot, rigid: false, num: false });
        Var(self.v.len() as u32 - 1)
    }
    pub fn number(&mut self) -> Ty {
        let t = self.fresh();
        self.v.last_mut().unwrap().num = true;
        t
    }
    pub fn is_num(&self, v: u32) -> bool {
        self.v[self.root(v) as usize].num
    }
    pub fn root(&self, mut v: u32) -> u32 {
        while self.v[v as usize].parent != v {
            v = self.v[v as usize].parent;
        }
        v
    }
    /// Look through solved cells. An unsolved one comes back as its root `Var`.
    pub fn r(&self, t: &Ty) -> Ty {
        match t {
            Var(v) => {
                let r = self.root(*v);
                match &self.v[r as usize].ty {
                    Bot => Var(r),
                    t => t.clone(),
                }
            }
            t => t.clone(),
        }
    }
    pub fn known(&self, t: &Ty) -> bool {
        !matches!(self.r(t), Var(_) | Bot)
    }
    /// No unsolved cell anywhere inside.
    pub fn solved(&self, t: &Ty) -> bool {
        match self.r(t) {
            Var(_) | Bot => false,
            List(a, _) | Set(a, _) => self.solved(&a),
            Dict(a, b, _) => self.solved(&a) && self.solved(&b),
            Tuple(v) | Union(v) => v.iter().all(|t| self.solved(t)),
            _ => true,
        }
    }
    /// Fully resolved copy.
    pub fn deep(&self, t: &Ty) -> Ty {
        self.deep_n(t, 0)
    }
    fn deep_n(&self, t: &Ty, n: u32) -> Ty {
        if n > 12 {
            return Any;
        }
        let d = |t: &Ty| self.deep_n(t, n + 1);
        match self.r(t) {
            List(a, k) => List(Rc::new(d(&a)), k),
            Set(a, k) => Set(Rc::new(d(&a)), k),
            Dict(a, b, k) => Dict(Rc::new(d(&a)), Rc::new(d(&b)), k),
            Tuple(v) => tuple(v.iter().map(d).collect()),
            Union(v) => {
                let mut u: Vec<Ty> = v.iter().map(d).collect();
                u.sort_by_key(|t| format!("{t:?}"));
                u.dedup();
                Union(Rc::new(u))
            }
            Fn(f) => Fn(Rc::new((f.0.iter().map(d).collect(), d(&f.1)))),
            t => t,
        }
    }
    pub fn eqv(&self, a: &Ty, b: &Ty) -> bool {
        match (self.r(a), self.r(b)) {
            (Fn(a), Fn(b)) => Rc::ptr_eq(&a, &b) || a.0.len() == b.0.len(),
            (a, b) => a == b || self.deep(&a) == self.deep(&b),
        }
    }

    fn occurs(&self, v: u32, t: &Ty, n: u32) -> bool {
        let f = |t: &Ty| self.occurs(v, t, n + 1);
        match t {
            Var(x) => {
                let x = self.root(*x);
                x == v || n > 40 || f(&self.v[x as usize].ty)
            }
            List(a, _) | Set(a, _) => f(a),
            Dict(a, b, _) => f(a) || f(b),
            Tuple(u) | Union(u) => u.iter().any(f),
            Fn(g) => g.0.iter().any(f) || f(&g.1),
            _ => false,
        }
    }
    fn set(&mut self, v: u32, t: Ty) {
        let r = self.root(v) as usize;
        debug_assert!(!matches!(t, Var(_)));
        // A type that contains itself (nested dicts as a tree) is dynamic.
        let t = if self.occurs(r as u32, &t, 0) { Any } else { t };
        if self.v[r].ty != t {
            if !self.eqv(&self.v[r].ty.clone(), &t) {
                self.changed = true;
            }
            self.v[r].ty = t;
        }
    }
    /// No more information is coming: what is still unsolved never holds a value.
    pub fn close(&mut self) {
        self.closed = true;
        for i in 0..self.v.len() {
            if self.v[i].parent == i as u32 && self.v[i].ty == Bot && self.v[i].num {
                self.v[i].ty = Float;
            }
        }
    }
    pub fn merge(&mut self, a: u32, b: u32) -> bool {
        let (a, b) = (self.root(a), self.root(b));
        if a == b {
            return true;
        }
        let (x, y) = (self.v[a as usize].clone(), self.v[b as usize].clone());
        let j = self.join(&x.ty, &y.ty);
        if (x.rigid && !self.eqv(&j, &x.ty)) || (y.rigid && !self.eqv(&j, &y.ty)) {
            return false;
        }
        if (x.num || y.num) && !matches!(j, Bot | Var(_) | Int | Float | Num) {
            return false;
        }
        let (a, b) = (self.root(a), self.root(b));
        if a != b {
            self.v[a as usize].parent = b;
            if !self.eqv(&j, &x.ty) || !self.eqv(&j, &y.ty) {
                self.changed = true;
            }
            let j = if self.occurs(b, &j, 0) { Any } else { j };
            self.v[b as usize].ty = if let Var(_) = j { Bot } else { j };
            self.v[b as usize].rigid = x.rigid || y.rigid;
            self.v[b as usize].num = x.num || y.num;
        }
        true
    }

    fn is_sub(&self, mut c: u32, b: u32) -> bool {
        loop {
            if c == b {
                return true;
            }
            match self.parents[c as usize] {
                Some(p) => c = p,
                Option::None => return false,
            }
        }
    }

    /// Least type covering both. May merge the element cells of matching containers.
    pub fn join(&mut self, a: &Ty, b: &Ty) -> Ty {
        // Functions stored among their own arguments can describe a type without end.
        if self.depth > 60 {
            return Any;
        }
        self.depth += 1;
        let t = self.join0(a, b);
        self.depth -= 1;
        t
    }
    fn join0(&mut self, a: &Ty, b: &Ty) -> Ty {
        let (x, y) = (self.r(a), self.r(b));
        match (&x, &y) {
            (Bot | Var(_), _) => return y,
            (_, Bot | Var(_)) => return x,
            (Any, _) | (_, Any) => return Any,
            _ if x == y => return x,
            (Int | Num, Float) | (Float, Int | Num) | (Int, Num) | (Num, Int) => return Num,
            (List(p, k), List(q, l)) if k == l || matches!((k, l), (LK::Iter, LK::List) | (LK::List, LK::Iter)) => {
                if *k == LK::Tuple {
                    let j = self.join(p, q);
                    return vtuple(j);
                }
                if self.unify(p, q) {
                    return x;
                }
            }
            (Set(p, k), Set(q, l)) if k == l => {
                if self.unify(p, q) {
                    return x;
                }
            }
            (Dict(p, q, k), Dict(s, t, l)) => {
                if self.unify(p, s) && self.unify(q, t) {
                    return if k == l || *k == DKind::Plain { x.clone() } else { y.clone() };
                }
            }
            (Tuple(p), Tuple(q)) if p.len() == q.len() => {
                return tuple(p.iter().zip(q.iter()).map(|(a, b)| self.join(a, b)).collect());
            }
            (Tuple(p), List(q, LK::Tuple)) | (List(q, LK::Tuple), Tuple(p)) => {
                let mut t = (**q).clone();
                for a in p.iter() {
                    t = self.join(&t, a);
                }
                return vtuple(t);
            }
            (Class(p), Class(q)) => {
                let mut c = Some(*p);
                while let Some(k) = c {
                    if self.is_sub(*q, k) {
                        return Class(k);
                    }
                    c = self.parents[k as usize];
                }
            }
            (Fn(f), Fn(g)) if f.0.len() == g.0.len() => {
                for (a, b) in f.0.iter().zip(&g.0) {
                    self.unify(a, b);
                }
                self.unify(&f.1, &g.1);
                return x;
            }
            _ => {}
        }
        let mut out: Vec<Ty> = vec![];
        // In a boxed value ints and floats keep their own identity.
        for t in [&x, &y] {
            match t {
                Union(v) => v.iter().for_each(|t| self.add(&mut out, t)),
                t => self.add(&mut out, t),
            }
        }
        if out.len() == 1 {
            return out.pop().unwrap();
        }
        if out.len() > 8 {
            return Any;
        }
        Union(Rc::new(out))
    }
    fn add(&mut self, out: &mut Vec<Ty>, t: &Ty) {
        if *t == Num {
            self.add(out, &Int);
            return self.add(out, &Float);
        }
        for i in 0..out.len() {
            if self.eqv(&out[i], t) {
                return;
            }
            // Same shape: one member with merged elements, not two.
            let same = match (&out[i], t) {
                (List(_, a), List(_, b)) => a == b,
                (Set(..), Set(..)) | (Dict(..), Dict(..)) | (Fn(_), Fn(_)) => true,
                (Tuple(a), Tuple(b)) => a.len() == b.len(),
                (Class(a), Class(b)) => {
                    let (a, b) = (*a, *b);
                    self.is_sub(a, b) || self.is_sub(b, a)
                }
                _ => false,
            };
            if same {
                let j = self.join(&out[i].clone(), t);
                if !matches!(j, Union(_) | Num) {
                    out[i] = j;
                    return;
                }
            }
        }
        out.push(t.clone());
        out.sort_by_key(rank);
    }

    /// Element types of mutable containers must agree exactly.
    pub fn unify(&mut self, a: &Ty, b: &Ty) -> bool {
        match (a, b) {
            (Var(x), Var(y)) => return self.merge(*x, *y),
            (Var(x), t) | (t, Var(x)) => {
                let x = self.root(*x);
                let old = self.v[x as usize].ty.clone();
                let j = self.join(&old, t);
                if !self.eqv(&j, t) || (self.v[x as usize].rigid && !self.eqv(&old, t)) {
                    return false;
                }
                if self.v[x as usize].num && !matches!(j, Bot | Int | Float | Num) {
                    return false;
                }
                self.set(x, t.clone());
                let x = self.root(x);
                self.v[x as usize].rigid = true;
                return true;
            }
            _ => {}
        }
        match (a, b) {
            (List(p, k), List(q, l)) => k == l && self.unify(p, q),
            (Set(p, k), Set(q, l)) => k == l && self.unify(p, q),
            (Dict(p, q, _), Dict(s, t, _)) => self.unify(p, s) && self.unify(q, t),
            (Tuple(p), Tuple(q)) => p.len() == q.len() && p.iter().zip(q.iter()).all(|(a, b)| self.unify(a, b)),
            (Fn(f), Fn(g)) => {
                f.0.len() == g.0.len() && f.0.iter().zip(&g.0).all(|(a, b)| self.unify(a, b)) && self.unify(&f.1, &g.1)
            }
            _ => self.eqv(a, b),
        }
    }

    /// Can a value of type `f` be stored where `t` is expected? Widens `t` if it is a cell.
    pub fn flow(&mut self, f: &Ty, t: &Ty) -> Fit {
        let fr = self.r(f);
        if matches!(fr, Var(_) | Bot) {
            return Fit::Yes;
        }
        if let Var(v) = t {
            let v = self.root(*v);
            let old = self.v[v as usize].ty.clone();
            if self.v[v as usize].rigid {
                return self.fits(&fr, &old);
            }
            if self.v[v as usize].num && !matches!(fr, Int | Float | Num) {
                return if matches!(fr, Any | Union(_)) { Fit::Checked } else { Fit::No };
            }
            let j = self.join(&old, &fr);
            self.set(v, j);
            return Fit::Yes;
        }
        self.fits(&fr, t)
    }
    pub fn fits(&mut self, f: &Ty, t: &Ty) -> Fit {
        let (f, t) = (self.r(f), self.r(t));
        let yes = |b: bool| if b { Fit::Yes } else { Fit::No };
        match (&f, &t) {
            (Bot | Var(_), _) | (_, Bot | Var(_)) | (_, Any) => Fit::Yes,
            (Any, _) => Fit::Checked,
            (Union(v), Union(w)) => {
                let mut worst = Fit::Yes;
                for a in v.iter() {
                    if w.iter().all(|b| self.fits(a, b) != Fit::Yes) {
                        worst = if *a == None { Fit::Checked } else if worst == Fit::Yes { Fit::Checked } else { worst };
                    }
                }
                worst
            }
            (_, Union(w)) => {
                for b in w.iter() {
                    if self.eqv(&f, b) {
                        return Fit::Yes;
                    }
                }
                let mut best = Fit::No;
                for b in w.iter() {
                    match self.fits(&f, b) {
                        Fit::Yes => return Fit::Yes,
                        Fit::Checked => best = Fit::Checked,
                        _ => {}
                    }
                }
                best
            }
            (Union(v), _) => yes(v.iter().any(|a| self.fits(a, &t) != Fit::No)).min_checked(),
            (Int | Float, Num) => Fit::Yes,
            (List(p, k), List(q, l)) => match (k, l) {
                (LK::Tuple, LK::Tuple) => self.fits(p, q),
                (LK::Iter, LK::List) => yes(self.unify(p, q)),
                _ if k == l => yes(self.unify(p, q)),
                _ => Fit::No,
            },
            (Tuple(p), Tuple(q)) => {
                if p.len() != q.len() {
                    return Fit::No;
                }
                let mut w = Fit::Yes;
                for (a, b) in p.iter().zip(q.iter()) {
                    match self.flow(a, b) {
                        Fit::No => return Fit::No,
                        Fit::Checked => w = Fit::Checked,
                        _ => {}
                    }
                }
                w
            }
            // The length is only known when the program runs.
            (List(p, LK::Tuple), Tuple(q)) => {
                if q.iter().any(|b| self.flow(p, b) == Fit::No) {
                    return Fit::No;
                }
                Fit::Checked
            }
            (Tuple(p), List(q, LK::Tuple)) => yes(p.iter().all(|a| self.flow(a, q) != Fit::No)),
            (Class(a), Class(b)) => {
                if self.is_sub(*a, *b) {
                    Fit::Yes
                } else if self.is_sub(*b, *a) {
                    Fit::Checked
                } else {
                    Fit::No
                }
            }
            _ => yes(self.unify(&f, &t)),
        }
    }
    pub fn mark_rigid(&mut self, t: &Ty) {
        if let Var(v) = t {
            let r = self.root(*v);
            self.v[r as usize].rigid = true;
        }
    }

    pub fn has_none(&self, t: &Ty) -> bool {
        match self.r(t) {
            None => true,
            Union(v) => v.contains(&None),
            _ => false,
        }
    }
    pub fn without(&self, t: &Ty, drop: impl std::ops::Fn(&Ty) -> bool) -> Ty {
        match self.r(t) {
            Union(v) => {
                let mut k: Vec<Ty> = v.iter().filter(|t| !drop(t)).cloned().collect();
                match k.len() {
                    0 => Union(v),
                    1 => k.pop().unwrap(),
                    _ => Union(Rc::new(k)),
                }
            }
            t => t,
        }
    }
}
impl Fit {
    fn min_checked(self) -> Fit {
        if self == Fit::Yes {
            Fit::Checked
        } else {
            self
        }
    }
}
fn rank(t: &Ty) -> u32 {
    match t {
        Int => 0,
        Float => 1,
        Num => 1,
        Bool => 2,
        Str => 3,
        List(_, k) => 4 + *k as u32,
        Tuple(v) => 10 + v.len() as u32,
        Dict(..) => 1000,
        Set(..) => 1001,
        Class(c) => 2000 + c,
        Fn(_) => 1002,
        File => 1003,
        None => u32::MAX,
        _ => 1004,
    }
}

impl Cells {
    /// How a type is written in source.
    pub fn show(&self, t: &Ty, cs: &Classes) -> String {
        let s = |t: &Ty| self.show(t, cs);
        match self.r(t) {
            Bot | Var(_) => "?".into(),
            Int => "int".into(),
            Float => "float".into(),
            Num => "int | float".into(),
            Bool => "bool".into(),
            Str => "str".into(),
            None => "None".into(),
            Any => "Any".into(),
            File => "file".into(),
            List(a, k) => match k {
                LK::List => format!("list[{}]", s(&a)),
                LK::Deque => format!("deque[{}]", s(&a)),
                LK::Tuple => format!("tuple[{}, ...]", s(&a)),
                LK::Iter => format!("Iterator[{}]", s(&a)),
            },
            Set(a, f) => format!("{}[{}]", if f { "frozenset" } else { "set" }, s(&a)),
            Dict(a, b, DKind::Plain) => format!("dict[{}, {}]", s(&a), s(&b)),
            Dict(a, _, DKind::Counter) => format!("Counter[{}]", s(&a)),
            Tuple(v) => format!("tuple[{}]", v.iter().map(s).collect::<Vec<_>>().join(", ")),
            Class(c) => cs.v[c as usize].name.to_string(),
            Union(v) => v.iter().map(s).collect::<Vec<_>>().join(" | "),
            Fn(f) => format!("Callable[[{}], {}]", f.0.iter().map(s).collect::<Vec<_>>().join(", "), s(&f.1)),
        }
    }
}
