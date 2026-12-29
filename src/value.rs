//! Dynamic values for the reference engine.
use crate::ast::Func;
use num_bigint::BigInt;
use num_traits::ToPrimitive;
use std::cell::{Cell, RefCell};
use std::collections::{HashMap, VecDeque};
use std::hash::{Hash, Hasher};
use std::rc::Rc;

#[derive(Clone)]
pub enum V {
    /// Unassigned local.
    Undef,
    None,
    Bool(bool),
    Int(i64),
    Big(Rc<BigInt>),
    Float(f64),
    Str(Rc<StrO>),
    List(Rc<ListO>),
    Tuple(Rc<Vec<V>>),
    Dict(Rc<DictO>),
    Set(Rc<SetO>),
    Range(i64, i64, i64),
    Obj(Rc<ObjO>),
    Fn(Rc<FnV>),
    Iter(Rc<RefCell<std::vec::IntoIter<V>>>),
    File(Rc<FileO>),
    Cell(Rc<RefCell<V>>),
}
pub struct StrO {
    pub s: Box<str>,
    pub ascii: bool,
}
pub struct ListO {
    pub v: RefCell<VecDeque<V>>,
    pub deque: bool,
    pub maxlen: Option<usize>,
}
#[derive(Clone, Copy, PartialEq)]
pub enum DK {
    Plain,
    Default,
    Counter,
}
pub struct DictO {
    pub d: RefCell<Dict>,
    pub kind: DK,
    pub factory: V,
}
pub struct SetO {
    pub d: RefCell<Dict>,
    pub frozen: bool,
}
pub struct ObjO {
    pub class: u32,
    pub f: RefCell<Vec<V>>,
}
pub enum FnV {
    User { f: Rc<Func>, free: Rc<Vec<V>>, bound: Option<V>, defs: Rc<Vec<V>> },
    Builtin(Rc<str>),
    Class(u32),
    /// Method of a built-in type, e.g. `xs.append` used as a value.
    Method(V, Rc<str>),
    /// `lru_cache` memo
    Memo(V, RefCell<Dict>),
    CmpKey(V),
}
pub struct FileO {
    pub path: String,
    pub mode: u8,
    pub text: RefCell<String>,
    pub pos: Cell<usize>,
}

#[derive(Clone, Default)]
pub struct Dict {
    ix: HashMap<K, usize>,
    e: Vec<Option<(V, V)>>,
}
#[derive(Clone)]
struct K(V);

impl Hash for K {
    fn hash<H: Hasher>(&self, h: &mut H) {
        hash_v(&self.0, h)
    }
}
impl PartialEq for K {
    fn eq(&self, o: &K) -> bool {
        match (&self.0, &o.0) {
            (V::Str(a), V::Str(b)) => a.s == b.s,
            (V::Int(a), V::Int(b)) => a == b,
            (a, b) => crate::interp::key_eq(a, b),
        }
    }
}
impl Eq for K {}

fn hash_v<H: Hasher>(v: &V, h: &mut H) {
    match v {
        V::Bool(b) => (*b as i64).hash(h),
        V::Int(i) => i.hash(h),
        V::Float(f) if f.fract() == 0.0 && f.abs() < 9e18 => (*f as i64).hash(h),
        V::Float(f) => f.to_bits().hash(h),
        V::Big(b) => b.to_f64().map(|f| f.to_bits()).hash(h),
        V::Str(s) => s.s.hash(h),
        V::Tuple(t) => {
            t.len().hash(h);
            t.iter().for_each(|x| hash_v(x, h))
        }
        V::Set(s) => {
            // order-independent
            let mut acc = 0u64;
            for x in s.d.borrow().keys() {
                let mut hh = std::collections::hash_map::DefaultHasher::new();
                hash_v(&x, &mut hh);
                acc = acc.wrapping_add(hh.finish());
            }
            acc.hash(h)
        }
        V::Obj(_) => crate::interp::obj_hash(v).hash(h),
        V::None => 7u8.hash(h),
        V::Fn(f) => (Rc::as_ptr(f) as *const u8 as usize).hash(h),
        _ => {}
    }
}
pub fn hash_i64(v: &V) -> i64 {
    match v {
        V::Int(i) if *i != -1 => return *i,
        V::Bool(b) => return *b as i64,
        _ => {}
    }
    let mut h = std::collections::hash_map::DefaultHasher::new();
    hash_v(v, &mut h);
    (h.finish() >> 1) as i64
}

impl Dict {
    pub fn len(&self) -> usize {
        self.ix.len()
    }
    pub fn get(&self, k: &V) -> Option<&V> {
        self.ix.get(&K(k.clone())).map(|i| &self.e[*i].as_ref().unwrap().1)
    }
    pub fn has(&self, k: &V) -> bool {
        self.ix.contains_key(&K(k.clone()))
    }
    pub fn insert(&mut self, k: V, v: V) {
        if let Some(i) = self.ix.get(&K(k.clone())) {
            self.e[*i].as_mut().unwrap().1 = v;
        } else {
            self.ix.insert(K(k.clone()), self.e.len());
            self.e.push(Some((k, v)));
        }
    }
    pub fn remove(&mut self, k: &V) -> Option<V> {
        let i = self.ix.remove(&K(k.clone()))?;
        let r = self.e[i].take();
        while matches!(self.e.last(), Some(None)) {
            self.e.pop();
        }
        if self.e.len() > 32 && self.e.len() > 2 * self.ix.len() {
            self.e.retain(|x| x.is_some());
            for (i, x) in self.e.iter().enumerate() {
                *self.ix.get_mut(&K(x.as_ref().unwrap().0.clone())).unwrap() = i;
            }
        }
        r.map(|x| x.1)
    }
    pub fn first(&self) -> Option<(V, V)> {
        self.e.iter().flatten().next().cloned()
    }
    pub fn last(&self) -> Option<(V, V)> {
        self.e.iter().rev().flatten().next().cloned()
    }
    pub fn clear(&mut self) {
        self.ix.clear();
        self.e.clear();
    }
    pub fn iter(&self) -> impl Iterator<Item = &(V, V)> {
        self.e.iter().flatten()
    }
    pub fn keys(&self) -> Vec<V> {
        self.iter().map(|x| x.0.clone()).collect()
    }
}

pub fn s(x: impl Into<String>) -> V {
    let x: String = x.into();
    V::Str(Rc::new(StrO { ascii: x.is_ascii(), s: x.into() }))
}
pub fn list(v: impl Into<VecDeque<V>>) -> V {
    V::List(Rc::new(ListO { v: RefCell::new(v.into()), deque: false, maxlen: None }))
}
pub fn tuple(v: Vec<V>) -> V {
    V::Tuple(Rc::new(v))
}
pub fn dict(d: Dict) -> V {
    V::Dict(Rc::new(DictO { d: RefCell::new(d), kind: DK::Plain, factory: V::None }))
}
pub fn set(d: Dict) -> V {
    V::Set(Rc::new(SetO { d: RefCell::new(d), frozen: false }))
}
pub fn big(b: BigInt) -> V {
    match b.to_i64() {
        Some(i) => V::Int(i),
        None => V::Big(Rc::new(b)),
    }
}
impl StrO {
    pub fn len(&self) -> usize {
        if self.ascii {
            self.s.len()
        } else {
            self.s.chars().count()
        }
    }
    pub fn at(&self, i: usize) -> char {
        if self.ascii {
            self.s.as_bytes()[i] as char
        } else {
            self.s.chars().nth(i).unwrap()
        }
    }
}
pub fn same(a: &V, b: &V) -> bool {
    match (a, b) {
        (V::None, V::None) => true,
        (V::Bool(a), V::Bool(b)) => a == b,
        (V::Int(a), V::Int(b)) => a == b,
        (V::Str(a), V::Str(b)) => a.s == b.s,
        (V::List(a), V::List(b)) => Rc::ptr_eq(a, b),
        (V::Tuple(a), V::Tuple(b)) => Rc::ptr_eq(a, b),
        (V::Dict(a), V::Dict(b)) => Rc::ptr_eq(a, b),
        (V::Set(a), V::Set(b)) => Rc::ptr_eq(a, b),
        (V::Obj(a), V::Obj(b)) => Rc::ptr_eq(a, b),
        (V::Fn(a), V::Fn(b)) => {
            Rc::ptr_eq(a, b)
                || match (&**a, &**b) {
                    (FnV::Builtin(a), FnV::Builtin(b)) => a == b,
                    (FnV::Class(a), FnV::Class(b)) => a == b,
                    _ => false,
                }
        }
        _ => false,
    }
}
