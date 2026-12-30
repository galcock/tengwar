//! Dynamic values for the reference engine.
use crate::ast::Func;
use num_bigint::BigInt;
use num_traits::ToPrimitive;
use std::cell::{Cell, RefCell};
use std::collections::VecDeque;

pub type HashMap<K, V> = std::collections::HashMap<K, V, std::hash::BuildHasherDefault<Fast>>;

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
    /// Start, step and length. Boxed, so that every value fits in two words.
    Range(Rc<(i64, i64, i64)>),
    Obj(Rc<ObjO>),
    Fn(Rc<FnV>),
    Iter(Rc<IterO>),
    Bytes(Rc<BytesO>),
    /// `keys()`, `values()` or `items()` of a dict
    View(Rc<DictO>, u8),
    Slice(Rc<[V; 3]>),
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
    Ordered,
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
    /// Attributes the class does not declare.
    pub x: RefCell<Vec<(Rc<str>, V)>>,
}
pub fn obj(class: u32, f: Vec<V>) -> V {
    V::Obj(Rc::new(ObjO { class, f: RefCell::new(f), x: RefCell::default() }))
}
pub struct BytesO {
    pub b: RefCell<Vec<u8>>,
    /// `bytearray`
    pub array: bool,
}
pub fn bytes(b: Vec<u8>) -> V {
    V::Bytes(Rc::new(BytesO { b: RefCell::new(b), array: false }))
}
/// Something that hands out values one at a time.
pub struct IterO {
    pub k: RefCell<It>,
    pub name: &'static str,
    /// What the generator returned.
    pub ret: RefCell<V>,
}
pub enum It {
    Done,
    /// Being advanced right now.
    Busy,
    Vec(std::vec::IntoIter<V>),
    /// A list, tuple or other sequence, read by position as it goes.
    Seq(V, i64),
    Range(i64, i64, i64),
    /// A dict or set that must not change size meanwhile.
    Keys(std::vec::IntoIter<V>, V, usize),
    Enum(V, V),
    Zip(Vec<V>, bool),
    Map(V, Vec<V>),
    Filter(V, V),
    /// One of several readers of the same iterator: the source, what was read so far, and where this one is.
    Tee(V, V, usize),
    /// `iter(f, end)`
    Until(V, V),
    Gen(Box<crate::iters::Gen>),
    Comp(Box<crate::iters::Comp>),
}
pub fn iter_of(k: It, name: &'static str) -> V {
    V::Iter(Rc::new(IterO { k: RefCell::new(k), name, ret: RefCell::new(V::None) }))
}
pub fn iter_vec(v: Vec<V>) -> V {
    iter_of(It::Vec(v.into_iter()), "generator")
}
pub enum FnV {
    User { f: Rc<Func>, free: Rc<Vec<V>>, bound: Option<V>, defs: Rc<Vec<V>> },
    Builtin(Rc<str>),
    Class(u32),
    /// Method of a built-in type, e.g. `xs.append` used as a value.
    Method(V, Rc<str>),
    /// `lru_cache` memo
    Memo(V, RefCell<Dict>, Cell<[i64; 2]>, Option<usize>),
    CmpKey(V),
    /// `functools.partial`
    Partial(V, Vec<V>, Vec<(Rc<str>, V)>),
    /// `super()`, or a method that `object` itself provides
    Super(u32, V, Option<Rc<str>>),
    /// `int | str`
    Union(Vec<V>),
    /// A small record the library hands out, such as what `cache_info()` returns.
    Bag(&'static str, Vec<(Rc<str>, V)>),
    Re(Rc<crate::re::Prog>),
    Match(crate::modules::MatchO),
    /// The state behind a `random.Random`
    Rng(RefCell<crate::num::Mt>),
    /// `object()`
    Object,
    /// 0 property, 1 classmethod, 2 staticmethod, around a decorated function
    Desc(u8, V),
    /// `operator.attrgetter` (true) or `itemgetter`
    Getter(bool, Vec<V>),
}
pub struct FileO {
    pub path: String,
    pub mode: u8,
    pub text: RefCell<String>,
    pub pos: Cell<usize>,
}

/// A quick hash for tables that only this process sees.
#[derive(Default, Clone, Copy)]
pub struct Fast(u64);
impl Fast {
    #[inline(always)]
    fn add(&mut self, x: u64) {
        let m = (self.0 ^ x ^ 0x243f_6a88_85a3_08d3) as u128 * 0x9e37_79b9_7f4a_7c15_u128;
        self.0 = (m as u64) ^ (m >> 64) as u64;
    }
}
impl Hasher for Fast {
    #[inline]
    fn finish(&self) -> u64 {
        self.0
    }
    #[inline]
    fn write(&mut self, b: &[u8]) {
        let mut c = b.chunks_exact(8);
        for x in &mut c {
            self.add(u64::from_le_bytes(x.try_into().unwrap()));
        }
        let r = c.remainder();
        let mut t = [0u8; 8];
        t[..r.len()].copy_from_slice(r);
        self.add(u64::from_le_bytes(t) ^ (b.len() as u64) << 56);
    }
    #[inline]
    fn write_u8(&mut self, x: u8) {
        self.add(x as u64)
    }
    #[inline]
    fn write_u32(&mut self, x: u32) {
        self.add(x as u64)
    }
    #[inline]
    fn write_u64(&mut self, x: u64) {
        self.add(x)
    }
    #[inline]
    fn write_i64(&mut self, x: i64) {
        self.add(x as u64)
    }
    #[inline]
    fn write_usize(&mut self, x: usize) {
        self.add(x as u64)
    }
}

#[derive(Clone, Default)]
pub struct Dict {
    ix: HashMap<K, usize>,
    e: Vec<Option<(V, V)>>,
}
#[derive(Clone)]
#[repr(transparent)]
struct K(V);
impl K {
    #[inline(always)]
    fn of(v: &V) -> &K {
        // SAFETY: `K` is `repr(transparent)` over `V`.
        unsafe { &*(v as *const V as *const K) }
    }
}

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
        V::Bytes(b) => b.b.borrow().hash(h),
        V::Fn(f) => match &**f {
            FnV::Builtin(n) => n.hash(h),
            FnV::Class(c) => c.hash(h),
            _ => (Rc::as_ptr(f) as *const u8 as usize).hash(h),
        },
        _ => {}
    }
}
pub fn hash_i64(v: &V) -> i64 {
    match v {
        V::Int(i) if (0..1 << 60).contains(i) => return *i,
        V::Bool(b) => return *b as i64,
        V::Obj(_) => return crate::interp::obj_hash(v),
        _ => {}
    }
    if let Some(h) = py_hash(v) {
        return if h == -1 { -2 } else { h };
    }
    let mut h = std::collections::hash_map::DefaultHasher::new();
    hash_v(v, &mut h);
    (h.finish() >> 1) as i64
}
/// Hashes of numbers, and of tuples of them, are the same in every Python.
fn py_hash(v: &V) -> Option<i64> {
    const P: i64 = (1 << 61) - 1;
    Some(match v {
        V::Int(i) => match (i.unsigned_abs() % P as u64) as i64 {
            _ if *i == -1 => -2,
            h if *i < 0 => -h,
            h => h,
        },
        V::Bool(b) => *b as i64,
        V::Big(b) => (&**b % P).to_i64()?,
        V::Float(f) => crate::modules::py_hash_float(*f),
        V::Tuple(t) => {
            let mut a: u64 = 2870177450012600261;
            for x in t.iter() {
                let h = match py_hash(x)? {
                    -1 => -2,
                    h => h,
                };
                a = a.wrapping_add((h as u64).wrapping_mul(14029467366897019727)).rotate_left(31).wrapping_mul(11400714785074694791);
            }
            a = a.wrapping_add(t.len() as u64 ^ (2870177450012600261 ^ 3527539));
            if a == u64::MAX {
                1546275796
            } else {
                a as i64
            }
        }
        _ => return None,
    })
}

impl Dict {
    pub fn len(&self) -> usize {
        self.ix.len()
    }
    pub fn get(&self, k: &V) -> Option<&V> {
        self.ix.get(K::of(k)).map(|i| &self.e[*i].as_ref().unwrap().1)
    }
    pub fn has(&self, k: &V) -> bool {
        self.ix.contains_key(K::of(k))
    }
    pub fn insert(&mut self, k: V, v: V) {
        if let Some(i) = self.ix.get(K::of(&k)) {
            self.e[*i].as_mut().unwrap().1 = v;
        } else {
            self.ix.insert(K(k.clone()), self.e.len());
            self.e.push(Some((k, v)));
        }
    }
    pub fn remove(&mut self, k: &V) -> Option<V> {
        let i = self.ix.remove(K::of(k))?;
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
pub fn range(start: i64, step: i64, len: i64) -> V {
    V::Range(Rc::new((start, step, len)))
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
        (V::Iter(a), V::Iter(b)) => Rc::ptr_eq(a, b),
        (V::Bytes(a), V::Bytes(b)) => Rc::ptr_eq(a, b),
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
