//! What compiled programs call for everything that is not plain arithmetic.
//! A caught error becomes an exception object; an uncaught or unusual one hands the
//! program to the reference engine, which reports it exactly.
#![allow(clippy::missing_safety_doc, clippy::not_unsafe_ptr_arg_deref)]
use crate::calls::{MATH1, MATH2, STR_MAP, STR_TEST};
use crate::gc::*;
use crate::host;
use crate::ir::*;
use crate::num;
use std::cmp::Ordering;
use std::ptr::null_mut;

pub type I = i64;
pub type F = f64;
const NOARG: i64 = i64::MIN;
const TOMB: i64 = -1;
/// `Dict` header flags.
const COUNTER: u64 = 1 << 36;
const FFLOAT: u64 = 1 << 37;
const SHARED: u64 = 1 << 32;
const GROWS: u64 = 1 << 33;

pub trait Abi {
    const R: Rep;
}
impl Abi for I {
    const R: Rep = Rep::I;
}
impl Abi for F {
    const R: Rep = Rep::F;
}
impl Abi for P {
    const R: Rep = Rep::P;
}
impl Abi for () {
    const R: Rep = Rep::V;
}
pub struct RtFn {
    pub name: &'static str,
    pub addr: *const u8,
    pub args: Vec<Rep>,
    pub ret: Rep,
}
macro_rules! rt {
    (@r) => { Rep::V };
    (@r $t:ty) => { <$t as Abi>::R };
    ($(fn $n:ident($($a:ident: $t:ty),*) $(-> $r:ty)? $b:block)*) => {
        $(pub unsafe extern "C" fn $n($($a: $t),*) $(-> $r)? $b)*
        pub fn table() -> Vec<RtFn> {
            vec![$(RtFn {
                name: stringify!($n),
                addr: $n as *const () as *const u8,
                args: vec![$(<$t as Abi>::R),*],
                ret: rt!(@r $($r)?),
            }),*]
        }
    };
}
/// These never raise and never run user code.
pub const QUIET: &[&str] = &[
    "box_num", "box_int", "box_bool", "box_float", "list_new", "list_reserve", "list_cat", "list_mul", "list_slice", "list_as", "list_tag",
    "list_copy", "list_reverse", "list_clear", "list_grow", "str_list", "str_mul", "str_cmp", "str_eq", "str_has", "char_at", "str_slice",
    "dict_new", "dict_next", "dict_entry", "dict_len", "counter_new", "is_a", "type_name", "f_floordiv", "f_mod", "int_str", "print",
    "print_int", "cat", "str_map", "str_test", "strip", "replace", "affix", "splitlines", "justify", "zfill", "now", "rand", "bit_length",
    "bit_count", "is_integer", "radix", "alloc", "mul_mod", "true_div", "deque_push", "deque_pushleft", "deque_max", "deque_trim",
    "deque_rotate", "lazy", "sum_end", "round_n", "ddict_new", "argv", "dyn_tid", "flush", "flt_str",
];

// ---------------------------------------------------------------- basics

/// Where the last run gave up, for `--verbose`.
pub static mut WHY: Option<&'static std::panic::Location<'static>> = None;
/// The error a program died of, when that is why it stopped.
pub static mut RAISED: Option<(String, String)> = None;
#[track_caller]
#[cold]
pub fn bail() -> ! {
    unsafe {
        WHY = Some(std::panic::Location::caller());
        tw_exit(EX_DEOPT)
    }
}
/// Something visible is about to happen: not in work done ahead of time.
#[inline(always)]
#[track_caller]
fn seen() {
    if cx().lazy > 0 {
        bail()
    }
}
#[inline(always)]
unsafe fn tid(p: P) -> u32 {
    *(p as *const u32)
}
#[inline(always)]
unsafe fn ld(p: P, o: usize) -> i64 {
    *(p.add(o) as *const i64)
}
#[inline(always)]
unsafe fn st(p: P, o: usize, v: i64) {
    *(p.add(o) as *mut i64) = v
}
#[inline(always)]
fn ty(t: u32) -> &'static RtTy {
    &cx().types[t as usize]
}
#[inline(always)]
pub fn txt(p: P) -> &'static str {
    unsafe {
        let s = &*(p as *const Str);
        std::str::from_utf8_unchecked(std::slice::from_raw_parts(s.ptr, s.len as usize))
    }
}
pub fn mk(s: &str) -> P {
    let b = s.as_bytes();
    if b.len() == 1 {
        return cx().chars[b[0] as usize];
    }
    let p = cx().alloc(40 + b.len().max(8), T_STR);
    unsafe { put_str(p, s) };
    p
}
fn mk_char(c: char) -> P {
    mk(c.encode_utf8(&mut [0; 4]))
}
fn boxed(t: u32, v: i64) -> P {
    let p = cx().alloc(16, t);
    unsafe { st(p, 8, v) };
    p
}
/// Any slot as a value that carries its type.
fn dynamic(t: u32, v: i64) -> P {
    match ty(t) {
        RtTy::Int | RtTy::Float | RtTy::Bool => boxed(t, v),
        RtTy::Num => bail(),
        RtTy::NoneT => null_mut(),
        _ => v as P,
    }
}
/// Look inside a dynamic value: its real type and slot.
#[inline]
fn norm(t: u32, v: i64) -> (u32, i64) {
    match ty(t) {
        RtTy::Int | RtTy::Float | RtTy::Bool | RtTy::Str | RtTy::NoneT => (t, v),
        RtTy::Num => {
            let f = f64::from_bits(v as u64);
            if f.fract() == 0.0 {
                bail()
            }
            (T_FLOAT, v)
        }
        _ if v == 0 => (T_NONE, 0),
        _ => unsafe {
            let k = tid(v as P);
            if k == T_INT || k == T_FLOAT || k == T_BOOL {
                (k, ld(v as P, 8))
            } else {
                (k, v)
            }
        },
    }
}
/// The same, where it does not matter whether a number is written `2` or `2.0`.
#[inline]
fn value(t: u32, v: i64) -> (u32, i64) {
    if t == T_NUM {
        (T_FLOAT, v)
    } else {
        norm(t, v)
    }
}
struct NoGc;
impl NoGc {
    fn new() -> NoGc {
        cx().nogc += 1;
        NoGc
    }
}
impl Drop for NoGc {
    fn drop(&mut self) {
        cx().nogc -= 1;
    }
}

/// Raise a built-in exception.
#[cold]
#[track_caller]
fn throw(name: &str, msg: &str) {
    if cx().tries == 0 || cx().lazy > 0 {
        unsafe { RAISED = Some((name.into(), msg.into())) };
        bail()
    }
    let m = mk(msg);
    throw_with(name, Some(m))
}
#[cold]
#[track_caller]
fn throw_with(name: &str, arg: Option<P>) {
    let c = cx();
    if c.tries == 0 || c.lazy > 0 {
        bail()
    }
    let Some(k) = c.classes.iter().rposition(|k| k.is_exc && k.name == name) else { bail() };
    throw_class(k as u32, arg)
}
fn throw_class(k: u32, arg: Option<P>) {
    let c = cx();
    unsafe {
        let _g = NoGc::new();
        let l = list_new(T_ARGS as i64, 1);
        if let Some(a) = arg {
            push(l, a as i64);
        }
        let n = c.classes[k as usize].fields.len();
        let o = c.alloc(8 + 8 * n, T_CLASS0 + k);
        for i in 0..n {
            st(o, 8 + 8 * i, 0);
        }
        st(o, 8, l as i64);
        c.exc = o;
    }
}
fn host_err(e: String) {
    let (n, m) = e.split_once(':').unwrap_or(("OSError", &e));
    throw(n, m)
}
unsafe fn call_p(f: u32, a: P) -> i64 {
    let f: extern "C" fn(P) -> i64 = std::mem::transmute(cx().fns[f as usize]);
    f(a)
}
unsafe fn call_pp(f: u32, a: P, b: P) -> i64 {
    let f: extern "C" fn(P, P) -> i64 = std::mem::transmute(cx().fns[f as usize]);
    f(a, b)
}
#[inline(always)]
fn failing() -> bool {
    !cx().exc.is_null()
}

// ---------------------------------------------------------------- text

pub fn str_hash(p: P) -> i64 {
    unsafe {
        let s = &mut *(p as *mut Str);
        if s.hash == 0 {
            let b = std::slice::from_raw_parts(s.ptr, s.len as usize);
            let mut h = 0x9E37_79B9_7F4A_7C15u64 ^ b.len() as u64;
            let mix = |h: u64, w: u64| {
                let m = (h ^ w) as u128 * 0xff51_afd7_ed55_8ccd_u128;
                m as u64 ^ (m >> 64) as u64
            };
            let mut c = b.chunks_exact(8);
            for w in &mut c {
                h = mix(h, u64::from_le_bytes(w.try_into().unwrap()));
            }
            let mut w = 0;
            for (i, x) in c.remainder().iter().enumerate() {
                w |= (*x as u64) << (8 * i);
            }
            s.hash = ((mix(h, w) >> 1) as i64).max(1);
        }
        s.hash
    }
}
#[inline(always)]
unsafe fn seq_eq(a: P, b: P) -> bool {
    a == b || {
        let (x, y) = (&*(a as *const Str), &*(b as *const Str));
        x.len == y.len && txt(a) == txt(b)
    }
}
/// Part of a string, sharing storage when that is cheaper than copying.
unsafe fn sub(p: P, off: usize, len: usize, count: usize) -> P {
    let s = &*(p as *const Str);
    if len < 512 {
        return mk(std::str::from_utf8_unchecked(std::slice::from_raw_parts(s.ptr.add(off), len)));
    }
    if len == s.len as usize {
        return p;
    }
    let ptr = s.ptr.add(off);
    let buf = if s.shared() { s.buf } else { p };
    let r = cx().alloc(48, T_STR);
    *(r as *mut Str) = Str { h: T_STR as u64 | SHARED, len: len as i64, hash: 0, count: count as i64, ptr, buf };
    r
}
fn strs<'a>(it: impl Iterator<Item = &'a str>) -> P {
    unsafe {
        let l = list_new(T_STRS as i64, 0);
        for x in it {
            let s = mk(x);
            push(l, s as i64);
        }
        l
    }
}
fn raw(size: usize) -> P {
    cx().alloc(size, T_RAW)
}

// ---------------------------------------------------------------- lists

#[inline(always)]
unsafe fn li(p: P) -> &'static mut List {
    &mut *(p as *mut List)
}
#[inline(always)]
pub unsafe fn push(p: P, v: i64) {
    let l = li(p);
    if l.len == l.cap {
        list_grow(p);
    }
    *l.data.add(l.len as usize) = v;
    l.len += 1;
}
unsafe fn items(p: P) -> &'static mut [i64] {
    let l = li(p);
    if l.len == 0 {
        return &mut [];
    }
    std::slice::from_raw_parts_mut(l.data, l.len as usize)
}
unsafe fn elem(p: P) -> u32 {
    match ty(tid(p)) {
        RtTy::List(e, _) => *e,
        _ => bail(),
    }
}
unsafe fn list_from(t: u32, v: &[i64]) -> P {
    let l = list_new(t as i64, v.len() as i64);
    if !v.is_empty() {
        std::ptr::copy_nonoverlapping(v.as_ptr(), li(l).data, v.len());
        li(l).len = v.len() as i64;
    }
    l
}
fn fix(i: i64, n: i64) -> i64 {
    if i < 0 {
        i + n
    } else {
        i
    }
}
fn opt(i: i64) -> Option<i64> {
    (i != NOARG).then_some(i)
}

/// Anything with positions: kind (0 list, 1 deque, 2 tuple), length, item.
unsafe fn seq(t: u32, v: i64) -> Option<(u8, usize)> {
    match ty(t) {
        RtTy::List(_, k) => {
            let c = match k {
                LK::List | LK::Iter => 0,
                LK::Deque => 1,
                LK::Tuple => 2,
            };
            Some((c, li(v as P).len as usize))
        }
        RtTy::Tuple(e) => Some((2, e.len())),
        _ => None,
    }
}
#[inline]
unsafe fn at(t: u32, v: i64, i: usize) -> (u32, i64) {
    match ty(t) {
        RtTy::List(e, _) => (*e, *li(v as P).data.add(i)),
        RtTy::Tuple(e) => (e[i], ld(v as P, 8 + 8 * i)),
        _ => bail(),
    }
}

// ---------------------------------------------------------------- comparing

fn number(t: u32, v: i64) -> Option<Result<i64, f64>> {
    match t {
        T_INT | T_BOOL => Some(Ok(v)),
        T_FLOAT => Some(Err(f64::from_bits(v as u64))),
        _ => None,
    }
}
fn num_cmp(a: Result<i64, f64>, b: Result<i64, f64>) -> Option<Ordering> {
    match (a, b) {
        (Ok(a), Ok(b)) => Some(a.cmp(&b)),
        (Err(a), Err(b)) => a.partial_cmp(&b),
        (Ok(a), Err(b)) => crate::interp::cmp_if(a, b),
        (Err(a), Ok(b)) => crate::interp::cmp_if(b, a).map(|o| o.reverse()),
    }
}
pub unsafe fn eq(ta: u32, a: i64, tb: u32, b: i64) -> bool {
    if ta == tb {
        match ta {
            T_INT | T_BOOL => return a == b,
            T_FLOAT | T_NUM => return f64::from_bits(a as u64) == f64::from_bits(b as u64),
            T_STR => return seq_eq(a as P, b as P),
            _ => {}
        }
    }
    let ((ta, a), (tb, b)) = (value(ta, a), value(tb, b));
    if let (Some(x), Some(y)) = (number(ta, a), number(tb, b)) {
        return num_cmp(x, y) == Some(Ordering::Equal);
    }
    if ta == T_STR && tb == T_STR {
        return seq_eq(a as P, b as P);
    }
    if let (Some((k, n)), Some((l, m))) = (seq(ta, a), seq(tb, b)) {
        if k != l || n != m {
            return false;
        }
        for i in 0..n {
            if failing() || i >= seq(ta, a).unwrap().1 || i >= seq(tb, b).unwrap().1 {
                return false;
            }
            let (x, y) = (at(ta, a, i), at(tb, b, i));
            if !eq(x.0, x.1, y.0, y.1) {
                return false;
            }
        }
        return true;
    }
    match (ty(ta), ty(tb)) {
        (RtTy::Dict(_, va), RtTy::Dict(kb, vb)) => {
            let (x, y) = (di(a as P), di(b as P));
            let same = ty(ta) == ty(tb);
            if x.len != y.len {
                return false;
            }
            let RtTy::Dict(ka, _) = ty(ta) else { bail() };
            for i in 0..x.used as usize {
                let e = *x.ents.add(i);
                if e.hash == TOMB {
                    continue;
                }
                let j = if same {
                    find(b as P, e.key)
                } else {
                    (0..y.used as usize).find(|j| {
                        let f = *y.ents.add(*j);
                        f.hash != TOMB && eq(*ka, e.key, *kb, f.key)
                    })
                };
                let Some(j) = j else { return false };
                if !eq(*va, e.val, *vb, (*y.ents.add(j)).val) {
                    return false;
                }
            }
            true
        }
        (RtTy::Set(ka, _), RtTy::Set(kb, _)) => {
            let (x, y) = (di(a as P), di(b as P));
            if x.len != y.len {
                return false;
            }
            if ka != kb {
                bail()
            }
            (0..x.used as usize).all(|i| {
                let e = *x.ents.add(i);
                e.hash == TOMB || find(b as P, e.key).is_some()
            })
        }
        (RtTy::Class(ca), _) | (_, RtTy::Class(ca)) => {
            let c = cx();
            let (k, o, x) = if ty(ta) == &RtTy::Class(*ca) { (&c.classes[*ca as usize], a, (tb, b)) } else { (&c.classes[*ca as usize], b, (ta, a)) };
            if let Some(f) = k.eq {
                if x.0 != T_CLASS0 + ca {
                    // `__eq__` may accept other classes; only the reference engine can say.
                    if matches!(ty(x.0), RtTy::Class(_)) {
                        bail()
                    }
                    return false;
                }
                return call_pp(f, o as P, x.1 as P) != 0;
            }
            if a == b {
                return true;
            }
            if !k.dataclass || ta != tb {
                return false;
            }
            for (i, f) in k.fields.iter().enumerate() {
                if f.2 & 2 != 0 && !eq(f.1, ld(a as P, 8 + 8 * i), f.1, ld(b as P, 8 + 8 * i)) {
                    return false;
                }
            }
            true
        }
        _ => ta == tb && a == b,
    }
}
/// Three-way order; `None` when the values are unordered (NaN).
pub unsafe fn order(ta: u32, a: i64, tb: u32, b: i64) -> Option<Ordering> {
    let ((ta, a), (tb, b)) = (value(ta, a), value(tb, b));
    if let (Some(x), Some(y)) = (number(ta, a), number(tb, b)) {
        return num_cmp(x, y);
    }
    if ta == T_STR && tb == T_STR {
        return Some(txt(a as P).as_bytes().cmp(txt(b as P).as_bytes()));
    }
    if let (Some((k, n)), Some((l, m))) = (seq(ta, a), seq(tb, b)) {
        if k != l {
            bail()
        }
        for i in 0..n.min(m) {
            let (x, y) = (at(ta, a, i), at(tb, b, i));
            if failing() {
                return None;
            }
            if !eq(x.0, x.1, y.0, y.1) {
                return order(x.0, x.1, y.0, y.1);
            }
        }
        return Some(n.cmp(&m));
    }
    if let (RtTy::Class(ca), RtTy::Class(cb)) = (ty(ta), ty(tb)) {
        let k = &cx().classes[*ca as usize];
        if let (Some(f), true) = (k.lt, ca == cb) {
            if call_pp(f, a as P, b as P) != 0 {
                return Some(Ordering::Less);
            }
            if failing() {
                return None;
            }
            return Some(if call_pp(f, b as P, a as P) != 0 { Ordering::Greater } else { Ordering::Equal });
        }
        if k.ordered && ca == cb {
            for (i, f) in k.fields.iter().enumerate() {
                let (x, y) = (ld(a as P, 8 + 8 * i), ld(b as P, 8 + 8 * i));
                if f.2 & 2 != 0 && !eq(f.1, x, f.1, y) {
                    return order(f.1, x, f.1, y);
                }
            }
            return Some(Ordering::Equal);
        }
    }
    bail()
}
fn three(o: Option<Ordering>) -> i64 {
    match o {
        Some(Ordering::Less) => -1,
        Some(Ordering::Equal) => 0,
        Some(Ordering::Greater) => 1,
        None => 2,
    }
}
fn mix(h: u64) -> i64 {
    let m = h.wrapping_mul(0x9E37_79B9_7F4A_7C15);
    ((m ^ (m >> 32)) & i64::MAX as u64) as i64
}
unsafe fn hash_of(t: u32, v: i64) -> i64 {
    let (t, v) = value(t, v);
    match t {
        T_INT | T_BOOL => return mix(v as u64),
        T_FLOAT => {
            let f = f64::from_bits(v as u64);
            return if f.fract() == 0.0 && f.abs() < 9.2e18 { mix(f as i64 as u64) } else { mix(f.to_bits() ^ 0x5555) };
        }
        T_STR => return str_hash(v as P),
        T_NONE => return 0x1234567,
        _ => {}
    }
    if let Some((k, n)) = seq(t, v) {
        if k != 2 {
            bail()
        }
        let mut h = 0x345678u64;
        for i in 0..n {
            let x = at(t, v, i);
            h = (h.rotate_left(13) ^ hash_of(x.0, x.1) as u64).wrapping_mul(0x9FB2_1C65_1E98_DF25);
        }
        return mix(h);
    }
    match ty(t) {
        RtTy::Class(c) => {
            let k = &cx().classes[*c as usize];
            if let Some(f) = k.hash {
                return mix(call_p(f, v as P) as u64);
            }
            if !k.hashable {
                bail()
            }
            if k.dataclass {
                let mut h = 0x987654u64;
                for (i, f) in k.fields.iter().enumerate() {
                    if f.2 & 2 != 0 {
                        h = (h.rotate_left(13) ^ hash_of(f.1, ld(v as P, 8 + 8 * i)) as u64).wrapping_mul(0x9FB2_1C65_1E98_DF25);
                    }
                }
                return mix(h);
            }
            mix(v as u64 >> 4)
        }
        RtTy::Set(e, true) => {
            let d = di(v as P);
            let mut h = 0;
            for i in 0..d.used as usize {
                let x = *d.ents.add(i);
                if x.hash != TOMB {
                    h ^= mix(hash_of(*e, x.key) as u64);
                }
            }
            mix(h as u64)
        }
        RtTy::Fn => mix(v as u64 >> 4),
        _ => bail(),
    }
}

// ---------------------------------------------------------------- dicts and sets

#[inline(always)]
unsafe fn di(p: P) -> &'static mut Dict {
    &mut *(p as *mut Dict)
}
#[inline(always)]
fn key_ty(p: P) -> (u32, u32) {
    unsafe {
        match ty(tid(p)) {
            RtTy::Dict(k, v) => (*k, *v),
            RtTy::Set(k, _) => (*k, T_NONE),
            _ => bail(),
        }
    }
}
#[inline(always)]
unsafe fn khash(d: &Dict, p: P, k: i64) -> i64 {
    match d.h >> 32 & 7 {
        0 => mix(k as u64),
        1 => {
            let h = (*(k as *const Str)).hash;
            if h != 0 { h } else { str_hash(k as P) }
        }
        _ => hash_of(key_ty(p).0, k),
    }
}
#[inline(always)]
unsafe fn kfind(d: &Dict, p: P, k: i64, h: i64) -> Option<usize> {
    let kind = d.h >> 32 & 7;
    let same = |e: &Ent| {
        e.hash == h
            && match kind {
                0 => e.key == k,
                1 => seq_eq(e.key as P, k as P),
                _ => {
                    let t = key_ty(p).0;
                    e.key == k && t != T_FLOAT && t != T_NUM || eq(t, e.key, t, k)
                }
            }
    };
    if d.index.is_null() {
        return (0..d.used as usize).find(|i| same(&*d.ents.add(*i)));
    }
    let mut i = h & d.mask;
    loop {
        let x = *d.index.add(i as usize);
        if x == 0 {
            return None;
        }
        if x != u32::MAX && same(&*d.ents.add(x as usize - 1)) {
            return Some(x as usize - 1);
        }
        i = (i + 1) & d.mask;
    }
}
unsafe fn find(p: P, k: i64) -> Option<usize> {
    let d = di(p);
    if d.len == 0 {
        // Unhashable keys still have to fail.
        if d.h >> 32 & 7 == 2 {
            khash(d, p, k);
        }
        return None;
    }
    let h = khash(d, p, k);
    kfind(d, p, k, h)
}
#[cold]
unsafe fn dict_grow(p: P) {
    let d = di(p);
    let cap = if d.len * 2 >= d.cap { (d.cap * 2).max(4) } else { d.cap };
    let ents = raw(8 + 24 * cap as usize).add(8) as *mut Ent;
    let mut n = 0;
    for i in 0..d.used as usize {
        let e = *d.ents.add(i);
        if e.hash != TOMB {
            *ents.add(n) = e;
            n += 1;
        }
    }
    let old = d.ents;
    let (mut index, mut mask) = (null_mut(), 0);
    if cap > 8 {
        let m = (cap as usize * 2).next_power_of_two();
        index = raw(8 + 4 * m).add(8) as *mut u32;
        std::ptr::write_bytes(index, 0, m);
        mask = m as i64 - 1;
        for i in 0..n {
            let mut j = (*ents.add(i)).hash & mask;
            while *index.add(j as usize) != 0 {
                j = (j + 1) & mask;
            }
            *index.add(j as usize) = i as u32 + 1;
        }
    }
    if !old.is_null() {
        let oi = d.index;
        cx().release((old as P).sub(8));
        if !oi.is_null() {
            cx().release((oi as P).sub(8));
        }
    }
    d.ents = ents;
    d.index = index;
    d.mask = mask;
    d.used = n as i64;
    d.first = 0;
    d.cap = cap;
}
/// Add a key known to be missing.
unsafe fn insert(p: P, k: i64, v: i64, h: i64) -> usize {
    let d = di(p);
    if d.used == d.cap {
        dict_grow(p);
    }
    let n = d.used as usize;
    *d.ents.add(n) = Ent { hash: h, key: k, val: v };
    d.used += 1;
    d.len += 1;
    if !d.index.is_null() {
        let mut j = h & d.mask;
        loop {
            let x = *d.index.add(j as usize);
            if x == 0 || x == u32::MAX {
                break;
            }
            j = (j + 1) & d.mask;
        }
        *d.index.add(j as usize) = n as u32 + 1;
    }
    n
}
#[inline(always)]
unsafe fn put(p: P, k: i64, v: i64) {
    let d = di(p);
    let h = khash(d, p, k);
    match kfind(d, p, k, h) {
        Some(i) => (*d.ents.add(i)).val = v,
        None => {
            insert(p, k, v, h);
        }
    }
}
unsafe fn drop_at(p: P, i: usize) {
    let d = di(p);
    let e = &mut *d.ents.add(i);
    if !d.index.is_null() {
        let mut j = e.hash & d.mask;
        while *d.index.add(j as usize) != i as u32 + 1 {
            j = (j + 1) & d.mask;
        }
        *d.index.add(j as usize) = u32::MAX;
    }
    *e = Ent { hash: TOMB, key: 0, val: 0 };
    d.len -= 1;
    while d.used > 0 && (*d.ents.add(d.used as usize - 1)).hash == TOMB {
        d.used -= 1;
    }
    if d.len == 0 {
        d.used = 0;
        d.first = 0;
        if !d.index.is_null() {
            std::ptr::write_bytes(d.index, 0, d.mask as usize + 1);
        }
    }
}
unsafe fn live(p: P) -> impl Iterator<Item = Ent> {
    let d = di(p);
    (0..d.used as usize).map(move |i| *d.ents.add(i)).filter(|e| e.hash != TOMB)
}
#[cold]
unsafe fn key_error(p: P, k: i64) {
    if cx().tries == 0 || cx().lazy > 0 {
        let mut s = String::new();
        show(&mut s, key_ty(p).0, k, true, 0);
        RAISED = Some(("KeyError".into(), s));
        bail()
    }
    let b = dynamic(key_ty(p).0, k);
    throw_with("KeyError", Some(b))
}
/// Value for a missing key, if this dict makes them up.
unsafe fn missing(p: P, k: i64) -> Option<usize> {
    let d = di(p);
    if d.h & COUNTER != 0 {
        let h = khash(d, p, k);
        return Some(insert(p, k, 0, h));
    }
    if !d.factory.is_null() {
        let f = d.factory;
        let code = ld(f, 8);
        let v = if d.h & FFLOAT != 0 {
            let g: extern "C" fn(P) -> f64 = std::mem::transmute(code);
            g(f).to_bits() as i64
        } else {
            let g: extern "C" fn(P) -> i64 = std::mem::transmute(code);
            g(f)
        };
        if failing() {
            return None;
        }
        // The factory may have used this very dict.
        let h = khash(d, p, k);
        return Some(match kfind(d, p, k, h) {
            Some(i) => {
                (*d.ents.add(i)).val = v;
                i
            }
            None => insert(p, k, v, h),
        });
    }
    key_error(p, k);
    None
}
static mut SINK: i64 = 0;

// ---------------------------------------------------------------- showing

fn show_str(t: u32, v: i64) -> String {
    let mut o = String::new();
    unsafe { show(&mut o, t, v, false, 0) };
    o
}
fn show_repr(t: u32, v: i64) -> String {
    let mut o = String::new();
    unsafe { show(&mut o, t, v, true, 0) };
    o
}
fn push_int(o: &mut String, v: i64) {
    let mut b = [0u8; 20];
    o.push_str(int_text(v, &mut b));
}
fn int_text(v: i64, b: &mut [u8; 20]) -> &str {
    let mut u = v.unsigned_abs();
    let mut i = 20;
    loop {
        i -= 1;
        b[i] = b'0' + (u % 10) as u8;
        u /= 10;
        if u == 0 {
            break;
        }
    }
    if v < 0 {
        i -= 1;
        b[i] = b'-';
    }
    unsafe { std::str::from_utf8_unchecked(&b[i..]) }
}
unsafe fn show(o: &mut String, t: u32, v: i64, r: bool, depth: u32) {
    if depth > 150 || failing() {
        if failing() {
            return;
        }
        bail()
    }
    if let RtTy::List(_, LK::Iter) = ty(t) {
        bail()
    }
    let (t, v) = norm(t, v);
    let list = |o: &mut String, it: &mut dyn Iterator<Item = (u32, i64)>| {
        for (i, x) in it.enumerate() {
            if i > 0 {
                o.push_str(", ");
            }
            show(o, x.0, x.1, true, depth + 1);
        }
    };
    match t {
        T_INT => return push_int(o, v),
        T_FLOAT => return o.push_str(&num::float_repr(f64::from_bits(v as u64))),
        T_BOOL => return o.push_str(if v != 0 { "True" } else { "False" }),
        T_NONE => return o.push_str("None"),
        T_STR => {
            return if r { o.push_str(&num::str_repr(txt(v as P))) } else { o.push_str(txt(v as P)) };
        }
        _ => {}
    }
    match ty(t) {
        RtTy::List(_, LK::Iter) => bail(),
        RtTy::List(e, k) => {
            let n = li(v as P).len;
            let (a, b) = match k {
                LK::Tuple => ("(", if n == 1 { ",)" } else { ")" }),
                LK::Deque => ("deque([", "])"),
                _ => ("[", "]"),
            };
            o.push_str(a);
            let mut i = 0;
            let e = *e;
            list(o, &mut std::iter::from_fn(|| {
                let l = li(v as P);
                i += 1;
                (i <= l.len as usize).then(|| (e, *l.data.add(i - 1)))
            }));
            if *k == LK::Deque && li(v as P).max >= 0 {
                o.push_str("], maxlen=");
                push_int(o, li(v as P).max);
                o.push(')');
            } else {
                o.push_str(b);
            }
        }
        RtTy::Tuple(e) => {
            o.push('(');
            list(o, &mut e.iter().enumerate().map(|(i, t)| (*t, ld(v as P, 8 + 8 * i))));
            o.push_str(if e.len() == 1 { ",)" } else { ")" });
        }
        RtTy::Set(e, frozen) => {
            let n = di(v as P).len;
            if n == 0 {
                return o.push_str(if *frozen { "frozenset()" } else { "set()" });
            }
            o.push_str(if *frozen { "frozenset({" } else { "{" });
            list(o, &mut live(v as P).map(|x| (*e, x.key)));
            o.push_str(if *frozen { "})" } else { "}" });
        }
        RtTy::Dict(kt, vt) => {
            let d = di(v as P);
            let mut es: Vec<Ent> = live(v as P).collect();
            let mut end = "}";
            if d.h & COUNTER != 0 {
                if es.is_empty() {
                    return o.push_str("Counter()");
                }
                es.sort_by(|a, b| b.val.cmp(&a.val));
                o.push_str("Counter({");
                end = "})";
            } else if !d.factory.is_null() {
                o.push_str("defaultdict(");
                o.push_str(txt(d.label));
                o.push_str(", {");
                end = "})";
            } else {
                o.push('{');
            }
            for (i, e) in es.iter().enumerate() {
                if i > 0 {
                    o.push_str(", ");
                }
                show(o, *kt, e.key, true, depth + 1);
                o.push_str(": ");
                show(o, *vt, e.val, true, depth + 1);
            }
            o.push_str(end);
        }
        RtTy::Class(c) => {
            let k = &cx().classes[*c as usize];
            let p = v as P;
            if let (Some(f), false) = (k.str, r) {
                let s = call_p(f, p) as P;
                return if !failing() { o.push_str(txt(s)) };
            }
            if k.is_exc && !r {
                return exc_text(o, *c, p, depth);
            }
            if k.is_enum && !r {
                o.push_str(&k.name);
                o.push('.');
                return o.push_str(txt(ld(p, 8) as P));
            }
            if let Some(f) = k.repr {
                let s = call_p(f, p) as P;
                return if !failing() { o.push_str(txt(s)) };
            }
            if k.is_exc {
                o.push_str(&k.name);
                o.push('(');
                let a = ld(p, 8) as P;
                if !a.is_null() {
                    list(o, &mut items(a).iter().map(|x| (T_DYN, *x)));
                }
                return o.push(')');
            }
            if k.is_enum {
                o.push_str(&format!("<{}.{}: ", k.name, txt(ld(p, 8) as P)));
                show(o, k.fields[1].1, ld(p, 16), true, depth + 1);
                return o.push('>');
            }
            if !k.dataclass {
                bail()
            }
            o.push_str(&k.name);
            o.push('(');
            let mut n = 0;
            for (i, f) in k.fields.iter().enumerate() {
                if f.2 & 1 != 0 {
                    if n > 0 {
                        o.push_str(", ");
                    }
                    n += 1;
                    o.push_str(&f.0);
                    o.push('=');
                    show(o, f.1, ld(p, 8 + 8 * i), true, depth + 1);
                }
            }
            o.push(')');
        }
        _ => bail(),
    }
}
unsafe fn exc_text(o: &mut String, c: u32, p: P, depth: u32) {
    let a = ld(p, 8) as P;
    let a: &[i64] = if a.is_null() { &[] } else { items(a) };
    match a {
        [] => {}
        [x] => {
            let mut k = Some(c);
            let mut quoted = false;
            while let Some(i) = k {
                quoted |= cx().classes[i as usize].name == "KeyError";
                k = cx().classes[i as usize].parent;
            }
            show(o, T_DYN, *x, quoted, depth + 1)
        }
        a => {
            o.push('(');
            for (i, x) in a.iter().enumerate() {
                if i > 0 {
                    o.push_str(", ");
                }
                show(o, T_DYN, *x, true, depth + 1);
            }
            o.push(')')
        }
    }
}
fn spec(p: P) -> num::Spec {
    // Format texts repeat, so remember the last few.
    match num::parse_spec(txt(p)) {
        Ok(s) => s,
        Err(_) => bail(),
    }
}
fn done(r: Result<String, String>) -> P {
    match r {
        Ok(s) => mk(&s),
        Err(_) => bail(),
    }
}
unsafe fn fmt_val(t: u32, v: i64, s: P) -> P {
    let (t, v) = norm(t, v);
    if txt(s).is_empty() {
        return mk(&show_str(t, v));
    }
    let sp = spec(s);
    match t {
        T_INT | T_BOOL if matches!(sp.ty, 'e' | 'E' | 'f' | 'F' | 'g' | 'G' | '%') => done(num::fmt_float(&sp, v as f64)),
        T_INT => done(num::fmt_int(&sp, &v.into())),
        T_FLOAT => done(num::fmt_float(&sp, f64::from_bits(v as u64))),
        T_STR => done(num::fmt_str(&sp, txt(v as P))),
        _ => bail(),
    }
}

// ---------------------------------------------------------------- sorting

/// Stable merge sort that survives an inconsistent user-defined order.
unsafe fn merge_sort(v: &mut Vec<(i64, i64)>, less: &mut dyn FnMut(i64, i64) -> bool) {
    let n = v.len();
    let mut w = 8;
    for c in v.chunks_mut(8) {
        for i in 1..c.len() {
            let mut j = i;
            while j > 0 && less(c[j].0, c[j - 1].0) {
                c.swap(j, j - 1);
                j -= 1;
            }
        }
    }
    let mut tmp = v.clone();
    while w < n {
        let mut s = 0;
        while s < n {
            let (m, e) = ((s + w).min(n), (s + 2 * w).min(n));
            if m < e && !less(v[m].0, v[m - 1].0) {
                tmp[s..e].copy_from_slice(&v[s..e]);
            } else {
                let (mut i, mut j) = (s, m);
                for k in s..e {
                    if j >= e || i < m && !less(v[j].0, v[i].0) {
                        tmp[k] = v[i];
                        i += 1;
                    } else {
                        tmp[k] = v[j];
                        j += 1;
                    }
                }
            }
            s = e;
        }
        std::mem::swap(v, &mut tmp);
        w *= 2;
    }
}
/// Sort pairs by their first half, a key of type `t`.
unsafe fn sort_pairs(t: u32, v: &mut Vec<(i64, i64)>, rev: bool) {
    match t {
        T_INT | T_BOOL => return if rev { v.sort_by(|a, b| b.0.cmp(&a.0)) } else { v.sort_by_key(|a| a.0) },
        T_FLOAT | T_NUM => {
            let f = |x: &(i64, i64)| f64::from_bits(x.0 as u64);
            if v.iter().any(|x| f(x).is_nan()) {
                bail()
            }
            return v.sort_by(|a, b| if rev { f(b).partial_cmp(&f(a)) } else { f(a).partial_cmp(&f(b)) }.unwrap());
        }
        T_STR => {
            let f = |x: &(i64, i64)| txt(x.0 as P).as_bytes();
            return v.sort_by(|a, b| if rev { f(b).cmp(f(a)) } else { f(a).cmp(f(b)) });
        }
        _ => {}
    }
    // Tuples that start with an int are common enough to deserve a shortcut.
    if let RtTy::Tuple(e) = ty(t) {
        if e[..].first() == Some(&T_INT) {
            return merge_sort(v, &mut |a, b| {
                let (a, b) = if rev { (b, a) } else { (a, b) };
                let (x, y) = (ld(a as P, 8), ld(b as P, 8));
                x < y || x == y && order(t, a, t, b) == Some(Ordering::Less)
            });
        }
    }
    let lt = match ty(t) {
        RtTy::Class(c) => cx().classes[*c as usize].lt,
        _ => None,
    };
    merge_sort(v, &mut |a, b| {
        let (a, b) = if rev { (b, a) } else { (a, b) };
        if failing() {
            return false;
        }
        match lt {
            Some(f) if tid(a as P) == t && tid(b as P) == t => call_pp(f, a as P, b as P) != 0,
            _ => order(t, a, t, b) == Some(Ordering::Less),
        }
    })
}

// ---------------------------------------------------------------- json, files, random

struct JB;
impl crate::json::Build for JB {
    type T = i64;
    fn null(&mut self) -> i64 {
        0
    }
    fn bool(&mut self, b: bool) -> i64 {
        boxed(T_BOOL, b as i64) as i64
    }
    fn int(&mut self, s: &str) -> i64 {
        match s.parse() {
            Ok(i) => boxed(T_INT, i) as i64,
            Err(_) => bail(),
        }
    }
    fn float(&mut self, f: &str) -> i64 {
        let f: f64 = f.parse().unwrap_or(f64::NAN);
        boxed(T_FLOAT, f.to_bits() as i64) as i64
    }
    fn str(&mut self, s: String) -> i64 {
        mk(&s) as i64
    }
    fn list(&mut self, v: Vec<i64>) -> i64 {
        unsafe { list_from(T_LIST_DYN, &v) as i64 }
    }
    fn dict(&mut self, v: Vec<(String, i64)>) -> i64 {
        unsafe {
            let d = dict_new(T_DICT_DYN as i64);
            for (k, x) in v {
                put(d, mk(&k) as i64, x);
            }
            d as i64
        }
    }
}
unsafe fn dumps(o: &mut String, t: u32, v: i64, ind: i64, lvl: usize, fl: i64) {
    let (t, v) = norm(t, v);
    if lvl > 500 {
        bail()
    }
    let nl = |o: &mut String, l: usize| {
        if ind >= 0 {
            o.push('\n');
            o.push_str(&" ".repeat(ind as usize * l));
        }
    };
    let comma = if ind >= 0 { "," } else { ", " };
    match t {
        T_NONE => return o.push_str("null"),
        T_BOOL => return o.push_str(if v != 0 { "true" } else { "false" }),
        T_INT => return push_int(o, v),
        T_FLOAT => return o.push_str(&crate::json::float(f64::from_bits(v as u64))),
        T_STR => return crate::json::quote(txt(v as P), fl & 2 != 0, o),
        _ => {}
    }
    match (seq(t, v), ty(t)) {
        (Some((k, n)), _) if k != 1 => {
            o.push('[');
            for i in 0..n {
                if i > 0 {
                    o.push_str(comma);
                }
                nl(o, lvl + 1);
                let x = at(t, v, i);
                dumps(o, x.0, x.1, ind, lvl + 1, fl);
            }
            if n > 0 {
                nl(o, lvl);
            }
            o.push(']');
        }
        (_, RtTy::Dict(kt, vt)) => {
            let mut es: Vec<(i64, i64)> = live(v as P).map(|e| (e.key, e.val)).collect();
            if fl & 1 != 0 {
                sort_pairs(*kt, &mut es, false);
            }
            o.push('{');
            for (i, (k, x)) in es.iter().enumerate() {
                if i > 0 {
                    o.push_str(comma);
                }
                nl(o, lvl + 1);
                let (kt, k) = norm(*kt, *k);
                let ks = match kt {
                    T_STR => txt(k as P).to_string(),
                    T_NONE => "null".into(),
                    T_BOOL => (k != 0).to_string(),
                    T_INT | T_FLOAT => show_repr(kt, k),
                    _ => bail(),
                };
                crate::json::quote(&ks, fl & 2 != 0, o);
                o.push_str(": ");
                dumps(o, *vt, *x, ind, lvl + 1, fl);
            }
            if !es.is_empty() {
                nl(o, lvl);
            }
            o.push('}');
        }
        _ => bail(),
    }
}
struct FileRt {
    path: String,
    mode: u8,
    text: String,
    pos: usize,
}
static mut FILES: Vec<FileRt> = vec![];
static mut RNG: Option<num::Mt> = None;
#[allow(static_mut_refs)]
fn file(p: P) -> &'static mut FileRt {
    unsafe { &mut FILES[ld(p, 8) as usize] }
}
#[allow(static_mut_refs)]
fn rng() -> &'static mut num::Mt {
    unsafe { RNG.get_or_insert_with(|| num::Mt::new(crate::host::with(|h| h.seed()))) }
}
#[allow(static_mut_refs)]
pub fn reset() {
    unsafe {
        FILES.clear();
        RNG = None;
    }
}
fn to_int(f: f64) -> i64 {
    if f.is_nan() {
        throw("ValueError", "cannot convert float NaN to integer");
        return 0;
    }
    if f.is_infinite() {
        throw("OverflowError", "cannot convert float infinity to integer");
        return 0;
    }
    if f.abs() >= 9.2e18 {
        bail()
    }
    f as i64
}
unsafe fn deep(p: i64, seen: &mut std::collections::HashMap<i64, i64>) -> i64 {
    if p == 0 {
        return 0;
    }
    if let Some(q) = seen.get(&p) {
        return *q;
    }
    let ptr = |t: u32| !matches!(ty(t), RtTy::Int | RtTy::Float | RtTy::Num | RtTy::Bool | RtTy::NoneT);
    let t = tid(p as P);
    match ty(t) {
        RtTy::List(e, _) => {
            let q = list_from(t, items(p as P));
            li(q).max = li(p as P).max;
            seen.insert(p, q as i64);
            if ptr(*e) {
                for x in items(q) {
                    *x = deep(*x, seen);
                }
            }
            q as i64
        }
        RtTy::Tuple(e) => {
            let q = cx().alloc(8 + 8 * e.len(), t);
            for (i, e) in e.iter().enumerate() {
                let x = ld(p as P, 8 + 8 * i);
                st(q, 8 + 8 * i, if ptr(*e) { deep(x, seen) } else { x });
            }
            seen.insert(p, q as i64);
            q as i64
        }
        RtTy::Dict(..) | RtTy::Set(..) => {
            let q = dict_copy(p as P);
            seen.insert(p, q as i64);
            let (k, v) = key_ty(p as P);
            if ptr(k) && k != T_STR {
                bail()
            }
            if ptr(v) {
                let d = di(q);
                for i in 0..d.used as usize {
                    let e = &mut *d.ents.add(i);
                    e.val = deep(e.val, seen);
                }
            }
            q as i64
        }
        RtTy::Class(c) => {
            let k = &cx().classes[*c as usize];
            if k.is_enum {
                return p;
            }
            let q = cx().alloc(8 + 8 * k.fields.len(), t);
            seen.insert(p, q as i64);
            for (i, f) in k.fields.iter().enumerate() {
                let x = ld(p as P, 8 + 8 * i);
                st(q, 8 + 8 * i, if ptr(f.1) { deep(x, seen) } else { x });
            }
            q as i64
        }
        _ => p,
    }
}
fn byte_of(s: &str, p: P, i: usize) -> usize {
    let o = unsafe { &*(p as *const Str) };
    if o.len == o.count {
        i.min(s.len())
    } else {
        s.char_indices().nth(i).map_or(s.len(), |x| x.0)
    }
}
fn set_like(p: P, frozen: P) -> P {
    // Results take the type of the left operand.
    let _ = frozen;
    unsafe { dict_new(tid(p) as i64) }
}
unsafe fn shift_front(p: P) -> bool {
    let l = li(p);
    let slack = (l.data as usize - l.base as usize - 8) / 8;
    if slack > 0 && slack as i64 >= l.len {
        std::ptr::copy(l.data, (l.base as *mut i64).add(1), l.len as usize);
        l.data = (l.base as *mut i64).add(1);
        l.cap += slack as i64;
        return true;
    }
    false
}

fn seq_name(p: P) -> &'static str {
    match unsafe { ty(tid(p)) } {
        RtTy::Str => "string",
        RtTy::List(_, LK::Deque) => "deque",
        RtTy::List(_, LK::Tuple) | RtTy::Tuple(_) => "tuple",
        _ => "list",
    }
}

rt! {
    // ------------------------------------------------------------ control
    fn deopt() {
        bail()
    }
    fn lazy(n: I) {
        cx().lazy += n
    }
    fn raise(e: P) {
        if cx().tries == 0 || cx().lazy > 0 || e.is_null() {
            unsafe {
                if !e.is_null() {
                    let a = ld(e, 8) as P;
                    let mut m = String::new();
                    if !a.is_null() && li(a).len == 1 {
                        let x = *(li(a).data as *const i64) as P;
                        if !x.is_null() && tid(x) == T_STR {
                            m = txt(x).into();
                        }
                    }
                    RAISED = Some((cx().classes[(tid(e) - T_CLASS0) as usize].name.to_string(), m));
                }
            }
            bail()
        }
        cx().exc = e;
    }
    fn halt() {
        unsafe { tw_exit(EX_HALT) }
    }
    fn fail(c: I, m: P) {
        if cx().tries == 0 || cx().lazy > 0 {
            unsafe { RAISED = Some((cx().classes[c as usize].name.to_string(), txt(m).into())) };
            bail()
        }
        let empty = cx().classes[c as usize].name == "StopIteration" && txt(m).is_empty();
        throw_class(c as u32, if empty { None } else { Some(m) })
    }
    fn index_error(p: P) {
        let w = seq_name(p);
        throw("IndexError", &format!("{w} index out of range"))
    }
    fn set_index_error(p: P) {
        let w = if let RtTy::List(_, LK::Deque) = ty(tid(p)) { "deque index" } else { "list assignment index" };
        throw("IndexError", &format!("{w} out of range"))
    }
    fn zero_div() {
        throw("ZeroDivisionError", "division by zero")
    }
    fn neg_shift() {
        throw("ValueError", "negative shift count")
    }
    fn exit(c: I) {
        if cx().tries > 0 || cx().lazy > 0 {
            bail()
        }
        host::with(|h| h.exit = Some(c as i32));
        tw_exit(EX_DONE)
    }
    fn is_a(p: P, c: I) -> I {
        if p.is_null() {
            return 0;
        }
        let t = tid(p);
        if t < T_CLASS0 {
            return 0;
        }
        let RtTy::Class(k) = ty(t) else { return 0 };
        let mut k = Some(*k);
        while let Some(i) = k {
            if i as i64 == c {
                return 1;
            }
            k = cx().classes[i as usize].parent;
        }
        0
    }
    fn exc_str(p: P) -> P {
        let RtTy::Class(c) = ty(tid(p)) else { bail() };
        let mut o = String::new();
        exc_text(&mut o, *c, p, 0);
        mk(&o)
    }
    fn alloc(size: I, t: I) -> P {
        cx().alloc(size as usize, t as u32)
    }
    fn alloc_slow(c: I, size: I, t: I) -> P {
        cx().slow(c as usize, size as usize, t as u32)
    }

    // ------------------------------------------------------------ dynamic values
    fn dyn_int(p: P) -> I {
        if p.is_null() || !matches!(tid(p), T_INT | T_BOOL) {
            bail()
        }
        ld(p, 8)
    }
    fn dyn_bool(p: P) -> I {
        if p.is_null() || tid(p) != T_BOOL {
            bail()
        }
        ld(p, 8)
    }
    fn dyn_float(p: P) -> F {
        if p.is_null() || tid(p) != T_FLOAT {
            bail()
        }
        f64::from_bits(ld(p, 8) as u64)
    }
    fn dyn_num(p: P) -> F {
        if p.is_null() {
            bail()
        }
        match tid(p) {
            T_FLOAT => f64::from_bits(ld(p, 8) as u64),
            T_INT if ld(p, 8).unsigned_abs() <= 1 << 53 => ld(p, 8) as f64,
            _ => bail(),
        }
    }
    fn cast(p: P, t: I) -> P {
        if p.is_null() {
            bail()
        }
        let (a, t) = (tid(p), t as u32);
        if a != t {
            match (ty(a), ty(t)) {
                (RtTy::Class(_), RtTy::Class(c)) if is_a(p, *c as i64) == 1 => {}
                _ => bail(),
            }
        }
        p
    }
    fn not_none(p: P) -> P {
        if p.is_null() {
            bail()
        }
        p
    }
    fn box_num(f: F, n: I) -> P {
        match n {
            3 => boxed(T_INT, f as i64),
            0 => boxed(T_FLOAT, f.to_bits() as i64),
            _ if f.fract() != 0.0 || !f.is_finite() => boxed(T_FLOAT, f.to_bits() as i64),
            _ => bail(),
        }
    }
    fn box_int(v: I) -> P {
        boxed(T_INT, v)
    }
    fn box_bool(v: I) -> P {
        boxed(T_BOOL, v)
    }
    fn box_float(v: F) -> P {
        boxed(T_FLOAT, v.to_bits() as i64)
    }
    fn dyn_tid(p: P) -> I {
        if p.is_null() { T_NONE as i64 } else { tid(p) as i64 }
    }
    fn dyn_is(p: P, k: I, t: I) -> I {
        if p.is_null() {
            return (k == 0 && t == T_NONE as i64) as i64;
        }
        let a = tid(p);
        let y = ty(a);
        (match k {
            0 => a as i64 == t,
            1 => a == T_INT || a == T_BOOL,
            2 => matches!(y, RtTy::List(_, LK::List)),
            3 => matches!(y, RtTy::Dict(..)),
            4 => matches!(y, RtTy::Set(..)),
            _ => matches!(y, RtTy::Tuple(_) | RtTy::List(_, LK::Tuple)),
        }) as i64
    }
    fn dyn_truth(p: P) -> I {
        if p.is_null() {
            return 0;
        }
        (match ty(tid(p)) {
            RtTy::Int | RtTy::Bool => ld(p, 8) != 0,
            RtTy::Float => f64::from_bits(ld(p, 8) as u64) != 0.0,
            RtTy::Str => ld(p, 8) != 0,
            RtTy::List(..) => li(p).len != 0,
            RtTy::Dict(..) | RtTy::Set(..) => di(p).len != 0,
            RtTy::Tuple(v) => !v.is_empty(),
            _ => bail(),
        }) as i64
    }
    fn dyn_len(p: P) -> I {
        if p.is_null() {
            bail()
        }
        match ty(tid(p)) {
            RtTy::Str => ld(p, 24),
            RtTy::List(..) => li(p).len,
            RtTy::Dict(..) | RtTy::Set(..) => di(p).len,
            RtTy::Tuple(v) => v.len() as i64,
            _ => bail(),
        }
    }
    fn dyn_to_int(p: P) -> I {
        if p.is_null() {
            bail()
        }
        match tid(p) {
            T_INT | T_BOOL => ld(p, 8),
            T_FLOAT => to_int(f64::from_bits(ld(p, 8) as u64)),
            T_STR => str_int(p, 10),
            _ => bail(),
        }
    }
    fn dyn_to_flt(p: P) -> F {
        if p.is_null() {
            bail()
        }
        match tid(p) {
            T_INT | T_BOOL => ld(p, 8) as f64,
            T_FLOAT => f64::from_bits(ld(p, 8) as u64),
            T_STR => str_flt(p),
            _ => bail(),
        }
    }
    fn dyn_index(p: P, i: P) -> P {
        if p.is_null() || i.is_null() {
            bail()
        }
        let (t, k) = (tid(p), tid(i));
        if let (Some((_, n)), T_INT) = (seq(t, p as i64), k) {
            let j = fix(ld(i, 8), n as i64);
            if j < 0 || j >= n as i64 {
                index_error(p);
                return null_mut();
            }
            let x = at(t, p as i64, j as usize);
            return dynamic(x.0, x.1);
        }
        match (ty(t), k) {
            (RtTy::Dict(T_STR, v), T_STR) => match find(p, i as i64) {
                Some(j) => dynamic(*v, (*di(p).ents.add(j)).val),
                None => {
                    if di(p).h & COUNTER != 0 || !di(p).factory.is_null() {
                        bail()
                    }
                    key_error(p, i as i64);
                    null_mut()
                }
            },
            (RtTy::Dict(T_INT, v), T_INT) => match find(p, ld(i, 8)) {
                Some(j) => dynamic(*v, (*di(p).ents.add(j)).val),
                None => bail(),
            },
            (RtTy::Str, T_INT) => str_at(p, ld(i, 8)),
            _ => bail(),
        }
    }
    fn dyn_iter(p: P) -> P {
        if p.is_null() {
            bail()
        }
        let _g = NoGc::new();
        let l = list_new(T_LIST_DYN as i64, 0);
        let t = tid(p);
        if let Some((_, n)) = seq(t, p as i64) {
            for i in 0..n {
                let x = at(t, p as i64, i);
                push(l, dynamic(x.0, x.1) as i64);
            }
            return l;
        }
        match ty(t) {
            RtTy::Dict(k, _) | RtTy::Set(k, _) => live(p).for_each(|e| push(l, dynamic(*k, e.key) as i64)),
            RtTy::Str => txt(p).chars().for_each(|c| push(l, mk_char(c) as i64)),
            _ => bail(),
        }
        l
    }
    fn dyn_bin(op: I, a: P, b: P) -> P {
        use crate::ast::Op::*;
        if a.is_null() || b.is_null() {
            bail()
        }
        const OPS: [crate::ast::Op; 12] = [Add, Sub, Mul, Div, FloorDiv, Mod, Pow, BitAnd, BitOr, BitXor, Shl, Shr];
        let op = OPS[op as usize];
        let (s, t) = (tid(a), tid(b));
        if s == T_STR && t == T_STR && op == Add {
            return cat([a, b].as_ptr() as P, 2);
        }
        let int = |r: Option<i64>| match r {
            Some(i) => boxed(T_INT, i),
            None => bail(),
        };
        match (number(s, ld(a, 8)), number(t, ld(b, 8))) {
            (Some(Ok(x)), Some(Ok(y))) => match op {
                Add => int(x.checked_add(y)),
                Sub => int(x.checked_sub(y)),
                Mul => int(x.checked_mul(y)),
                FloorDiv if y != 0 => int(num::idiv(x, y)),
                Mod if y != 0 => int(Some(num::imod(x, y))),
                Div if y != 0 => boxed(T_FLOAT, num::true_div(x, y).to_bits() as i64),
                BitAnd if s == T_INT => int(Some(x & y)),
                BitOr if s == T_INT => int(Some(x | y)),
                BitXor if s == T_INT => int(Some(x ^ y)),
                _ => bail(),
            },
            (Some(x), Some(y)) => {
                let f = |v: Result<i64, f64>| v.map_or_else(|f| f, |i| i as f64);
                let (x, y) = (f(x), f(y));
                let r = match op {
                    Add => x + y,
                    Sub => x - y,
                    Mul => x * y,
                    Div if y != 0.0 => x / y,
                    FloorDiv if y != 0.0 => num::ffloordiv(x, y),
                    Mod if y != 0.0 => num::fmod(x, y),
                    _ => bail(),
                };
                boxed(T_FLOAT, r.to_bits() as i64)
            }
            _ => bail(),
        }
    }
    fn dyn_cmp(a: P, b: P) -> I {
        three(order(T_DYN, a as i64, T_DYN, b as i64))
    }
    fn dyn_eq(a: P, b: P) -> I {
        eq(T_DYN, a as i64, T_DYN, b as i64) as i64
    }
    fn dyn_has(c: P, x: P) -> I {
        if c.is_null() {
            bail()
        }
        let t = tid(c);
        if let Some((_, n)) = seq(t, c as i64) {
            for i in 0..n {
                let y = at(t, c as i64, i);
                if eq(y.0, y.1, T_DYN, x as i64) {
                    return 1;
                }
            }
            return 0;
        }
        match ty(t) {
            RtTy::Dict(k, _) | RtTy::Set(k, _) => {
                let (xt, xv) = norm(T_DYN, x as i64);
                if *k == T_DYN {
                    return find(c, x as i64).is_some() as i64;
                }
                if *k == xt && matches!(xt, T_INT | T_STR) {
                    return find(c, xv).is_some() as i64;
                }
                bail()
            }
            RtTy::Str if !x.is_null() && tid(x) == T_STR => str_has(c, x),
            _ => bail(),
        }
    }
    fn type_name(v: I, t: I) -> P {
        let (t, v) = norm(t as u32, v);
        mk(match ty(t) {
            RtTy::Int => "int",
            RtTy::Float => "float",
            RtTy::Bool => "bool",
            RtTy::Str => "str",
            RtTy::NoneT => "NoneType",
            RtTy::List(_, LK::List) => "list",
            RtTy::List(_, LK::Deque) => "deque",
            RtTy::List(_, LK::Tuple) | RtTy::Tuple(_) => "tuple",
            RtTy::Set(_, f) => if *f { "frozenset" } else { "set" },
            RtTy::Dict(..) if di(v as P).h & COUNTER != 0 => "Counter",
            RtTy::Dict(..) if !di(v as P).factory.is_null() => "defaultdict",
            RtTy::Dict(..) => "dict",
            RtTy::Class(c) => &cx().classes[*c as usize].name,
            RtTy::Fn => "function",
            _ => bail(),
        })
    }

    // ------------------------------------------------------------ numbers
    fn num_index(_f: F) -> I {
        bail()
    }
    fn num_is_int(f: F, n: I) -> I {
        match n {
            3 => 1,
            0 => 0,
            _ if f.fract() != 0.0 || !f.is_finite() => 0,
            _ => bail(),
        }
    }
    fn num_str(f: F, n: I) -> P {
        if num_is_int(f, n) == 1 { int_str(f as i64) } else { flt_str(f) }
    }
    fn num_pow(a: F, b: F, n: I) -> F {
        if n != 0 {
            bail()
        }
        f_pow(a, b)
    }
    fn pow_neg(a: I, k: I) -> F {
        if a == 0 {
            throw("ZeroDivisionError", "zero to a negative power");
            return 0.0;
        }
        (a as f64).powf(k as f64)
    }
    fn pow_int(a: I, b: I) -> I {
        match u32::try_from(b).ok().and_then(|e| a.checked_pow(e)) {
            Some(v) => v,
            None => bail(),
        }
    }
    fn pow_mod(a: I, b: I, m: I) -> I {
        if m == 0 {
            throw("ValueError", "pow() 3rd argument cannot be 0");
            return 0;
        }
        if b < 0 || m < 0 {
            bail()
        }
        let m = m as u128;
        let (mut r, mut x, mut e) = (1 % m, (a as i128).rem_euclid(m as i128) as u128, b);
        while e > 0 {
            if e & 1 == 1 {
                r = r * x % m;
            }
            x = x * x % m;
            e >>= 1;
        }
        r as i64
    }
    fn mul_mod(a: I, b: I, m: I) -> I {
        (a as i128 * b as i128).rem_euclid(m as i128) as i64
    }
    fn true_div(a: I, b: I) -> F {
        num::true_div(a, b)
    }
    fn f_floordiv(a: F, b: F) -> F {
        num::ffloordiv(a, b)
    }
    fn f_mod(a: F, b: F) -> F {
        num::fmod(a, b)
    }
    fn f_pow(a: F, b: F) -> F {
        if a == 0.0 && b < 0.0 {
            throw("ZeroDivisionError", "zero to a negative power");
            return 0.0;
        }
        if a < 0.0 && b.fract() != 0.0 && b.is_finite() {
            bail()
        }
        let r = a.powf(b);
        if r.is_infinite() && a.is_finite() && b.is_finite() {
            bail()
        }
        r
    }
    fn flt_int(f: F) -> I {
        to_int(f)
    }
    fn round0(f: F) -> I {
        to_int(num::round_even(f))
    }
    fn round_n(f: F, n: I) -> F {
        num::round_n(f, n)
    }
    fn round_int(i: I, n: I) -> I {
        num::round_int(i, n).unwrap_or(0)
    }
    fn is_integer(f: F) -> I {
        (f.is_finite() && f.fract() == 0.0) as i64
    }
    fn bit_length(i: I) -> I {
        64 - i.unsigned_abs().leading_zeros() as i64
    }
    fn bit_count(i: I) -> I {
        i.unsigned_abs().count_ones() as i64
    }
    fn sum_end(f: F, c: F) -> F {
        if c != 0.0 && c.is_finite() { f + c } else { f }
    }
    fn sqrt(x: F) -> F {
        if x < 0.0 {
            math1(0, x)
        } else {
            x.sqrt()
        }
    }
    fn math1(k: I, x: F) -> F {
        match crate::interp::math(MATH1[k as usize], x, None) {
            Ok(crate::interp::MathR::F(f)) => f,
            Ok(_) => bail(),
            Err((e, m)) => {
                throw(e, &m);
                0.0
            }
        }
    }
    fn math2(k: I, x: F, y: F) -> F {
        match crate::interp::math(MATH2[k as usize], x, Some(y)) {
            Ok(crate::interp::MathR::F(f)) => f,
            Ok(_) => bail(),
            Err((e, m)) => {
                throw(e, &m);
                0.0
            }
        }
    }
    fn fround(k: I, x: F) -> I {
        to_int(match MATH1[k as usize] {
            "floor" => x.floor(),
            "ceil" => x.ceil(),
            _ => x.trunc(),
        })
    }
    fn ftest(k: I, x: F) -> I {
        (match MATH1[k as usize] {
            "isnan" => x.is_nan(),
            "isinf" => x.is_infinite(),
            _ => x.is_finite(),
        }) as i64
    }
    fn rand() -> F {
        seen();
        rng().random()
    }
    fn fsum(p: P, norm: I) -> F {
        let l = li(p);
        let v: Vec<f64> = (0..l.len as usize).map(|i| f64::from_bits(*l.data.add(i) as u64)).collect();
        if norm != 0 {
            num::norm(&v)
        } else {
            crate::stdlib::fsum(&v)
        }
    }
    fn randbits(k: I) -> I {
        seen();
        if k > 63 {
            bail()
        }
        rng().bits(k) as i64
    }
    fn seed(k: I) {
        seen();
        *rng() = num::Mt::new(k)
    }
    fn hash(v: I, t: I) -> I {
        // Printing a hash is only repeatable for ints.
        if t as u32 == T_INT && (0..1 << 60).contains(&v) || t as u32 == T_BOOL {
            return v;
        }
        bail()
    }

    // ------------------------------------------------------------ text
    fn int_str(v: I) -> P {
        if (0..10).contains(&v) {
            return cx().chars[b'0' as usize + v as usize];
        }
        mk(int_text(v, &mut [0; 20]))
    }
    fn flt_str(v: F) -> P {
        mk(&num::float_repr(v))
    }
    fn str_of(v: I, t: I) -> P {
        mk(&show_str(t as u32, v))
    }
    fn repr_of(v: I, t: I) -> P {
        mk(&show_repr(t as u32, v))
    }
    fn fmt_int(v: I, s: P) -> P {
        fmt_val(T_INT, v, s)
    }
    fn fmt_flt(v: F, s: P) -> P {
        fmt_val(T_FLOAT, v.to_bits() as i64, s)
    }
    fn fmt_num(v: F, n: I, s: P) -> P {
        if num_is_int(v, n) == 1 { fmt_int(v as i64, s) } else { fmt_flt(v, s) }
    }
    fn fmt_str(v: P, s: P) -> P {
        fmt_val(T_STR, v as i64, s)
    }
    fn fmt_dyn(v: P, s: P) -> P {
        fmt_val(T_DYN, v as i64, s)
    }
    fn print(s: P) {
        seen();
        if !host::with(|h| h.print(txt(s))) {
            bail()
        }
    }
    fn print_int(v: I) {
        seen();
        let mut b = [0; 20];
        if !host::with(|h| h.print(int_text(v, &mut b))) {
            bail()
        }
    }
    // Join `n` strings. Appending to the same text over and over stays linear, because
    // long results keep spare room that the next append can use.
    fn cat(v: P, n: I) -> P {
        let ps = std::slice::from_raw_parts(v as *const P, n as usize);
        let (mut len, mut count) = (0, 0);
        for p in ps {
            let s = &*(*p as *const Str);
            len += s.len;
            count += s.count;
        }
        let a = &*(ps[0] as *const Str);
        if len == a.len {
            return ps[0];
        }
        let rest = len - a.len;
        if a.len >= 64 && a.len >= rest {
            let mut ptr = a.ptr as P;
            let mut buf = a.buf;
            let end = a.ptr.add(a.len as usize);
            let fits = a.h & GROWS != 0 && {
                let b = buf as *mut i64;
                end == buf.add(24 + *b.add(2) as usize) && *b.add(2) + rest <= *b.add(1)
            };
            if !fits {
                let cap = len as usize * 2;
                buf = raw(24 + cap);
                *(buf as *mut i64).add(1) = cap as i64;
                *(buf as *mut i64).add(2) = a.len;
                ptr = buf.add(24);
                std::ptr::copy_nonoverlapping(a.ptr, ptr, a.len as usize);
            }
            let mut q = ptr.add(a.len as usize);
            for p in &ps[1..] {
                let s = &*(*p as *const Str);
                std::ptr::copy_nonoverlapping(s.ptr, q, s.len as usize);
                q = q.add(s.len as usize);
            }
            *(buf as *mut i64).add(2) += rest;
            let r = cx().alloc(48, T_STR);
            *(r as *mut Str) = Str { h: T_STR as u64 | SHARED | GROWS, len, hash: 0, count, ptr, buf };
            return r;
        }
        let r = cx().alloc(40 + (len as usize).max(8), T_STR);
        let mut q = r.add(40);
        let o = &mut *(r as *mut Str);
        o.len = len;
        o.hash = 0;
        o.count = count;
        o.ptr = q;
        for p in ps {
            let s = &*(*p as *const Str);
            std::ptr::copy_nonoverlapping(s.ptr, q, s.len as usize);
            q = q.add(s.len as usize);
        }
        r
    }
    fn str_at(p: P, i: I) -> P {
        let s = &*(p as *const Str);
        let i = fix(i, s.count);
        if i < 0 || i >= s.count {
            index_error(p);
            return p;
        }
        if s.len == s.count {
            return cx().chars[*s.ptr.add(i as usize) as usize];
        }
        mk_char(txt(p).chars().nth(i as usize).unwrap())
    }
    fn str_code(p: P, i: I) -> I {
        let s = &*(p as *const Str);
        let i = fix(i, s.count);
        if i < 0 || i >= s.count {
            index_error(p);
            return 0;
        }
        txt(p).chars().nth(i as usize).unwrap() as i64
    }
    fn char_at(p: P, off: I) -> P {
        let s = &*(p as *const Str);
        let b = *s.ptr.add(off as usize);
        if b < 128 {
            return cx().chars[b as usize];
        }
        mk_char(txt(p)[off as usize..].chars().next().unwrap())
    }
    fn str_slice(p: P, a: I, b: I, c: I) -> P {
        let s = &*(p as *const Str);
        let step = opt(c).unwrap_or(1);
        if step == 0 {
            throw("ValueError", "slice step cannot be zero");
            return p;
        }
        let (i, k, n) = num::slice_ix(s.count, opt(a), opt(b), step);
        let t = txt(p);
        if k == 1 {
            if s.len == s.count {
                return sub(p, i as usize, n as usize, n as usize);
            }
            let x = byte_of(t, p, i as usize);
            let y = t[x..].char_indices().nth(n as usize).map_or(t.len(), |c| x + c.0);
            return sub(p, x, y - x, n as usize);
        }
        if s.len == s.count {
            let b = t.as_bytes();
            let v: Vec<u8> = (0..n).map(|j| b[(i + j * k) as usize]).collect();
            return mk(std::str::from_utf8_unchecked(&v));
        }
        let c: Vec<char> = t.chars().collect();
        mk(&(0..n).map(|j| c[(i + j * k) as usize]).collect::<String>())
    }
    fn str_mul(p: P, n: I) -> P {
        let t = txt(p);
        if n > 0 && t.len() as i64 > (1 << 33) / n {
            bail()
        }
        mk(&t.repeat(n.max(0) as usize))
    }
    fn str_cmp(a: P, b: P) -> I {
        txt(a).as_bytes().cmp(txt(b).as_bytes()) as i64
    }
    fn str_eq(a: P, b: P) -> I {
        seq_eq(a, b) as i64
    }
    fn str_has(h: P, n: P) -> I {
        let (h, n) = (txt(h), txt(n));
        if n.len() == 1 {
            return h.as_bytes().contains(&n.as_bytes()[0]) as i64;
        }
        h.contains(n) as i64
    }
    fn str_list(p: P) -> P {
        let l = list_new(T_STRS as i64, ld(p, 24));
        for c in txt(p).chars() {
            let x = mk_char(c);
            push(l, x as i64);
        }
        l
    }
    fn str_map(p: P, k: I) -> P {
        let t = txt(p);
        mk(&match STR_MAP[k as usize] {
            "upper" => t.to_uppercase(),
            "lower" | "casefold" => t.to_lowercase(),
            "capitalize" => num::capitalize(t),
            "title" => num::title(t),
            _ => num::swapcase(t),
        })
    }
    fn str_test(p: P, k: I) -> I {
        num::str_test(txt(p), STR_TEST[k as usize]) as i64
    }
    fn str_int(p: P, base: I) -> I {
        let t = txt(p);
        // Plain decimal digits, the usual case.
        let b = t.as_bytes();
        if base == 10 && !b.is_empty() && b.len() < 18 && b.iter().all(u8::is_ascii_digit) {
            return b.iter().fold(0, |a, c| a * 10 + (c - b'0') as i64);
        }
        match num::parse_int(t, base as u32) {
            Some(v) => i64::try_from(v).unwrap_or_else(|_| bail()),
            None => {
                throw("ValueError", &format!("invalid literal for int() with base {base}: {}", num::str_repr(t).chars().take(200).collect::<String>()));
                0
            }
        }
    }
    fn str_flt(p: P) -> F {
        match num::parse_float(txt(p)) {
            Some(f) => f,
            None => {
                throw("ValueError", &format!("could not convert string to float: {}", num::str_repr(txt(p))));
                0.0
            }
        }
    }
    fn ord(p: P) -> I {
        let mut c = txt(p).chars();
        match (c.next(), c.next()) {
            (Some(c), None) => c as i64,
            _ => bail(),
        }
    }
    fn chr(i: I) -> P {
        match u32::try_from(i).ok().and_then(char::from_u32) {
            Some(c) => mk_char(c),
            None => {
                throw("ValueError", "chr() arg not in range(0x110000)");
                null_mut()
            }
        }
    }
    fn radix(i: I, b: I) -> P {
        let s = if i < 0 { "-" } else { "" };
        let u = i.unsigned_abs();
        mk(&match b {
            2 => format!("{s}0b{u:b}"),
            16 => format!("{s}0x{u:x}"),
            _ => format!("{s}0o{u:o}"),
        })
    }
    fn split(p: P, sep: P, max: I, right: I) -> P {
        let t = txt(p);
        if sep.is_null() {
            if right != 0 && max >= 0 {
                bail()
            }
            return strs(num::split_ws(t, max).into_iter());
        }
        let s = txt(sep);
        if s.is_empty() {
            throw("ValueError", "empty separator");
            return null_mut();
        }
        if right != 0 {
            return strs(num::rsplit_on(t, s, max).into_iter());
        }
        if max < 0 {
            return strs(t.split(s));
        }
        strs(num::split_on(t, s, max).into_iter())
    }
    fn splitlines(p: P, keep: I) -> P {
        strs(num::splitlines(txt(p), keep != 0).into_iter())
    }
    fn lines_keep(p: P) -> P {
        strs(txt(p).split_inclusive('\n'))
    }
    fn strip(p: P, set: P, m: I) -> P {
        let t = txt(p);
        let r = num::strip(t, if set.is_null() { None } else { Some(txt(set)) }, m & 1 != 0, m & 2 != 0);
        if r.len() == t.len() { p } else { mk(r) }
    }
    fn replace(p: P, a: P, b: P, n: I) -> P {
        let (t, x, y) = (txt(p), txt(a), txt(b));
        mk(&if n < 0 { t.replace(x, y) } else { t.replacen(x, y, n as usize) })
    }
    fn affix(p: P, x: P, end: I) -> I {
        let (a, b) = (txt(p).as_bytes(), txt(x).as_bytes());
        (if end != 0 { a.ends_with(b) } else { a.starts_with(b) }) as i64
    }
    fn remove_affix(p: P, x: P, end: I) -> P {
        let (a, b) = (txt(p), txt(x));
        match if end != 0 { a.strip_suffix(b) } else { a.strip_prefix(b) } {
            Some(r) => mk(r),
            None => p,
        }
    }
    fn partition(p: P, x: P, right: I, t: I) -> P {
        let (a, b) = (txt(p), txt(x));
        if b.is_empty() {
            throw("ValueError", "empty separator");
            return null_mut();
        }
        let e = mk("");
        let v = match if right != 0 { a.rfind(b) } else { a.find(b) } {
            Some(i) => [mk(&a[..i]), x, mk(&a[i + b.len()..])],
            None if right != 0 => [e, e, p],
            None => [p, e, e],
        };
        let r = cx().alloc(32, t as u32);
        (0..3).for_each(|i| st(r, 8 + 8 * i, v[i] as i64));
        r
    }
    fn find_str(p: P, x: P, a: I, b: I, k: I) -> I {
        let o = &*(p as *const Str);
        let n = o.count;
        let clip = |i: i64, d: i64| if i == NOARG { d } else { fix(i, n).clamp(0, n) };
        let (i, mut j) = (clip(a, 0), clip(b, n));
        let past = a != NOARG && a > n;
        j = j.max(i);
        let (t, x) = (txt(p), txt(x));
        let (s, e) = (byte_of(t, p, i as usize), byte_of(t, p, j as usize));
        let h = &t[s..e];
        if k == 4 {
            return if x.is_empty() { if past { 0 } else { j - i + 1 } } else { h.matches(x).count() as i64 };
        }
        let r = if past { None } else if k & 1 == 1 { h.rfind(x) } else { h.find(x) };
        match r {
            Some(q) => i + if o.len == o.count { q as i64 } else { h[..q].chars().count() as i64 },
            None => {
                if k >= 2 {
                    throw("ValueError", "substring not found");
                }
                -1
            }
        }
    }
    fn justify(p: P, w: I, f: P, m: I) -> P {
        let Some(c) = txt(f).chars().next() else { bail() };
        mk(&num::justify(txt(p), w, c, m as u8))
    }
    fn zfill(p: P, w: I) -> P {
        mk(&num::zfill(txt(p), w))
    }
    fn expandtabs(p: P, w: I) -> P {
        mk(&num::expandtabs(txt(p), w))
    }
    fn join(sep: P, l: P) -> P {
        let (v, e) = (items(l), elem(l));
        let s = txt(sep);
        let mut n = 0;
        for x in v.iter() {
            if e != T_STR && (*x == 0 || tid(*x as P) != T_STR) {
                bail()
            }
            n += (*(*x as *const Str)).len as usize + s.len();
        }
        let mut o = String::with_capacity(n);
        for (i, x) in v.iter().enumerate() {
            if i > 0 {
                o.push_str(s);
            }
            o.push_str(txt(*x as P));
        }
        mk(&o)
    }

    // ------------------------------------------------------------ lists
    fn list_new(t: I, cap: I) -> P {
        let p = cx().alloc(48, t as u32);
        let l = li(p);
        l.data = null_mut();
        l.len = 0;
        l.cap = 0;
        l.base = null_mut();
        l.max = -1;
        if cap > 0 {
            list_reserve(p, cap);
        }
        p
    }
    fn list_reserve(p: P, n: I) {
        let l = li(p);
        if n <= l.cap - l.len {
            return;
        }
        if n > 1 << 40 {
            tw_exit(EX_OOM)
        }
        let cap = l.len + n;
        let b = raw(8 + 8 * cap as usize);
        let l = li(p);
        let d = (b as *mut i64).add(1);
        if l.len > 0 {
            std::ptr::copy_nonoverlapping(l.data, d, l.len as usize);
        }
        if !l.base.is_null() {
            cx().release(l.base);
        }
        l.base = b;
        l.data = d;
        l.cap = cap;
    }
    fn list_grow(p: P) {
        let l = li(p);
        if l.len > 0 && shift_front(p) {
            return;
        }
        let want = 8 + 16 * l.cap as usize;
        if l.data as usize == l.base as usize + 8 && want > MAX_SMALL && cx().grow(l.base, want) {
            l.cap *= 2;
            return;
        }
        list_reserve(p, l.cap.max(4))
    }
    fn list_as(p: P, t: I) -> P {
        list_from(t as u32, items(p))
    }
    fn list_tag(p: P, t: I) -> P {
        *(p as *mut u32) = t as u32;
        p
    }
    fn list_copy(p: P) -> P {
        let q = list_from(tid(p), items(p));
        li(q).max = li(p).max;
        q
    }
    fn list_pop(p: P) -> I {
        let l = li(p);
        if l.len == 0 {
            let d = matches!(ty(tid(p)), RtTy::List(_, LK::Deque));
            throw("IndexError", if d { "pop from an empty deque" } else { "pop from empty list" });
            return 0;
        }
        l.len -= 1;
        *l.data.add(l.len as usize)
    }
    fn list_pop_at(p: P, i: I) -> I {
        let l = li(p);
        if l.len == 0 {
            return list_pop(p);
        }
        let i = fix(i, l.len);
        if i < 0 || i >= l.len {
            throw("IndexError", "pop index out of range");
            return 0;
        }
        if i == 0 {
            return list_popleft(p);
        }
        let v = *l.data.add(i as usize);
        std::ptr::copy(l.data.add(i as usize + 1), l.data.add(i as usize), (l.len - i - 1) as usize);
        l.len -= 1;
        v
    }
    fn list_popleft(p: P) -> I {
        let l = li(p);
        let v = *l.data;
        l.data = l.data.add(1);
        l.len -= 1;
        l.cap -= 1;
        v
    }
    fn deque_popleft(p: P) -> I {
        if li(p).len == 0 {
            throw("IndexError", "pop from an empty deque");
            return 0;
        }
        list_popleft(p)
    }
    fn deque_push(p: P, v: I) {
        push(p, v);
        let l = li(p);
        if l.max >= 0 && l.len > l.max {
            list_popleft(p);
        }
    }
    fn deque_pushleft(p: P, v: I) {
        let l = li(p);
        if l.base.is_null() || l.data as usize == l.base as usize + 8 {
            // Make room in front, as much as there is content.
            let room = l.len.max(4) as usize;
            let cap = room + (l.len as usize).max(4) + room / 2;
            let b = raw(8 + 8 * cap);
            let l = li(p);
            let d = (b as *mut i64).add(1 + room);
            if l.len > 0 {
                std::ptr::copy_nonoverlapping(l.data, d, l.len as usize);
            }
            l.base = b;
            l.data = d;
            l.cap = (cap - room) as i64;
        }
        let l = li(p);
        l.data = l.data.sub(1);
        l.cap += 1;
        l.len += 1;
        *l.data = v;
        if l.max >= 0 && l.len > l.max {
            l.len -= 1;
        }
    }
    fn deque_max(p: P, n: I) {
        li(p).max = n;
        deque_trim(p)
    }
    fn deque_trim(p: P) {
        while li(p).max >= 0 && li(p).len > li(p).max {
            list_popleft(p);
        }
    }
    fn deque_rotate(p: P, k: I) {
        let v = items(p);
        if !v.is_empty() {
            v.rotate_right(k.rem_euclid(v.len() as i64) as usize);
        }
    }
    fn list_insert(p: P, i: I, v: I) {
        let l = li(p);
        let i = fix(i, l.len).clamp(0, l.len) as usize;
        push(p, v);
        std::ptr::copy(l.data.add(i), l.data.add(i + 1), l.len as usize - 1 - i);
        *l.data.add(i) = v;
    }
    fn list_reverse(p: P) {
        items(p).reverse()
    }
    fn list_clear(p: P) {
        li(p).len = 0
    }
    fn list_del(p: P, i: I) {
        let l = li(p);
        let i = fix(i, l.len);
        if i < 0 || i >= l.len {
            return throw("IndexError", "list assignment index out of range");
        }
        list_pop_at(p, i);
    }
    fn list_del_slice(p: P, a: I, b: I) {
        let l = li(p);
        let (i, _, n) = num::slice_ix(l.len, opt(a), opt(b), 1);
        std::ptr::copy(l.data.add((i + n) as usize), l.data.add(i as usize), (l.len - i - n) as usize);
        l.len -= n;
    }
    fn list_set_slice(p: P, a: I, b: I, src: P) {
        let (i, _, n) = num::slice_ix(li(p).len, opt(a), opt(b), 1);
        let v = items(src).to_vec();
        let more = v.len() as i64 - n;
        if more > 0 {
            list_reserve(p, more);
        }
        let l = li(p);
        let tail = (l.len - i - n) as usize;
        std::ptr::copy(l.data.add((i + n) as usize), l.data.add(i as usize + v.len()), tail);
        std::ptr::copy_nonoverlapping(v.as_ptr(), l.data.add(i as usize), v.len());
        l.len += more;
    }
    fn list_set_step(p: P, a: I, b: I, c: I, src: P) {
        let step = opt(c).unwrap_or(1);
        if step == 1 {
            return list_set_slice(p, a, b, src);
        }
        if step == 0 {
            return throw("ValueError", "slice step cannot be zero");
        }
        let (i, k, n) = num::slice_ix(li(p).len, opt(a), opt(b), step);
        let v = items(src).to_vec();
        if v.len() as i64 != n {
            return throw("ValueError", &format!("attempt to assign sequence of size {} to extended slice of size {n}", v.len()));
        }
        let l = items(p);
        v.into_iter().enumerate().for_each(|(j, x)| l[(i + j as i64 * k) as usize] = x);
    }
    fn list_mid(p: P, i: I, after: I, t: I) -> P {
        let v = items(p);
        list_from(t as u32, &v[i as usize..v.len() - after as usize])
    }
    fn list_extend(p: P, q: P) {
        let n = li(q).len;
        if n > li(p).cap - li(p).len {
            list_reserve(p, n.max(li(p).cap));
        }
        let (l, m) = (li(p), li(q));
        if n > 0 {
            std::ptr::copy(m.data, l.data.add(l.len as usize), n as usize);
            l.len += n;
        }
    }
    fn list_slice(p: P, a: I, b: I, c: I) -> P {
        let step = opt(c).unwrap_or(1);
        if step == 0 {
            throw("ValueError", "slice step cannot be zero");
            return p;
        }
        let (i, k, n) = num::slice_ix(li(p).len, opt(a), opt(b), step);
        let v = items(p);
        if k == 1 {
            return list_from(tid(p), &v[i as usize..(i + n) as usize]);
        }
        let r = list_new(tid(p) as i64, n);
        let v = items(p);
        (0..n).for_each(|j| push(r, v[(i + j * k) as usize]));
        r
    }
    fn list_cat(a: P, b: P) -> P {
        let r = list_new(tid(a) as i64, li(a).len + li(b).len);
        list_extend(r, a);
        list_extend(r, b);
        r
    }
    fn list_mul(p: P, n: I) -> P {
        let k = li(p).len;
        let n = n.max(0);
        if k > 0 && n > (1 << 34) / k {
            tw_exit(EX_OOM)
        }
        let r = list_new(tid(p) as i64, k * n);
        if k == 1 {
            let v = *li(p).data;
            let l = li(r);
            if n > 0 {
                std::slice::from_raw_parts_mut(l.data, n as usize).fill(v);
            }
            l.len = n;
        } else {
            (0..n).for_each(|_| list_extend(r, p));
        }
        r
    }
    fn list_has(p: P, v: I) -> I {
        let e = elem(p);
        match e {
            T_INT | T_BOOL => items(p).contains(&v) as i64,
            _ => (list_find(p, v, 0) >= 0) as i64,
        }
    }
    fn list_find(p: P, v: I, from: I) -> I {
        let e = elem(p);
        let mut i = fix(from, li(p).len).max(0);
        while i < li(p).len {
            let x = *li(p).data.add(i as usize);
            if x == v && e != T_FLOAT && e != T_NUM || eq(e, x, e, v) {
                return i;
            }
            if failing() {
                return -1;
            }
            i += 1;
        }
        -1
    }
    fn list_index(p: P, v: I, from: I) -> I {
        let i = list_find(p, v, from);
        if i < 0 && !failing() {
            let k = seq_name(p);
            throw("ValueError", &format!("{k}.index(x): x not in {k}"));
        }
        i
    }
    fn list_count(p: P, v: I) -> I {
        let e = elem(p);
        items(p).iter().filter(|x| eq(e, **x, e, v)).count() as i64
    }
    fn list_remove(p: P, v: I) {
        let i = list_find(p, v, 0);
        if i < 0 {
            if !failing() {
                let k = seq_name(p);
                throw("ValueError", &format!("{k}.remove(x): x not in {k}"));
            }
            return;
        }
        list_pop_at(p, i);
    }
    fn unpack(p: P, n: I, star: I) {
        let l = li(p).len;
        if l < n {
            let least = if star & 1 == 1 { "at least " } else { "" };
            throw("ValueError", &format!("not enough values to unpack (expected {least}{n}, got {l})"))
        } else if star & 1 == 0 && l > n {
            let got = if star & 2 == 2 { String::new() } else { format!(", got {l}") };
            throw("ValueError", &format!("too many values to unpack (expected {n}{got})"))
        }
    }
    fn sort(p: P, rev: I) {
        let e = elem(p);
        let v = items(p);
        match e {
            T_INT | T_BOOL => {
                v.sort_unstable();
                if rev != 0 {
                    v.reverse();
                }
            }
            _ => {
                let mut w: Vec<(i64, i64)> = v.iter().map(|x| (*x, 0)).collect();
                sort_pairs(e, &mut w, rev != 0);
                let v = items(p);
                if v.len() != w.len() {
                    bail()
                }
                v.iter_mut().zip(w).for_each(|(a, b)| *a = b.0);
            }
        }
    }
    fn sort_by(p: P, keys: P, rev: I) {
        let (v, k) = (items(p), items(keys));
        if v.len() != k.len() {
            bail()
        }
        let mut w: Vec<(i64, i64)> = k.iter().copied().zip(v.iter().copied()).collect();
        sort_pairs(elem(keys), &mut w, rev != 0);
        items(p).iter_mut().zip(w).for_each(|(a, b)| *a = b.1);
    }
    fn transpose(rows: P, t: I, t2: I) -> P {
        let _g = NoGc::new();
        let r = list_new(t2, 0);
        let e = elem(rows);
        let rows: Vec<P> = items(rows).iter().map(|x| if e == T_STR { str_list(*x as P) } else { *x as P }).collect();
        let n = rows.iter().map(|x| li(*x).len).min().unwrap_or(0);
        for i in 0..n as usize {
            let c = list_new(t, rows.len() as i64);
            rows.iter().for_each(|x| push(c, *li(*x).data.add(i)));
            push(r, c as i64);
        }
        r
    }
    fn cmp(a: P, b: P, t: I) -> I {
        three(order(t as u32, a as i64, t as u32, b as i64))
    }
    fn cmp_obj(a: P, b: P) -> I {
        three(order(tid(a), a as i64, tid(b), b as i64))
    }
    fn eq_obj(a: P, b: P) -> I {
        if a.is_null() || b.is_null() {
            return (a == b) as i64;
        }
        eq(tid(a), a as i64, tid(b), b as i64) as i64
    }

    // ------------------------------------------------------------ dicts and sets
    fn dict_new(t: I) -> P {
        let p = cx().alloc(80, t as u32);
        std::ptr::write_bytes(p.add(8), 0, 72);
        let kind = match key_ty(p).0 {
            T_INT | T_BOOL => 0,
            T_STR => 1,
            _ => 2,
        };
        di(p).h |= kind << 32;
        p
    }
    fn counter_new(t: I) -> P {
        let p = dict_new(t);
        di(p).h |= COUNTER;
        p
    }
    fn ddict_new(t: I, f: P, isf: I, label: P) -> P {
        let p = dict_new(t);
        let d = di(p);
        d.factory = f;
        d.label = label;
        if isf != 0 {
            d.h |= FFLOAT;
        }
        p
    }
    fn memo(g: I, t: I) -> P {
        let p = cx().globals[g as usize] as P;
        if !p.is_null() {
            return p;
        }
        let p = dict_new(t);
        cx().globals[g as usize] = p as i64;
        p
    }
    fn dict_set(p: P, k: I, v: I) {
        put(p, k, v)
    }
    fn dict_find(p: P, k: I) -> P {
        match find(p, k) {
            Some(i) => &mut (*di(p).ents.add(i)).val as *mut i64 as P,
            None => null_mut(),
        }
    }
    fn dict_at(p: P, k: I) -> I {
        match find(p, k) {
            Some(i) => (*di(p).ents.add(i)).val,
            // Reading a Counter does not add the key.
            None if di(p).h & COUNTER != 0 => 0,
            None => match missing(p, k) {
                Some(i) => (*di(p).ents.add(i)).val,
                None => 0,
            },
        }
    }
    fn dict_ref(p: P, k: I) -> P {
        match find(p, k).or_else(|| missing(p, k)) {
            Some(i) => &mut (*di(p).ents.add(i)).val as *mut i64 as P,
            None => &raw mut SINK as P,
        }
    }
    fn dict_has(p: P, k: I) -> I {
        find(p, k).is_some() as i64
    }
    fn dict_del(p: P, k: I) {
        match find(p, k) {
            Some(i) => drop_at(p, i),
            None => key_error(p, k),
        }
    }
    fn dict_discard(p: P, k: I) {
        if let Some(i) = find(p, k) {
            drop_at(p, i)
        }
    }
    fn dict_pop(p: P, k: I) -> I {
        match find(p, k) {
            Some(i) => {
                let v = (*di(p).ents.add(i)).val;
                drop_at(p, i);
                v
            }
            None => {
                key_error(p, k);
                0
            }
        }
    }
    fn dict_setdefault(p: P, k: I, v: I) -> I {
        match find(p, k) {
            Some(i) => (*di(p).ents.add(i)).val,
            None => {
                put(p, k, v);
                v
            }
        }
    }
    fn dict_upd(p: P, q: P) {
        let d = di(q);
        for i in 0..d.used as usize {
            let e = *d.ents.add(i);
            if e.hash != TOMB {
                put(p, e.key, e.val);
            }
        }
    }
    fn dict_copy(p: P) -> P {
        let q = cx().alloc(80, tid(p));
        *di(q) = std::ptr::read(p as *const Dict);
        let d = di(q);
        d.ents = null_mut();
        d.index = null_mut();
        d.used = 0;
        d.len = 0;
        d.mask = 0;
        d.cap = 0;
        d.first = 0;
        for i in 0..di(p).used as usize {
            let e = *di(p).ents.add(i);
            if e.hash != TOMB {
                insert(q, e.key, e.val, e.hash);
            }
        }
        q
    }
    fn dict_clear(p: P) {
        let d = di(p);
        d.used = 0;
        d.len = 0;
        d.first = 0;
        d.cap = 0;
        d.mask = 0;
        d.ents = null_mut();
        d.index = null_mut();
    }
    fn dict_next(p: P, i: I) -> I {
        let d = di(p);
        let mut i = if i < 0 { d.first } else { i + 1 };
        while i < d.used {
            if (*d.ents.add(i as usize)).hash != TOMB {
                return i;
            }
            i += 1;
        }
        -1
    }
    fn dict_entry(p: P, i: I, w: I) -> I {
        let e = &*di(p).ents.add(i as usize);
        if w == 0 { e.key } else { e.val }
    }
    fn dict_end(p: P, last: I) -> I {
        let d = di(p);
        if d.len == 0 {
            let set = matches!(ty(tid(p)), RtTy::Set(..));
            throw("KeyError", if set { "pop from an empty set" } else { "popitem(): dictionary is empty" });
            return -1;
        }
        if last != 0 {
            return d.used - 1;
        }
        while (*d.ents.add(d.first as usize)).hash == TOMB {
            d.first += 1;
        }
        d.first
    }
    fn dict_drop(p: P, i: I) {
        if i >= 0 {
            drop_at(p, i as usize)
        }
    }
    fn dict_move(p: P, k: I, last: I) {
        let Some(i) = find(p, k) else { return key_error(p, k) };
        let e = *di(p).ents.add(i);
        if last == 0 {
            let es: Vec<Ent> = live(p).filter(|x| x.key != e.key).collect();
            let _g = NoGc::new();
            dict_clear(p);
            insert(p, e.key, e.val, e.hash);
            es.iter().for_each(|e| {
                insert(p, e.key, e.val, e.hash);
            });
        } else {
            drop_at(p, i);
            insert(p, e.key, e.val, e.hash);
        }
    }
    fn counter_add(p: P, k: I, n: I) {
        let d = di(p);
        let h = khash(d, p, k);
        match kfind(d, p, k, h) {
            Some(i) => (*d.ents.add(i)).val += n,
            None => {
                insert(p, k, n, h);
            }
        }
    }
    fn counter_upd(p: P, q: P, s: I) {
        for i in 0..di(q).used as usize {
            let e = *di(q).ents.add(i);
            if e.hash != TOMB {
                counter_add(p, e.key, s * e.val);
            }
        }
    }
    fn counter_op(op: I, a: P, b: P) -> P {
        let r = counter_new(tid(a) as i64);
        use crate::ast::Op;
        let f: fn(i64, i64) -> i64 = match op {
            o if o == Op::Add as i64 => |x, y| x + y,
            o if o == Op::Sub as i64 => |x, y| x - y,
            o if o == Op::BitAnd as i64 => i64::min,
            _ => i64::max,
        };
        for (p, q) in [(a, b), (b, a)] {
            for i in 0..di(p).used as usize {
                let e = *di(p).ents.add(i);
                if e.hash == TOMB || find(r, e.key).is_some() {
                    continue;
                }
                let o = find(q, e.key).map_or(0, |i| (*di(q).ents.add(i)).val);
                let v = if p == a { f(e.val, o) } else { f(o, e.val) };
                if v > 0 {
                    insert(r, e.key, v, e.hash);
                }
            }
        }
        r
    }
    fn most_common(p: P, n: I, pt: I, lt: I) -> P {
        let _g = NoGc::new();
        let mut es: Vec<Ent> = live(p).collect();
        es.sort_by(|a, b| b.val.cmp(&a.val));
        if n >= 0 {
            es.truncate(n as usize);
        }
        let l = list_new(lt, es.len() as i64);
        for e in es {
            let t = cx().alloc(24, pt as u32);
            st(t, 8, e.key);
            st(t, 16, e.val);
            push(l, t as i64);
        }
        l
    }
    fn set_op(op: I, a: P, b: P) -> P {
        use crate::ast::Op;
        let (x, y) = (di(a), di(b));
        if op == Op::BitOr as i64 {
            let r = dict_copy(a);
            dict_upd(r, b);
            return r;
        }
        let r = set_like(a, b);
        let keep = op == Op::BitAnd as i64;
        for i in 0..x.used as usize {
            let e = *x.ents.add(i);
            if e.hash != TOMB && kfind_any(b, e.key, e.hash) == keep {
                insert(r, e.key, 0, e.hash);
            }
        }
        if op == Op::BitXor as i64 {
            for i in 0..y.used as usize {
                let e = *y.ents.add(i);
                if e.hash != TOMB && !kfind_any(a, e.key, e.hash) {
                    insert(r, e.key, 0, e.hash);
                }
            }
        }
        r
    }
    fn set_upd(op: I, a: P, b: P) {
        use crate::ast::Op;
        if op == Op::BitOr as i64 {
            return dict_upd(a, b);
        }
        let r = set_op(op, a, b);
        let (d, s) = (di(a), di(r));
        let h = d.h;
        *d = std::ptr::read(s);
        d.h = h;
    }
    fn set_cmp(cc: I, a: P, b: P) -> I {
        let sub = |x: P, y: P| di(x).len <= di(y).len && live(x).all(|e| kfind_any(y, e.key, e.hash));
        let (n, m) = (di(a).len, di(b).len);
        (match cc {
            0 => n == m && sub(a, b),
            1 => !(n == m && sub(a, b)),
            2 => n < m && sub(a, b),
            3 => sub(a, b),
            4 => n > m && sub(b, a),
            _ => sub(b, a),
        }) as i64
    }
    fn set_disjoint(a: P, b: P) -> I {
        live(a).all(|e| !kfind_any(b, e.key, e.hash)) as i64
    }

    // ------------------------------------------------------------ the outside world
    fn argv() -> P {
        let v = host::with(|h| h.argv.clone());
        strs(v.iter().map(|s| &**s))
    }
    fn input() -> P {
        seen();
        let l = host::with(|h| h.read_line());
        if l.is_empty() {
            throw("EOFError", "EOF when reading a line");
            return null_mut();
        }
        mk(l.strip_suffix('\n').unwrap_or(&l).trim_end_matches('\r'))
    }
    fn stdin_all() -> P {
        seen();
        mk(&host::with(|h| h.read_all()))
    }
    fn stdin_line() -> P {
        seen();
        mk(&host::with(|h| h.read_line()))
    }
    fn flush() {
        host::with(|h| h.flush())
    }
    fn now(wall: I) -> F {
        seen();
        host::with(|h| h.now(wall != 0))
    }
    fn sleep(s: F) {
        seen();
        host::with(|h| h.flush());
        std::thread::sleep(std::time::Duration::from_secs_f64(s.clamp(0.0, 1e6)))
    }
    fn exists(p: P) -> I {
        seen();
        match host::with(|h| h.exists(txt(p))) {
            Ok(b) => b as i64,
            Err(e) => {
                host_err(e);
                0
            }
        }
    }
    fn getenv(p: P) -> P {
        seen();
        match host::with(|h| h.env(txt(p))) {
            Ok(Some(v)) => mk(&v),
            Ok(None) => null_mut(),
            Err(e) => {
                host_err(e);
                null_mut()
            }
        }
    }
    fn open(p: P, m: P) -> P {
        seen();
        let path = txt(p).to_string();
        let mode = txt(m).as_bytes().first().copied().unwrap_or(b'r');
        let r = if mode == b'r' {
            host::with(|h| h.read_file(&path)).map(|t| t.replace("\r\n", "\n"))
        } else {
            host::with(|h| h.write_file(&path, "", mode == b'a')).map(|_| String::new())
        };
        match r {
            Ok(text) => {
                #[allow(static_mut_refs)]
                let n = FILES.len();
                #[allow(static_mut_refs)]
                FILES.push(FileRt { path, mode, text, pos: 0 });
                boxed(T_FILE, n as i64)
            }
            Err(e) => {
                host_err(e);
                null_mut()
            }
        }
    }
    fn file_read(p: P) -> P {
        let f = file(p);
        let r = mk(&f.text[f.pos..]);
        f.pos = f.text.len();
        r
    }
    fn file_line(p: P) -> P {
        let f = file(p);
        let l = f.text[f.pos..].split_inclusive('\n').next().unwrap_or("");
        f.pos += l.len();
        mk(l)
    }
    fn file_lines(p: P) -> P {
        let f = file(p);
        let r = strs(f.text[f.pos..].split_inclusive('\n'));
        f.pos = f.text.len();
        r
    }
    fn file_write(p: P, s: P) -> I {
        let f = file(p);
        if f.mode == b'r' {
            throw("OSError", "not writable");
            return 0;
        }
        if let Err(e) = host::with(|h| h.write_file(&f.path, txt(s), true)) {
            host_err(e);
        }
        ld(s, 24)
    }
    fn json_loads(p: P) -> P {
        let r = {
            let _g = NoGc::new();
            crate::json::parse(txt(p), &mut JB)
        };
        match r {
            Ok(v) => v as P,
            Err(m) => {
                throw("ValueError", &m);
                null_mut()
            }
        }
    }
    fn json_dumps(v: I, t: I, ind: I, fl: I) -> P {
        let mut o = String::new();
        dumps(&mut o, t as u32, v, ind, 0, fl);
        mk(&o)
    }
    fn deepcopy(p: P) -> P {
        let _g = NoGc::new();
        deep(p as i64, &mut Default::default()) as P
    }
}
/// Look a key up by a hash we already have.
unsafe fn kfind_any(p: P, k: i64, h: i64) -> bool {
    let d = di(p);
    d.len > 0 && kfind(d, p, k, h).is_some()
}
