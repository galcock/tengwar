//! Built-in functions and methods the exact engine offers beyond the core ones in `interp`.
use crate::ast::*;
use crate::classes::MKind;
use crate::host;
use crate::interp::{f_to_int, spent, to_big, Interp, Stop, NOSPAN, R};
use crate::num::*;
use crate::objects::{dec_name, type_v};
use crate::value::*;
use num_bigint::BigInt;
use num_traits::{One, Signed, ToPrimitive, Zero};
use std::cell::{Cell, RefCell};
use std::rc::Rc;

type Kw = Vec<(Rc<str>, V)>;

fn fv(f: FnV) -> V {
    V::Fn(Rc::new(f))
}
pub fn not_impl(v: &V) -> bool {
    matches!(v, V::Fn(f) if matches!(&**f, FnV::Builtin(b) if &**b == "NotImplemented"))
}
/// What a call with these arguments is remembered under.
pub fn memo_key(a: &[V], kw: &[(Rc<str>, V)]) -> V {
    let mut k = a.to_vec();
    if !kw.is_empty() {
        k.push(type_v("object"));
        kw.iter().for_each(|(n, v)| k.push(tuple(vec![s(&**n), v.clone()])));
    }
    tuple(k)
}
pub fn trim(d: &mut Dict, max: Option<usize>) {
    while max.is_some_and(|m| d.len() > m) {
        let Some((k, _)) = d.first() else { break };
        d.remove(&k);
    }
}
fn file(path: &str, mode: u8, text: String) -> V {
    V::File(Rc::new(FileO { path: path.into(), mode, text: RefCell::new(text), pos: Cell::new(0) }))
}
pub fn std_file(p: &str) -> V {
    file(p, b'w', String::new())
}
/// `repr` with everything outside ASCII escaped.
pub fn ascii(t: &str) -> String {
    let mut o = String::new();
    for c in t.chars() {
        match c as u32 {
            0..=127 => o.push(c),
            n @ 128..=255 => o.push_str(&format!("\\x{n:02x}")),
            n @ 256..=65535 => o.push_str(&format!("\\u{n:04x}")),
            n => o.push_str(&format!("\\U{n:08x}")),
        }
    }
    o
}
pub fn find_bytes(h: &[u8], n: &[u8]) -> Option<usize> {
    if n.is_empty() {
        return Some(0);
    }
    h.windows(n.len()).position(|w| w == n)
}
pub fn bytes_repr(b: &[u8]) -> String {
    let q = if b.contains(&b'\'') && !b.contains(&b'"') { '"' } else { '\'' };
    let mut o = format!("b{q}");
    for c in b {
        match *c {
            b'\\' => o.push_str("\\\\"),
            b'\n' => o.push_str("\\n"),
            b'\r' => o.push_str("\\r"),
            b'\t' => o.push_str("\\t"),
            c if c as char == q => {
                o.push('\\');
                o.push(q)
            }
            32..=126 => o.push(*c as char),
            c => o.push_str(&format!("\\x{c:02x}")),
        }
    }
    o.push(q);
    o
}
/// Logarithms and roots of integers too big for a float.
pub fn big_math(f: &str, n: &BigInt) -> Option<f64> {
    if !n.is_positive() || big_to_f64(n).is_finite() {
        return None;
    }
    let sh = n.bits() - 1000;
    let m = big_to_f64(&(n >> sh));
    Some(match f {
        "log" => m.ln() + sh as f64 * std::f64::consts::LN_2,
        "log2" => m.log2() + sh as f64,
        "log10" => m.log10() + sh as f64 * std::f64::consts::LOG10_2,
        _ => return None,
    })
}
pub const MORE_MATH: &[&str] = &[
    "expm1", "log1p", "gamma", "lgamma", "erf", "erfc", "cbrt", "exp2", "asinh", "acosh", "atanh", "modf", "frexp", "ldexp", "fsum", "remainder", "nextafter", "ulp", "sumprod",
    "fma", "hypot", "_norm",
];
pub struct Dumps {
    pub ind: Option<String>,
    pub sort: bool,
    pub ascii: bool,
    pub item: String,
    pub key: String,
    pub default: Option<V>,
    pub open: RefCell<Vec<*const u8>>,
}

/// Is this a real method of a built-in type, whether or not it can be compiled?
pub fn has_method(t: &crate::ty::Ty, n: &str) -> bool {
    use crate::{ir::LK, ty::{DKind, Ty}};
    let l: &[&str] = match t {
        Ty::List(_, LK::List) => &[LIST_M],
        Ty::List(_, LK::Deque) => &[DEQUE_M],
        Ty::List(_, LK::Tuple) | Ty::Tuple(_) => &["index count"],
        Ty::List(_, LK::Iter) => &["send throw close isdisjoint mapping"],
        Ty::Dict(_, _, DKind::Counter) => &[DICT_M, "elements most_common subtract total"],
        Ty::Dict(..) => &[DICT_M, "move_to_end"],
        Ty::Set(..) => &[SET_M, SET_M2],
        Ty::Str => &[STR_M],
        Ty::Int | Ty::Float | Ty::Bool | Ty::Num => &[INT_M, "hex fromhex"],
        Ty::File => &[FILE_M],
        _ => &[],
    };
    n.starts_with("__") && n.ends_with("__") || l.iter().any(|l| l.split_whitespace().any(|x| x == n))
}
const LIST_M: &str = "append extend insert remove pop clear index count sort reverse copy";
const DEQUE_M: &str = "append appendleft extend extendleft insert remove pop popleft clear index count reverse copy rotate";
const DICT_M: &str = "get keys values items pop popitem setdefault update clear copy fromkeys";
const SET_M: &str = "union intersection difference symmetric_difference issubset issuperset isdisjoint copy";
const SET_M2: &str = "add remove discard pop clear update intersection_update difference_update symmetric_difference_update";
const STR_M: &str = "join split rsplit splitlines strip lstrip rstrip lower casefold upper capitalize title swapcase replace startswith endswith find rfind index rindex count \
    ljust rjust center zfill expandtabs partition rpartition removeprefix removesuffix format format_map encode translate maketrans isalpha isdigit isalnum isspace isupper islower \
    istitle isdecimal isnumeric isidentifier isprintable isascii";
const BYTES_M: &str = "join split rsplit splitlines strip lstrip rstrip lower upper capitalize title swapcase replace startswith endswith find rfind index rindex count ljust rjust center \
    zfill expandtabs partition rpartition removeprefix removesuffix decode hex fromhex translate isalpha isdigit isalnum isspace isupper islower istitle isascii";
const FILE_M: &str = "read readline readlines write writelines close flush seek tell truncate readable writable seekable isatty fileno";
const INT_M: &str = "bit_length bit_count conjugate to_bytes from_bytes as_integer_ratio is_integer __index__ __int__ __float__ __round__ __trunc__ __floor__ __ceil__ __add__ __sub__ \
    __mul__ __truediv__ __floordiv__ __mod__ __divmod__ __pow__ __abs__ __neg__ __pos__ __bool__ __radd__ __rsub__ __rmul__";
const SEQ_D: &str = "__len__ __iter__ __contains__ __getitem__";

impl Interp {
    /// Text for the error stream.
    pub fn complain(&mut self, t: &str) {
        host::with(|h| h.eprint(t));
    }
    /// An exception class that the library defines, or a stand-in when its module was not imported.
    pub fn lib_err<T>(&mut self, name: &str, base: &str, m: impl Into<String>, sp: Span) -> R<T> {
        let found = self.cs.v.iter().position(|c| c.is_exc && (&*c.name == name || c.name.ends_with(&format!("__{name}"))));
        match found {
            Some(c) => {
                let o = obj(c as u32, vec![V::Undef; self.cs.v[c].fields.len()]);
                if let (V::Obj(x), Some(i)) = (&o, self.cs.field(c as u32, "args")) {
                    x.f.borrow_mut()[i] = tuple(vec![s(m.into())]);
                }
                Err(self.raise(o, sp, false))
            }
            None => self.err(base, m, sp),
        }
    }
    pub fn is_flag(&self, c: u32) -> bool {
        let ci = &self.cs.v[c as usize];
        ci.is_enum && ci.mro.iter().any(|k| self.cs.v[*k as usize].decl.as_ref().is_some_and(|d| d.bases.iter().any(|b| matches!(dec_name(b), "Flag" | "IntFlag"))))
    }
    /// `IntEnum`, `StrEnum` and `IntFlag` print as their value.
    fn plain_enum(&self, c: u32) -> bool {
        self.cs.v[c as usize]
            .mro
            .iter()
            .any(|k| self.cs.v[*k as usize].decl.as_ref().is_some_and(|d| d.bases.iter().any(|b| matches!(dec_name(b), "IntEnum" | "StrEnum" | "IntFlag"))))
    }
    /// The value of an enum member.
    pub fn inner_value(&self, v: &V) -> Option<V> {
        match v {
            V::Obj(o) if self.cs.v[o.class as usize].is_enum => Some(o.f.borrow()[1].clone()),
            V::Obj(_) => None,
            v => Some(v.clone()),
        }
    }
    /// The flag with this value, whether or not it has a name of its own.
    pub fn flag(&mut self, c: u32, n: i64) -> V {
        for m in self.members(c) {
            if matches!(&m, V::Obj(o) if matches!(o.f.borrow()[1], V::Int(i) if i == n)) {
                return m;
            }
        }
        let mut f = vec![V::Undef; self.cs.v[c as usize].fields.len()];
        let parts = self.flag_names(c, n);
        (f[0], f[1]) = (if parts.is_empty() { V::None } else { s(parts.join("|")) }, V::Int(n));
        let v = obj(c, f);
        // Equal flags must be the same object.
        if let Some(x) = self.cattrs.get(&(c, format!(".{n}").into())) {
            return x.clone();
        }
        self.cattrs.insert((c, format!(".{n}").into()), v.clone());
        v
    }
    fn flag_names(&self, c: u32, n: i64) -> Vec<String> {
        self.members(c)
            .iter()
            .filter_map(|m| match m {
                V::Obj(o) => match (&o.f.borrow()[0], &o.f.borrow()[1]) {
                    (V::Str(t), V::Int(i)) if i.count_ones() == 1 && n & i == *i => Some(t.s.to_string()),
                    _ => None,
                },
                _ => None,
            })
            .collect()
    }
    pub fn flag_op(&mut self, op: Op, a: &V, b: &V) -> Option<V> {
        let (V::Obj(x), V::Obj(y)) = (a, b) else { return None };
        if x.class != y.class || !self.is_flag(x.class) {
            return None;
        }
        let (V::Int(p), V::Int(q)) = (x.f.borrow()[1].clone(), y.f.borrow()[1].clone()) else { return None };
        let n = match op {
            Op::BitOr => p | q,
            Op::BitAnd => p & q,
            Op::BitXor => p ^ q,
            _ => return None,
        };
        Some(self.flag(x.class, n))
    }
    pub fn flag_not(&mut self, o: &ObjO) -> V {
        let all = self.members(o.class).iter().fold(0, |x, m| match m {
            V::Obj(m) => match m.f.borrow()[1] {
                V::Int(i) => x | i,
                _ => x,
            },
            _ => x,
        });
        let V::Int(n) = o.f.borrow()[1] else { return V::None };
        self.flag(o.class, all & !n)
    }

    // ------------------------------------------------------------- slices

    pub fn cut(&mut self, a: &V, st: i64, step: i64, c: i64) -> V {
        let ix = (0..c).map(|i| (st + i * step) as usize);
        match a {
            V::Str(t) if t.ascii && step == 1 => s(&t.s[st as usize..(st + c) as usize]),
            V::Str(t) if t.ascii => s(ix.map(|i| t.s.as_bytes()[i] as char).collect::<String>()),
            V::Str(t) => {
                let v: Vec<char> = t.s.chars().collect();
                s(ix.map(|i| v[i]).collect::<String>())
            }
            V::List(l) => {
                let v = l.v.borrow();
                list(ix.map(|i| v[i].clone()).collect::<Vec<_>>())
            }
            V::Tuple(t) => tuple(ix.map(|i| t[i].clone()).collect()),
            V::Range(r) => range(r.0 + st * r.1, r.1 * step, c),
            V::Bytes(b) => {
                let v = b.b.borrow();
                V::Bytes(Rc::new(BytesO { b: RefCell::new(ix.map(|i| v[i]).collect()), array: b.array }))
            }
            _ => V::None,
        }
    }
    pub fn by_slice(&mut self, a: &V, p: &Rc<[V; 3]>, n: usize, sp: Span) -> R<V> {
        let (st, step, c) = self.slice_of(p, n, sp)?;
        Ok(self.cut(a, st, step, c))
    }
    fn slice_of(&mut self, p: &Rc<[V; 3]>, n: usize, sp: Span) -> R<(i64, i64, i64)> {
        let mut x = [None; 3];
        for i in 0..3 {
            x[i] = match &p[i] {
                V::None => None,
                v => Some(self.int(&v.clone(), sp)?),
            };
        }
        if x[2] == Some(0) {
            return self.err("ValueError", "slice step cannot be zero", sp);
        }
        let step = x[2].unwrap_or(1);
        let (a, _, c) = slice_ix(n as i64, x[0], x[1], step);
        Ok((a, step, c))
    }

    // -------------------------------------------------------------- bytes

    pub fn byte(&mut self, v: &V, sp: Span) -> R<u8> {
        let i = self.int(v, sp)?;
        match u8::try_from(i) {
            Ok(b) => Ok(b),
            _ => self.err("ValueError", if let V::Int(_) = v { "byte must be in range(0, 256)" } else { "bytes must be in range(0, 256)" }, sp),
        }
    }
    pub fn to_bytes(&mut self, v: &V, sp: Span) -> R<Vec<u8>> {
        match v {
            V::Bytes(b) => Ok(b.b.borrow().clone()),
            V::Str(_) => self.err("TypeError", "a bytes-like object is required, not 'str'", sp),
            _ => {
                let mut o = vec![];
                for x in self.iter(v, sp)? {
                    let i = self.int(&x, sp)?;
                    match u8::try_from(i) {
                        Ok(b) => o.push(b),
                        _ => return self.err("ValueError", "bytes must be in range(0, 256)", sp),
                    }
                }
                Ok(o)
            }
        }
    }
    fn encode(&mut self, t: &str, enc: &str, errors: &str, sp: Span) -> R<Vec<u8>> {
        let e = enc.to_lowercase().replace('_', "-");
        let top = match &*e {
            "utf-8" | "utf8" => return Ok(t.as_bytes().to_vec()),
            "utf-16" | "utf16" | "utf-16-le" | "utf-16-be" => {
                let be = e.ends_with("be");
                let mut o = if e.ends_with("le") || be { vec![] } else { vec![0xff, 0xfe] };
                t.encode_utf16().for_each(|u| o.extend(if be { u.to_be_bytes() } else { u.to_le_bytes() }));
                return Ok(o);
            }
            "ascii" | "us-ascii" => 128,
            "latin-1" | "latin1" | "iso-8859-1" | "iso8859-1" => 256,
            _ => return self.err("LookupError", format!("unknown encoding: {enc}"), sp),
        };
        let mut o = vec![];
        for (i, c) in t.chars().enumerate() {
            let n = c as u32;
            if n < top {
                o.push(n as u8);
                continue;
            }
            match errors {
                "ignore" => {}
                "replace" => o.push(b'?'),
                "xmlcharrefreplace" => o.extend(format!("&#{n};").bytes()),
                "backslashreplace" => o.extend(ascii(&c.to_string()).bytes()),
                _ => {
                    let name = if top == 128 { "ascii" } else { "latin-1" };
                    let m = format!("'{name}' codec can't encode character '{}' in position {i}: ordinal not in range({top})", ascii(&c.to_string()));
                    return self.err("UnicodeEncodeError", m, sp);
                }
            }
        }
        Ok(o)
    }
    fn decode(&mut self, b: &[u8], enc: &str, errors: &str, sp: Span) -> R<String> {
        let e = enc.to_lowercase().replace('_', "-");
        match &*e {
            "utf-8" | "utf8" | "utf-8-sig" => {
                let b = if e.ends_with("sig") { b.strip_prefix(&[0xef, 0xbb, 0xbf]).unwrap_or(b) } else { b };
                match std::str::from_utf8(b) {
                    Ok(t) => Ok(t.to_string()),
                    Err(_) if errors == "replace" => Ok(String::from_utf8_lossy(b).into_owned()),
                    Err(_) if errors == "ignore" => Ok(b.utf8_chunks().map(|c| c.valid()).collect()),
                    Err(x) => {
                        let i = x.valid_up_to();
                        let why = match x.error_len() {
                            None => "unexpected end of data",
                            _ if !(0xc2..=0xf4).contains(&b[i]) => "invalid start byte",
                            _ => "invalid continuation byte",
                        };
                        self.err("UnicodeDecodeError", format!("'utf-8' codec can't decode byte 0x{:02x} in position {i}: {why}", b[i]), sp)
                    }
                }
            }
            "ascii" | "us-ascii" => match b.iter().position(|b| *b > 127) {
                Some(i) if errors == "strict" => self.err("UnicodeDecodeError", format!("'ascii' codec can't decode byte 0x{:02x} in position {i}: ordinal not in range(128)", b[i]), sp),
                _ => Ok(b.iter().filter(|b| **b < 128 || errors == "replace").map(|b| if *b < 128 { *b as char } else { '\u{fffd}' }).collect()),
            },
            "latin-1" | "latin1" | "iso-8859-1" | "iso8859-1" => Ok(b.iter().map(|b| *b as char).collect()),
            "utf-16" | "utf16" | "utf-16-le" | "utf-16-be" => {
                let (b, be) = match b {
                    [0xff, 0xfe, r @ ..] if e.len() < 7 => (r, false),
                    [0xfe, 0xff, r @ ..] if e.len() < 7 => (r, true),
                    b => (b, e.ends_with("be")),
                };
                let u: Vec<u16> = b.chunks(2).map(|c| if be { u16::from_be_bytes([c[0], c[1 % c.len()]]) } else { u16::from_le_bytes([c[0], c[1 % c.len()]]) }).collect();
                Ok(String::from_utf16_lossy(&u))
            }
            _ => self.err("LookupError", format!("unknown encoding: {enc}"), sp),
        }
    }

    // ------------------------------------------------- what values look like

    pub fn enum_str(&mut self, v: &V, sp: Span) -> R<String> {
        let V::Obj(o) = v else { return Ok(String::new()) };
        if self.plain_enum(o.class) {
            let x = o.f.borrow()[1].clone();
            return self.str(&x, sp);
        }
        let name = self.cs.v[o.class as usize].name.clone();
        Ok(match o.f.borrow()[0].clone() {
            V::Str(n) => format!("{name}.{}", n.s),
            _ => {
                let x = o.f.borrow()[1].clone();
                format!("{name}({})", self.repr(&x, sp)?)
            }
        })
    }
    /// `repr` of an object that does not define one.
    pub fn plain_repr(&mut self, v: &V, sp: Span) -> R<String> {
        let V::Obj(o) = v else { return Ok(String::new()) };
        let cs = self.cs.clone();
        let c = &cs.v[o.class as usize];
        if c.is_exc {
            let a = o.f.borrow()[cs.field(o.class, "args").unwrap_or(0)].clone();
            let V::Tuple(a) = a else { return Ok(format!("{}()", c.name)) };
            return Ok(match a.len() {
                1 => format!("{}({})", self.shown(&c.name), self.repr(&a[0], sp)?),
                0 => format!("{}()", self.shown(&c.name)),
                _ => format!("{}{}", self.shown(&c.name), self.repr(&V::Tuple(a), sp)?),
            });
        }
        if c.is_enum {
            let (n, x) = (o.f.borrow()[0].clone(), o.f.borrow()[1].clone());
            let x = self.repr(&x, sp)?;
            return Ok(match n {
                V::Str(n) => format!("<{}.{}: {x}>", c.name, n.s),
                _ => format!("<{}: {x}>", c.name),
            });
        }
        if c.dataclass || c.named_tuple {
            let mut out = vec![];
            for f in &c.init_fields {
                let i = self.field_info(o.class, &f.name);
                if !i.repr || i.init_var {
                    continue;
                }
                let x = match cs.field(o.class, &f.name) {
                    Some(k) => o.f.borrow()[k].clone(),
                    None => self.attr(v, &f.name, sp)?,
                };
                if let V::Undef = x {
                    let t = self.type_name(v);
                    return self.err("AttributeError", format!("'{t}' object has no attribute '{}'", f.name), sp);
                }
                out.push(format!("{}={}", f.name, self.repr(&x, sp)?));
            }
            let n = if c.dataclass && !c.named_tuple { &c.qual } else { &c.name };
            return Ok(format!("{}({})", self.shown(n), out.join(", ")));
        }
        if let Some(x) = self.inner(v) {
            let r = self.repr(&x, sp)?;
            return Ok(match c.mixin {
                Some("set" | "frozenset" | "deque" | "OrderedDict") => {
                    let r = r.trim_start_matches("frozenset").trim_start_matches("deque").trim_start_matches("OrderedDict");
                    if r.starts_with('(') {
                        format!("{}{r}", c.name)
                    } else {
                        format!("{}({r})", c.name)
                    }
                }
                Some("defaultdict") => format!("{}{}", c.name, r.trim_start_matches("defaultdict")),
                _ => r,
            });
        }
        let at = Rc::as_ptr(o) as *const u8 as usize;
        let lib = c.decl.as_ref().is_some_and(|d| d.span.s >= self.m.user_len);
        Ok(if lib { format!("<{} object at {at:#x}>", self.shown(&c.name)) } else { format!("<__main__.{} object at {at:#x}>", c.qual) })
    }
    /// A library class is stored as `module__Name`.
    fn shown<'a>(&self, n: &'a str) -> &'a str {
        n.split_once("__").filter(|x| !x.0.is_empty() && x.1.starts_with(|c: char| c.is_ascii_uppercase())).map_or(n, |x| x.1)
    }
    /// The fields a dataclass compares and hashes, as a tuple.
    pub fn compared_fields(&self, o: &ObjO) -> V {
        let c = &self.cs.v[o.class as usize];
        let f = o.f.borrow();
        let mut out = vec![];
        for x in &c.init_fields {
            if let Some(i) = self.cs.field(o.class, &x.name) {
                if self.finfo.is_empty() || self.field_info(o.class, &x.name).compare {
                    out.push(f[i].clone())
                }
            }
        }
        tuple(out)
    }
    /// `==` for objects that do not define it.
    pub fn plain_eq(&mut self, a: &V, b: &V, sp: Span) -> R<bool> {
        if same(a, b) {
            return Ok(true);
        }
        if let (V::Obj(x), V::Obj(y)) = (a, b) {
            let c = &self.cs.v[x.class as usize];
            if c.dataclass && !c.no_eq && x.class == y.class {
                let (p, q) = (self.compared_fields(x), self.compared_fields(y));
                return self.eq(&p, &q, sp);
            }
            if c.is_enum && x.class == y.class {
                return Ok(false);
            }
        }
        let (x, y) = (self.inner(a), self.inner(b));
        if x.is_none() && y.is_none() {
            return Ok(false);
        }
        let (x, y) = (x.unwrap_or(a.clone()), y.unwrap_or(b.clone()));
        if matches!(x, V::Obj(_)) || matches!(y, V::Obj(_)) {
            return Ok(false);
        }
        self.eq(&x, &y, sp)
    }

    pub fn is_instance(&mut self, v: &V, t: &V, sp: Span) -> R<bool> {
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
            V::Fn(f) => match &**f {
                FnV::Class(c) => {
                    let c = *c;
                    if matches!(v, V::Obj(o) if self.cs.is_sub(o.class, c)) {
                        return Ok(true);
                    }
                    if let Some(m) = self.meta(c) {
                        if self.cs.has(m, "__instancecheck__") {
                            let r = self.method(t, "__instancecheck__", vec![v.clone()], vec![], sp)?;
                            return self.truthy(&r, sp);
                        }
                    }
                    let d = self.cs.v[c as usize].decl.clone();
                    if let (V::Fn(k), true) = (v, self.cs.v[c as usize].mixin == Some("type")) {
                        if let FnV::Class(k) = **k {
                            return Ok(self.meta(k).is_some_and(|m| self.cs.is_sub(m, c)));
                        }
                    }
                    let Some(d) = d.filter(|d| d.bases.iter().any(|b| dec_name(b) == "Protocol" || matches!(&b.k, EK::Index(b, _) if dec_name(b) == "Protocol"))) else { return Ok(false) };
                    for m in d.methods.iter().map(|m| &m.name).chain(d.fields.iter().map(|f| &f.name)) {
                        if self.attr_opt(v, m, sp)?.is_none() {
                            return Ok(false);
                        }
                    }
                    Ok(true)
                }
                FnV::Union(ts) => self.is_instance(v, &tuple(ts.clone()), sp),
                FnV::Object => Ok(true),
                FnV::Builtin(b) => Ok(self.is_builtin(v, b)),
                _ => self.err("TypeError", "isinstance() arg 2 must be a type, a tuple of types, or a union", sp),
            },
            _ => self.err("TypeError", "isinstance() arg 2 must be a type, a tuple of types, or a union", sp),
        }
    }
    fn is_builtin(&mut self, v: &V, b: &str) -> bool {
        let b = b.rsplit('.').next().unwrap();
        if b == "object" || b == "Any" {
            return true;
        }
        if let V::Obj(o) = v {
            let c = o.class;
            let any = |m: &[&str]| m.iter().all(|m| self.cs.has(c, m));
            match b {
                "Enum" => return self.cs.v[c as usize].is_enum,
                "Flag" => return self.is_flag(c),
                "IntEnum" | "StrEnum" | "IntFlag" => {
                    let ci = &self.cs.v[c as usize];
                    return ci.mro.iter().any(|k| self.cs.v[*k as usize].decl.as_ref().is_some_and(|d| d.bases.iter().any(|x| dec_name(x) == b)));
                }
                "Hashable" => return self.hashable(v, NOSPAN).is_ok(),
                "Callable" if any(&["__call__"]) => return true,
                "Iterator" if any(&["__next__", "__iter__"]) => return true,
                "Iterable" if any(&["__iter__"]) => return true,
                "Sized" if any(&["__len__"]) => return true,
                "Container" if any(&["__contains__"]) => return true,
                "Collection" if any(&["__len__", "__iter__", "__contains__"]) => return true,
                "ABC" => return true,
                _ => {}
            }
            // Abstract types that a class names as its base.
            let named = self.cs.v[c as usize].mro.iter().any(|k| {
                self.cs.v[*k as usize].decl.as_ref().is_some_and(|d| {
                    d.bases.iter().any(|x| {
                        let n = dec_name(if let EK::Index(x, _) = &x.k { x } else { x });
                        n == b || matches!((n, b), ("MutableMapping", "Mapping") | ("MutableSequence", "Sequence") | ("MutableSet", "Set"))
                    })
                })
            });
            return named || self.inner(v).is_some_and(|x| self.is_builtin(&x, b));
        }
        let t = self.type_name(v);
        match b {
            "int" => matches!(v, V::Int(_) | V::Big(_) | V::Bool(_)),
            "dict" | "Mapping" | "MutableMapping" | "Dict" => matches!(v, V::Dict(_)),
            "list" | "List" => matches!(v, V::List(l) if !l.deque),
            "str" | "Text" => matches!(v, V::Str(_)),
            "Sequence" => matches!(v, V::List(_) | V::Tuple(_) | V::Str(_) | V::Range(..) | V::Bytes(_)),
            "MutableSequence" => matches!(v, V::List(_)) || matches!(v, V::Bytes(b) if b.array),
            "Set" => matches!(v, V::Set(_) | V::View(_, 0 | 2)),
            "MutableSet" => matches!(v, V::Set(s) if !s.frozen),
            "Number" | "Complex" | "Real" => matches!(v, V::Int(_) | V::Big(_) | V::Bool(_) | V::Float(_)),
            "Integral" | "Rational" => matches!(v, V::Int(_) | V::Big(_) | V::Bool(_)),
            "Callable" => matches!(v, V::Fn(f) if !matches!(**f, FnV::Object)),
            "Hashable" => self.hashable(v, NOSPAN).is_ok(),
            "Iterable" => match v {
                V::Fn(f) => matches!(**f, FnV::Class(c) if self.cs.v[c as usize].is_enum),
                v => !matches!(v, V::None | V::Int(_) | V::Float(_) | V::Bool(_) | V::Big(_)),
            },
            "Iterator" => matches!(v, V::Iter(_) | V::File(_)),
            "Generator" => matches!(v, V::Iter(i) if i.name == "generator"),
            "Sized" | "Collection" | "Container" => {
                matches!(v, V::Str(_) | V::List(_) | V::Tuple(_) | V::Dict(_) | V::Set(_) | V::Range(..) | V::Bytes(_) | V::View(..))
            }
            "type" | "Type" => match v {
                V::Fn(f) => match &**f {
                    FnV::Class(_) => true,
                    FnV::Builtin(b) => self.is_type(b),
                    _ => false,
                },
                _ => false,
            },
            "FunctionType" | "LambdaType" => t == "function",
            "GeneratorType" => t == "generator",
            "ModuleType" => false,
            "TextIOBase" | "IOBase" => matches!(v, V::File(_)),
            b => t == b,
        }
    }

    // --------------------------------------------- attributes of built-ins

    pub fn value_attr(&mut self, v: &V, n: &str) -> Option<V> {
        Some(match (v, n) {
            (_, "__class__") => self.class_of(v),
            (_, "__doc__") => V::None,
            (V::Int(_) | V::Big(_), "real" | "numerator") => v.clone(),
            (V::Bool(b), "real" | "numerator") => V::Int(*b as i64),
            (V::Int(_) | V::Big(_) | V::Bool(_), "imag") => V::Int(0),
            (V::Int(_) | V::Big(_) | V::Bool(_), "denominator") => V::Int(1),
            (V::Float(_), "real") => v.clone(),
            (V::Float(_), "imag") => V::Float(0.0),
            (V::List(l), "maxlen") if l.deque => l.maxlen.map_or(V::None, |m| V::Int(m as i64)),
            (V::Dict(d), "default_factory") if d.kind == DK::Default => d.factory.clone(),
            (V::Range(r), "start") => V::Int(r.0),
            (V::Range(r), "step") => V::Int(r.1),
            (V::Range(r), "stop") => V::Int(r.0 + r.1 * r.2),
            (V::Slice(p), "start") => p[0].clone(),
            (V::Slice(p), "stop") => p[1].clone(),
            (V::Slice(p), "step") => p[2].clone(),
            (V::File(f), "name") => s(&*f.path),
            (V::File(f), "mode") => s((f.mode as char).to_string()),
            (V::File(f), "closed") => V::Bool(f.pos.get() == usize::MAX),
            (V::File(_), "encoding") => s("utf-8"),
            (V::Iter(i), "__name__") => match &*i.k.borrow() {
                It::Gen(g) => s(&*g.fr.f.name),
                _ => s("<genexpr>"),
            },
            _ => return None,
        })
    }
    /// Does this built-in value have a method of this name?
    pub fn knows(&self, v: &V, n: &str) -> bool {
        let is = |l: &str| l.split_whitespace().any(|x| x == n);
        let any = matches!(n, "__str__" | "__repr__" | "__eq__" | "__ne__" | "__hash__" | "__format__" | "__init__" | "__lt__" | "__le__" | "__gt__" | "__ge__" | "__dir__" | "__sizeof__");
        any && !(n == "__hash__" && matches!(v, V::List(_) | V::Dict(_)))
            || match v {
                V::List(l) => is(if l.deque { DEQUE_M } else { LIST_M }) || is(SEQ_D) || matches!(n, "__add__" | "__mul__" | "__setitem__" | "__delitem__" | "__reversed__"),
                V::Tuple(_) => is("index count __add__ __mul__") || is(SEQ_D),
                V::Dict(d) => {
                    is(DICT_M)
                        || is(SEQ_D)
                        || matches!(n, "__setitem__" | "__delitem__" | "__or__")
                        || d.kind == DK::Counter && is("elements most_common subtract total")
                        || d.kind == DK::Ordered && n == "move_to_end"
                        || d.kind == DK::Default && n == "__missing__"
                }
                V::Set(f) => is(SET_M) || !f.frozen && is(SET_M2) || is("__len__ __iter__ __contains__ __and__ __or__ __sub__ __xor__"),
                V::Str(_) => is(STR_M) || is(SEQ_D) || is("__add__ __mul__ __mod__"),
                V::Bytes(b) => is(BYTES_M) || is(SEQ_D) || b.array && is("append extend insert remove pop clear reverse copy __setitem__"),
                V::Int(_) | V::Big(_) | V::Bool(_) => is(INT_M),
                V::Float(_) => is(INT_M) && !is("bit_length bit_count to_bytes from_bytes __index__") || is("hex fromhex"),
                V::Range(..) => is("index count") || is(SEQ_D),
                V::File(f) => is(FILE_M) || is("__enter__ __exit__ __iter__ __next__") || matches!(&*f.path, "<string>" | "<bytes>") && n == "getvalue",
                V::Iter(i) => matches!(n, "__iter__" | "__next__") || i.name == "generator" && is("send throw close"),
                V::View(_, k) => is("__len__ __iter__ __contains__") || *k != 1 && n == "isdisjoint",
                V::Slice(_) => n == "indices",
                V::Fn(f) => matches!(**f, FnV::Re(_) | FnV::Match(_)) || n == "__call__" || matches!(**f, FnV::Desc(0, _)) && is("getter setter deleter"),
                _ => false,
            }
    }

    // ------------------------------------------------------- str.format

    pub fn str_format(&mut self, t: &str, a: &[V], kw: &[(Rc<str>, V)], sp: Span) -> R<String> {
        let mut auto = 0;
        self.fill(t, &mut |me, n| {
            if n.is_empty() || n.bytes().all(|b| b.is_ascii_digit()) {
                let i = if n.is_empty() {
                    auto += 1;
                    auto - 1
                } else {
                    n.parse().unwrap_or(usize::MAX)
                };
                return match a.get(i) {
                    Some(v) => Ok(v.clone()),
                    None => me.err("IndexError", format!("Replacement index {i} out of range for positional args tuple"), sp),
                };
            }
            match kw.iter().find(|k| &*k.0 == n) {
                Some(k) => Ok(k.1.clone()),
                None => me.key_error(&s(n), sp),
            }
        }, sp, 0)
    }
    pub fn str_format_map(&mut self, t: &str, m: &V, sp: Span) -> R<String> {
        self.fill(t, &mut |me, n| me.get_item(m, &s(n), sp), sp, 0)
    }
    fn fill(&mut self, t: &str, get: &mut dyn FnMut(&mut Self, &str) -> R<V>, sp: Span, depth: usize) -> R<String> {
        let mut o = String::new();
        let c: Vec<char> = t.chars().collect();
        let mut i = 0;
        while i < c.len() {
            let x = c[i];
            i += 1;
            if x != '{' && x != '}' {
                o.push(x);
                continue;
            }
            if c.get(i) == Some(&x) {
                i += 1;
                o.push(x);
                continue;
            }
            if x == '}' {
                return self.err("ValueError", "Single '}' encountered in format string", sp);
            }
            let (st, mut d) = (i, 1);
            while i < c.len() {
                match c[i] {
                    '{' => d += 1,
                    '}' => d -= 1,
                    _ => {}
                }
                if d == 0 {
                    break;
                }
                i += 1;
            }
            if d > 0 {
                return self.err("ValueError", if i == st { "Single '{' encountered in format string" } else { "expected '}' before end of string" }, sp);
            }
            let f: String = c[st..i].iter().collect();
            i += 1;
            let cut = f.find([':', '!']).unwrap_or(f.len());
            let (name, rest) = f.split_at(cut);
            let (conv, spec) = match rest.strip_prefix('!') {
                Some(r) => (r.chars().next().unwrap_or(' '), r.get(1..).unwrap_or("").strip_prefix(':').unwrap_or("")),
                None => (' ', rest.strip_prefix(':').unwrap_or("")),
            };
            let end = name.find(['.', '[']).unwrap_or(name.len());
            let (head, mut path) = name.split_at(end);
            let mut v = get(self, head)?;
            while !path.is_empty() {
                if let Some(r) = path.strip_prefix('.') {
                    let e = r.find(['.', '[']).unwrap_or(r.len());
                    v = self.attr(&v, &r[..e], sp)?;
                    path = &r[e..];
                } else {
                    let e = path.find(']').unwrap_or(path.len() - 1);
                    let k = &path[1..e];
                    let k = k.parse::<i64>().map_or_else(|_| s(k), V::Int);
                    v = self.get_item(&v, &k, sp)?;
                    path = &path[e + 1..];
                }
            }
            let v = match conv {
                'r' => s(self.repr(&v, sp)?),
                's' => s(self.str(&v, sp)?),
                'a' => s(ascii(&self.repr(&v, sp)?)),
                _ => v,
            };
            let spec = if spec.contains('{') && depth < 2 { self.fill(spec, get, sp, depth + 1)? } else { spec.to_string() };
            o.push_str(&self.format(&v, &spec, sp)?);
        }
        Ok(o)
    }

    // -------------------------------------------------------------- JSON

    pub fn dumps(&mut self, v: &V, st: &Dumps, lvl: usize, o: &mut String, sp: Span) -> R<()> {
        let nl = |o: &mut String, l: usize| {
            if let Some(n) = &st.ind {
                o.push('\n');
                o.push_str(&n.repeat(l));
            }
        };
        let at = match v {
            V::List(l) => Rc::as_ptr(l) as *const u8,
            V::Dict(l) => Rc::as_ptr(l) as *const u8,
            V::Obj(l) => Rc::as_ptr(l) as *const u8,
            _ => std::ptr::null(),
        };
        if !at.is_null() {
            if st.open.borrow().contains(&at) {
                return self.err("ValueError", "Circular reference detected", sp);
            }
            st.open.borrow_mut().push(at);
        }
        match v {
            V::None => o.push_str("null"),
            V::Bool(b) => o.push_str(if *b { "true" } else { "false" }),
            V::Int(_) | V::Big(_) => o.push_str(&self.repr(v, sp)?),
            V::Float(f) => o.push_str(&crate::json::float(*f)),
            V::Str(s) => crate::json::quote(&s.s, st.ascii, o),
            V::List(l) if l.deque => return self.not_json(v, st, lvl, o, sp),
            V::List(_) | V::Tuple(_) => {
                let xs = self.iter(v, sp)?;
                o.push('[');
                for (i, x) in xs.iter().enumerate() {
                    if i > 0 {
                        o.push_str(&st.item);
                    }
                    nl(o, lvl + 1);
                    self.dumps(x, st, lvl + 1, o, sp)?;
                }
                if !xs.is_empty() {
                    nl(o, lvl);
                }
                o.push(']');
            }
            V::Dict(d) => {
                let mut es: Vec<(V, V)> = d.d.borrow().iter().cloned().collect();
                if st.sort {
                    let ks = self.sort(es.iter().map(|e| e.0.clone()).collect(), None, false, sp)?;
                    es = ks.into_iter().map(|k| (k.clone(), d.d.borrow().get(&k).cloned().unwrap())).collect();
                }
                o.push('{');
                for (i, (k, x)) in es.iter().enumerate() {
                    if i > 0 {
                        o.push_str(&st.item);
                    }
                    nl(o, lvl + 1);
                    let k = if let V::Obj(_) = k { self.inner(k).unwrap_or(k.clone()) } else { k.clone() };
                    let ks = match &k {
                        V::Str(s) => s.s.to_string(),
                        V::None => "null".into(),
                        V::Bool(b) => b.to_string(),
                        V::Int(_) | V::Float(_) | V::Big(_) => self.repr(&k, sp)?,
                        _ => {
                            let t = self.type_name(&k);
                            return self.err("TypeError", format!("keys must be str, int, float, bool or None, not {t}"), sp);
                        }
                    };
                    crate::json::quote(&ks, st.ascii, o);
                    o.push_str(&st.key);
                    self.dumps(x, st, lvl + 1, o, sp)?;
                }
                if !es.is_empty() {
                    nl(o, lvl);
                }
                o.push('}');
            }
            _ => match self.inner(v) {
                Some(x) => self.dumps(&x, st, lvl, o, sp)?,
                None => self.not_json(v, st, lvl, o, sp)?,
            },
        }
        if !at.is_null() {
            st.open.borrow_mut().pop();
        }
        Ok(())
    }
    fn not_json(&mut self, v: &V, st: &Dumps, lvl: usize, o: &mut String, sp: Span) -> R<()> {
        if let Some(f) = &st.default {
            let x = self.call(f, vec![v.clone()], vec![], sp)?;
            return self.dumps(&x, st, lvl, o, sp);
        }
        let t = self.type_name(v);
        self.err("TypeError", format!("Object of type {t} is not JSON serializable"), sp)
    }

    // --------------------------------------------------- built-in functions

    pub fn more(&mut self, b: &str, mut a: Vec<V>, kw: Kw, sp: Span) -> R<V> {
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
        macro_rules! sarg {
            ($i:expr) => {
                match a.get($i) {
                    Some(V::Str(s)) => s.s.to_string(),
                    Some(v) => match self.inner(v) {
                        Some(V::Str(s)) => s.s.to_string(),
                        _ => {
                            let t = self.type_name(&v.clone());
                            return self.err("TypeError", format!("{b}() argument {} must be str, not {t}", $i + 1), sp);
                        }
                    },
                    None => return self.err("TypeError", format!("{b}() is missing an argument"), sp),
                }
            };
        }
        if let Some(r) = b.strip_prefix("operator.") {
            return self.operator(r, a, kw, sp);
        }
        if let Some(r) = b.strip_prefix("math.") {
            return self.more_math(r, a, sp);
        }
        Ok(match b {
            "getattr" => {
                let n = match arg!(1) {
                    V::Str(n) => n.s.to_string(),
                    _ => return self.err("TypeError", "attribute name must be string, not 'int'", sp),
                };
                let o = arg!(0);
                if argc < 3 {
                    return self.attr(&o, &n, sp);
                }
                self.tries += 1;
                let r = self.attr_opt(&o, &n, sp);
                self.tries -= 1;
                match r {
                    Ok(Some(v)) => v,
                    Ok(None) => arg!(2),
                    Err(Stop::Exc(x)) if self.is_exc(&x.obj, "AttributeError") => arg!(2),
                    Err(e) => return Err(e),
                }
            }
            "hasattr" => {
                let n = sarg!(1);
                self.tries += 1;
                let r = self.attr_opt(&arg!(0), &n, sp);
                self.tries -= 1;
                match r {
                    Ok(v) => V::Bool(v.is_some()),
                    Err(Stop::Exc(x)) if self.is_exc(&x.obj, "AttributeError") => V::Bool(false),
                    Err(e) => return Err(e),
                }
            }
            "setattr" => {
                let n = sarg!(1);
                self.set_attr(&arg!(0), &n, arg!(2), sp)?;
                V::None
            }
            "delattr" => {
                let n = sarg!(1);
                self.drop_attr(&arg!(0), &n, false, sp)?;
                V::None
            }
            "vars" => {
                let o = arg!(0);
                match self.attr_opt(&o, "__dict__", sp)? {
                    Some(d) => d,
                    None => return self.err("TypeError", "vars() argument must have __dict__ attribute", sp),
                }
            }
            "dir" => {
                let mut n: Vec<String> = vec![];
                let o = arg!(0);
                let c = match &o {
                    V::Obj(x) => {
                        let f = self.cs.v[x.class as usize].fields.clone();
                        n.extend(f.iter().zip(x.f.borrow().iter()).filter(|x| !matches!(x.1, V::Undef)).map(|f| f.0.to_string()));
                        n.extend(x.x.borrow().iter().filter(|k| &*k.0 != ".").map(|k| k.0.to_string()));
                        Some(x.class)
                    }
                    V::Fn(f) => match **f {
                        FnV::Class(c) => Some(c),
                        _ => None,
                    },
                    _ => None,
                };
                if let Some(c) = c {
                    for k in self.cs.v[c as usize].mro.clone() {
                        let k = &self.cs.v[k as usize];
                        n.extend(k.methods.keys().map(|m| m.to_string()));
                        n.extend(k.statics.iter().map(|m| m.0.to_string()));
                    }
                } else {
                    for l in [LIST_M, DICT_M, STR_M, SET_M, SET_M2, INT_M, SEQ_D, DEQUE_M, FILE_M] {
                        n.extend(l.split_whitespace().filter(|m| self.knows(&o, m)).map(String::from));
                    }
                }
                n.extend(["__class__", "__doc__", "__eq__", "__hash__", "__init__", "__repr__", "__str__"].map(String::from));
                n.sort();
                n.dedup();
                list(n.into_iter().map(s).collect::<Vec<_>>())
            }
            "issubclass" => {
                let (c, t) = (arg!(0), arg!(1));
                V::Bool(self.is_subclass(&c, &t, sp)?)
            }
            "ascii" => s(ascii(&self.repr(&arg!(0), sp)?)),
            "slice" => {
                let p = match argc {
                    1 => [V::None, arg!(0), V::None],
                    2 => [arg!(0), arg!(1), V::None],
                    _ => [arg!(0), arg!(1), arg!(2)],
                };
                V::Slice(Rc::new(p))
            }
            "property" => fv(FnV::Desc(0, a.first().cloned().or(kwarg("fget")).unwrap_or(V::None))),
            "classmethod" => fv(FnV::Desc(1, arg!(0))),
            "staticmethod" => fv(FnV::Desc(2, arg!(0))),
            "__raise_from__" => {
                let e = self.instance(&arg!(0), sp)?;
                let c = match arg!(1) {
                    V::None => V::None,
                    c => self.instance(&c, sp)?,
                };
                if let V::Obj(o) = &e {
                    let mut x = o.x.borrow_mut();
                    x.retain(|k| &*k.0 != "__cause__");
                    x.push(("__cause__".into(), c));
                    x.push(("__suppress_context__".into(), V::Bool(true)));
                }
                e
            }
            "bytes" | "bytearray" => {
                let v = match a.first() {
                    None => vec![],
                    Some(V::Str(t)) => {
                        let Some(e) = a.get(1).cloned().or(kwarg("encoding")) else { return self.err("TypeError", "string argument without an encoding", sp) };
                        let e = self.str(&e, sp)?;
                        self.encode(&t.s.clone(), &e, "strict", sp)?
                    }
                    Some(V::Int(n)) => {
                        if *n < 0 {
                            return self.err("ValueError", "negative count", sp);
                        }
                        self.charge(*n as u64 / 8)?;
                        if !crate::mem::fits(*n as usize) {
                            return self.err("MemoryError", "", sp);
                        }
                        vec![0; *n as usize]
                    }
                    Some(v @ V::Obj(o)) if self.cs.has(o.class, "__bytes__") => {
                        let r = self.method(&v.clone(), "__bytes__", vec![], vec![], sp)?;
                        self.to_bytes(&r, sp)?
                    }
                    Some(v) => self.to_bytes(&v.clone(), sp)?,
                };
                V::Bytes(Rc::new(BytesO { b: RefCell::new(v), array: b == "bytearray" }))
            }
            "bytes.fromhex" | "bytearray.fromhex" => {
                let t: Vec<u8> = sarg!(0).bytes().filter(|b| !b.is_ascii_whitespace()).collect();
                let v: Option<Vec<u8>> = t.chunks(2).map(|c| u8::from_str_radix(std::str::from_utf8(c).ok().filter(|c| c.len() == 2)?, 16).ok()).collect();
                match v {
                    Some(v) => V::Bytes(Rc::new(BytesO { b: RefCell::new(v), array: b == "bytearray.fromhex" })),
                    None => return self.err("ValueError", "non-hexadecimal number found in fromhex() arg at position 0", sp),
                }
            }
            "dict.fromkeys" | "OrderedDict.fromkeys" | "Counter.fromkeys" => {
                let mut d = Dict::default();
                let v = a.get(1).cloned().unwrap_or(V::None);
                for k in self.iter(&arg!(0), sp)? {
                    self.hashable(&k, sp)?;
                    d.insert(k, v.clone());
                }
                V::Dict(Rc::new(DictO { d: RefCell::new(d), kind: if b == "dict.fromkeys" { DK::Plain } else { DK::Ordered }, factory: V::None }))
            }
            "int.from_bytes" => {
                let v = self.to_bytes(&arg!(0), sp)?;
                let order = match a.get(1).cloned().or(kwarg("byteorder")) {
                    Some(o) => self.str(&o, sp)?,
                    None => "big".into(),
                };
                let signed = matches!(kwarg("signed"), Some(V::Bool(true)));
                big(match (&*order, signed) {
                    ("big", false) => BigInt::from_bytes_be(num_bigint::Sign::Plus, &v),
                    ("big", true) => BigInt::from_signed_bytes_be(&v),
                    (_, false) => BigInt::from_bytes_le(num_bigint::Sign::Plus, &v),
                    _ => BigInt::from_signed_bytes_le(&v),
                })
            }
            "str.maketrans" => {
                let mut d = Dict::default();
                if argc == 1 {
                    for (k, v) in self.pairs(&arg!(0), sp)? {
                        let k = match &k {
                            V::Str(k) if k.len() == 1 => V::Int(k.at(0) as i64),
                            V::Str(_) => return self.err("ValueError", "string keys in translate table must be of length 1", sp),
                            k => k.clone(),
                        };
                        d.insert(k, v);
                    }
                } else {
                    let (x, y) = (sarg!(0), sarg!(1));
                    if x.chars().count() != y.chars().count() {
                        return self.err("ValueError", "the first two maketrans arguments must have equal length", sp);
                    }
                    x.chars().zip(y.chars()).for_each(|(p, q)| d.insert(V::Int(p as i64), V::Int(q as i64)));
                    if argc > 2 {
                        sarg!(2).chars().for_each(|c| d.insert(V::Int(c as i64), V::None));
                    }
                }
                dict(d)
            }
            "functools.partial" => {
                let f = arg!(0);
                a.remove(0);
                match &f {
                    V::Fn(g) if matches!(**g, FnV::Partial(..)) => {
                        let FnV::Partial(g, x, k) = &**g else { unreachable!() };
                        let mut v = x.clone();
                        v.extend(a);
                        let mut k: Kw = k.iter().filter(|k| !kw.iter().any(|w| w.0 == k.0)).cloned().collect();
                        k.extend(kw);
                        fv(FnV::Partial(g.clone(), v, k))
                    }
                    V::Fn(_) | V::Obj(_) => fv(FnV::Partial(f, a, kw)),
                    _ => return self.err("TypeError", "the first argument must be callable", sp),
                }
            }
            "functools.wraps" => fv(FnV::Partial(fv(FnV::Builtin("functools._wrap".into())), vec![arg!(0)], vec![])),
            "functools._wrap" | "functools.update_wrapper" => {
                let (f, w) = if b == "functools._wrap" { (arg!(0), arg!(1)) } else { (arg!(1), arg!(0)) };
                for n in ["__name__", "__qualname__", "__doc__", "__module__"] {
                    if let Some(v) = self.attr_opt(&f, n, sp)? {
                        self.set_attr(&w, n, v, sp)?;
                    }
                }
                if let V::Fn(p) = &f {
                    if let Some((_, x)) = self.fattrs.get(&(Rc::as_ptr(p) as usize)).cloned() {
                        for (n, v) in x {
                            self.set_attr(&w, &n, v, sp)?;
                        }
                    }
                }
                self.set_attr(&w, "__wrapped__", f, sp)?;
                w
            }
            "cast" => arg!(1),
            "NewType" => {
                let t = arg!(1);
                let _ = t;
                fv(FnV::Partial(type_v("functools._same"), vec![], vec![]))
            }
            "functools._same" => arg!(0),
            "TypeVar" | "ParamSpec" => type_v("Any"),
            "get_type_hints" => self.attr(&arg!(0), "__annotations__", sp)?,
            "dataclasses.fields" => {
                let c = self.data_class(&arg!(0), "must be called with a dataclass type or instance", sp)?;
                let mut out = vec![];
                for f in self.cs.v[c as usize].init_fields.clone() {
                    let i = self.field_info(c, &f.name);
                    let mut d = vec![("name", s(&*f.name)), ("type", f.ann.as_ref().map_or(V::None, |a| self.ann_value(a)))];
                    d.push(("default", i.default.unwrap_or_else(|| type_v("MISSING"))));
                    d.push(("default_factory", i.factory.unwrap_or_else(|| type_v("MISSING"))));
                    d.extend([("init", V::Bool(i.init)), ("repr", V::Bool(i.repr)), ("compare", V::Bool(i.compare)), ("kw_only", V::Bool(i.kw_only))]);
                    out.push(fv(FnV::Bag("Field", d.into_iter().map(|(k, v)| (k.into(), v)).collect())));
                }
                tuple(out)
            }
            "dataclasses.asdict" | "dataclasses.astuple" => {
                let v = arg!(0);
                let what = if b.ends_with("asdict") { "asdict() should be called on dataclass instances" } else { "astuple() should be called on dataclass instances" };
                if !matches!(&v, V::Obj(o) if self.cs.v[o.class as usize].dataclass) {
                    return self.err("TypeError", what, sp);
                }
                self.unpack_data(&v, b.ends_with("asdict"), kwarg("dict_factory"), sp)?
            }
            "dataclasses.replace" => {
                let v = arg!(0);
                let c = self.data_class(&v, "should be called on dataclass instances", sp)?;
                let mut kw = kw;
                for f in self.cs.v[c as usize].init_fields.clone() {
                    if self.field_info(c, &f.name).init && !kw.iter().any(|k| k.0 == f.name) {
                        kw.push((f.name.clone(), self.attr(&v, &f.name, sp)?));
                    }
                }
                self.construct(c, vec![], kw, sp)?
            }
            "dataclasses.is_dataclass" => V::Bool(match arg!(0) {
                V::Obj(o) => self.cs.v[o.class as usize].dataclass,
                V::Fn(f) => matches!(*f, FnV::Class(c) if self.cs.v[c as usize].dataclass),
                _ => false,
            }),
            "json.load" => {
                let t = self.method(&arg!(0), "read", vec![], vec![], sp)?;
                self.builtin("json.loads", vec![t], vec![], sp)?
            }
            "json.dump" => {
                let t = self.builtin("json.dumps", vec![arg!(0)], kw, sp)?;
                self.method(&arg!(1), "write", vec![t], vec![], sp)?;
                V::None
            }
            "io.StringIO" => {
                let t = match a.first().cloned().or(kwarg("initial_value")) {
                    None | Some(V::None) => String::new(),
                    Some(v) => self.str(&v, sp)?,
                };
                file("<string>", b'+', t)
            }
            "io.BytesIO" => {
                let v = if argc == 0 { vec![] } else { self.to_bytes(&arg!(0), sp)? };
                file("<bytes>", b'P', v.iter().map(|b| *b as char).collect())
            }
            "sys.getsizeof" => V::Int(self.size(&arg!(0))),
            "sys.intern" => arg!(0),
            "sys.getrefcount" => V::Int(2),
            "sys._redirect" => {
                let i = matches!(&arg!(0), V::Str(t) if &*t.s == "stderr") as usize;
                let new = match arg!(1) {
                    V::None => None,
                    v => Some(v),
                };
                std::mem::replace(&mut self.redirect[i], new).unwrap_or(V::None)
            }
            "sys.getrecursionlimit" => V::Int(1000),
            "sys.exc_info" => match self.handling.last().cloned() {
                Some(e) => tuple(vec![self.class_of(&e), e, V::None]),
                None => tuple(vec![V::None; 3]),
            },
            "traceback.format_exc" | "traceback.print_exc" => {
                let t = match self.handling.last().cloned() {
                    Some(e) => {
                        let (n, m) = (self.type_name(&e), self.str(&e, sp)?);
                        format!("Traceback (most recent call last):\n{n}{}{m}\n", if m.is_empty() { "" } else { ": " })
                    }
                    None => "NoneType: None\n".into(),
                };
                if b.ends_with("print_exc") {
                    self.complain(&t);
                    V::None
                } else {
                    s(t)
                }
            }
            "string.capwords" => {
                let t = sarg!(0);
                match kwarg("sep").or_else(|| a.get(1).cloned()) {
                    Some(V::Str(d)) => s(t.split(&*d.s).map(capitalize).collect::<Vec<_>>().join(&d.s)),
                    _ => s(split_ws(&t, -1).into_iter().map(capitalize).collect::<Vec<_>>().join(" ")),
                }
            }
            "gc.collect" => V::Int(0),
            _ if b.starts_with("os.") => return self.os(&b[3..], a, kw, sp),
            _ => return self.native_lib(b, a, kw, sp),
        })
    }
    fn instance(&mut self, v: &V, sp: Span) -> R<V> {
        match v {
            V::Fn(f) if matches!(**f, FnV::Class(_)) => self.call(v, vec![], vec![], sp),
            v => Ok(v.clone()),
        }
    }
    fn data_class(&mut self, v: &V, m: &str, sp: Span) -> R<u32> {
        let c = match v {
            V::Obj(o) => Some(o.class),
            V::Fn(f) => match **f {
                FnV::Class(c) => Some(c),
                _ => None,
            },
            _ => None,
        };
        match c.filter(|c| self.cs.v[*c as usize].dataclass) {
            Some(c) => Ok(c),
            None => self.err("TypeError", m, sp),
        }
    }
    fn unpack_data(&mut self, v: &V, named: bool, make: Option<V>, sp: Span) -> R<V> {
        Ok(match v {
            V::Obj(o) if self.cs.v[o.class as usize].dataclass => {
                let mut out = vec![];
                for f in self.cs.v[o.class as usize].init_fields.clone() {
                    if self.field_info(o.class, &f.name).init_var {
                        continue;
                    }
                    let x = self.attr(v, &f.name, sp)?;
                    let x = self.unpack_data(&x, named, make.clone(), sp)?;
                    out.push((s(&*f.name), x));
                }
                match make {
                    Some(m) if named => {
                        let v = list(out.into_iter().map(|(k, v)| tuple(vec![k, v])).collect::<Vec<_>>());
                        self.call(&m, vec![v], vec![], sp)?
                    }
                    _ if named => {
                        let mut d = Dict::default();
                        out.into_iter().for_each(|(k, v)| d.insert(k, v));
                        dict(d)
                    }
                    _ => tuple(out.into_iter().map(|x| x.1).collect()),
                }
            }
            V::List(l) if !l.deque => {
                let mut out = vec![];
                for x in self.iter(v, sp)? {
                    out.push(self.unpack_data(&x, named, make.clone(), sp)?);
                }
                list(out)
            }
            V::Tuple(t) => {
                let mut out = vec![];
                for x in t.iter() {
                    out.push(self.unpack_data(x, named, make.clone(), sp)?);
                }
                tuple(out)
            }
            V::Dict(d) => {
                let es: Vec<(V, V)> = d.d.borrow().iter().cloned().collect();
                let mut n = Dict::default();
                for (k, x) in es {
                    let k = self.unpack_data(&k, named, make.clone(), sp)?;
                    let x = self.unpack_data(&x, named, make.clone(), sp)?;
                    n.insert(k, x);
                }
                V::Dict(Rc::new(DictO { d: RefCell::new(n), kind: d.kind, factory: d.factory.clone() }))
            }
            _ => self.copy(v, true)?,
        })
    }
    fn is_subclass(&mut self, c: &V, t: &V, sp: Span) -> R<bool> {
        if let V::Tuple(ts) = t {
            for t in ts.iter() {
                if self.is_subclass(c, t, sp)? {
                    return Ok(true);
                }
            }
            return Ok(false);
        }
        let (V::Fn(c), V::Fn(t)) = (c, t) else { return self.err("TypeError", "issubclass() arg 1 must be a class", sp) };
        Ok(match (&**c, &**t) {
            (FnV::Class(c), FnV::Class(t)) => self.cs.is_sub(*c, *t),
            (FnV::Class(c), FnV::Builtin(t)) => {
                let t = t.rsplit('.').next().unwrap();
                let ci = &self.cs.v[*c as usize];
                t == "object"
                    || ci.mixin == Some(t)
                    || ci.named_tuple && t == "tuple"
                    || ci.is_enum && t == "Enum"
                    || ci.mro.iter().any(|k| self.cs.v[*k as usize].decl.as_ref().is_some_and(|d| d.bases.iter().any(|b| dec_name(b) == t)))
            }
            (FnV::Builtin(c), FnV::Builtin(t)) => c == t || &**t == "object" || matches!((&**c, &**t), ("bool", "int") | ("collections.Counter" | "collections.defaultdict" | "collections.OrderedDict", "dict")),
            _ => false,
        })
    }
    fn size(&self, v: &V) -> i64 {
        match v {
            V::None => 16,
            V::Int(0) | V::Float(_) => 24,
            V::Int(i) => 24 + 4 * ((64 - i.unsigned_abs().leading_zeros() as i64) + 29) / 30,
            V::Str(t) => 41 + t.s.len() as i64,
            V::List(l) => 56 + 8 * l.v.borrow().len() as i64,
            V::Tuple(t) => 40 + 8 * t.len() as i64,
            V::Dict(d) => 64 + 104 * (d.d.borrow().len() as i64 / 5 + (d.d.borrow().len() > 0) as i64),
            V::Set(_) => 216,
            V::Bytes(b) => 33 + b.b.borrow().len() as i64,
            _ => 48,
        }
    }

    fn operator(&mut self, n: &str, mut a: Vec<V>, kw: Kw, sp: Span) -> R<V> {
        use Op::*;
        let two = |me: &mut Self| match &a[..] {
            [x, y] => Ok((x.clone(), y.clone())),
            _ => me.err("TypeError", format!("{n} expected 2 arguments, got {}", a.len()), sp),
        };
        let op = match n.trim_matches('_') {
            "add" | "concat" => Some(Add),
            "sub" => Some(Sub),
            "mul" => Some(Mul),
            "truediv" => Some(Div),
            "floordiv" => Some(FloorDiv),
            "mod" => Some(Mod),
            "pow" => Some(Pow),
            "and" => Some(BitAnd),
            "or" => Some(BitOr),
            "xor" => Some(BitXor),
            "lshift" => Some(Shl),
            "rshift" => Some(Shr),
            "matmul" => Some(MatMul),
            "iadd" => Some(Add),
            "imul" => Some(Mul),
            _ => None,
        };
        if let Some(op) = op {
            let (x, y) = two(self)?;
            return self.bin(op, &x, &y, sp);
        }
        let c = match n {
            "eq" => Some(CmpOp::Eq),
            "ne" => Some(CmpOp::Ne),
            "lt" => Some(CmpOp::Lt),
            "le" => Some(CmpOp::Le),
            "gt" => Some(CmpOp::Gt),
            "ge" => Some(CmpOp::Ge),
            "is_" => Some(CmpOp::Is),
            "is_not" => Some(CmpOp::IsNot),
            _ => None,
        };
        if let Some(c) = c {
            let (x, y) = two(self)?;
            return self.cmp(c, &x, &y, sp).map(V::Bool);
        }
        Ok(match n {
            "itemgetter" => fv(FnV::Getter(false, a)),
            "attrgetter" => fv(FnV::Getter(true, a)),
            "methodcaller" => {
                let m = a.remove(0);
                let mut v = vec![m];
                v.append(&mut a);
                fv(FnV::Partial(type_v("operator._call"), v, kw))
            }
            "_call" => {
                let o = a.pop().unwrap();
                let V::Str(m) = a.remove(0) else { return self.err("TypeError", "method name must be a string", sp) };
                return self.method(&o, &m.s, a, kw, sp);
            }
            "contains" => {
                let (x, y) = two(self)?;
                V::Bool(self.contains(&x, &y, sp)?)
            }
            "getitem" => {
                let (x, y) = two(self)?;
                return self.get_item(&x, &y, sp);
            }
            "setitem" if a.len() == 3 => {
                self.set_item(&a[0].clone(), a[1].clone(), a[2].clone(), sp)?;
                V::None
            }
            "neg" => return self.un(UnOp::Neg, a.remove(0), sp),
            "pos" => return self.un(UnOp::Pos, a.remove(0), sp),
            "inv" | "invert" => return self.un(UnOp::Inv, a.remove(0), sp),
            "not_" => V::Bool(!self.truthy(&a[0].clone(), sp)?),
            "truth" => V::Bool(self.truthy(&a[0].clone(), sp)?),
            "abs" => return self.builtin("abs", a, kw, sp),
            "index" => V::Int(self.int(&a[0].clone(), sp)?),
            "countOf" => return self.method(&a[0].clone(), "count", vec![a[1].clone()], vec![], sp),
            "indexOf" => return self.method(&a[0].clone(), "index", vec![a[1].clone()], vec![], sp),
            _ => return self.err("AttributeError", format!("module 'operator' has no attribute '{n}'"), sp),
        })
    }

    fn more_math(&mut self, n: &str, a: Vec<V>, sp: Span) -> R<V> {
        if matches!(n, "fsum" | "sumprod") {
            let mut v = self.iter(&a[0].clone(), sp)?;
            if n == "sumprod" {
                let w = self.iter(&a[1].clone(), sp)?;
                if v.len() != w.len() {
                    return self.err("ValueError", "Inputs are not the same length", sp);
                }
                let real = |v: &V| match v {
                    V::Float(f) => Some(*f),
                    V::Int(i) if i.unsigned_abs() < 1 << 53 => Some(*i as f64),
                    _ => None,
                };
                if v.iter().chain(&w).any(|v| matches!(v, V::Float(_))) && v.iter().chain(&w).all(|v| real(v).is_some()) {
                    let mut parts = vec![];
                    for (x, y) in v.iter().zip(&w) {
                        let (a, b) = crate::num::two_mul(real(x).unwrap(), real(y).unwrap());
                        parts.push(a);
                        if b.is_finite() {
                            parts.push(b);
                        }
                    }
                    return Ok(V::Float(fsum(&parts)));
                }
                let mut acc = V::Int(0);
                for (x, y) in v.iter().zip(&w) {
                    let p = self.bin(Op::Mul, x, y, sp)?;
                    acc = self.bin(Op::Add, &acc, &p, sp)?;
                }
                return Ok(acc);
            }
            let mut x = vec![];
            for v in v.drain(..) {
                x.push(self.num(&v, sp)?);
            }
            return Ok(V::Float(fsum(&x)));
        }
        let a = if n == "_norm" { self.iter(&a[0].clone(), sp)? } else { a };
        let mut x = vec![];
        for v in &a {
            x.push(self.num(v, sp)?);
        }
        let Some(&p) = x.first() else { return Ok(V::Float(0.0)) };
        let q = x.get(1).copied().unwrap_or(0.0);
        let dom = |me: &mut Self| me.err("ValueError", "math domain error", sp);
        Ok(V::Float(match n {
            "hypot" | "_norm" => crate::num::norm(&x),
            "expm1" => p.exp_m1(),
            "log1p" if p <= -1.0 => return dom(self),
            "log1p" => p.ln_1p(),
            "cbrt" => p.cbrt(),
            "exp2" => p.exp2(),
            "asinh" => cm::asinh(p),
            "acosh" if p < 1.0 => return dom(self),
            "acosh" => cm::acosh(p),
            "atanh" if p.abs() >= 1.0 => return dom(self),
            "atanh" => cm::atanh(p),
            "gamma" if p <= 0.0 && p.fract() == 0.0 => return dom(self),
            "gamma" => {
                if p.fract() == 0.0 && p <= 23.0 {
                    (2..p as i64).fold(1.0, |a, i| a * i as f64)
                } else {
                    gamma(p)
                }
            }
            "lgamma" => lgamma(p),
            "erf" => cm::erf(p),
            "erfc" => cm::erfc(p),
            "remainder" => libm::remainder(p, q),
            "nextafter" => libm::nextafter(p, q),
            "ulp" => {
                let p = p.abs();
                libm::nextafter(p, f64::INFINITY) - p
            }
            "fma" => p.mul_add(q, x[2]),
            "ldexp" => {
                let r = libm::ldexp(p, q as i32);
                if r.is_infinite() && p.is_finite() {
                    return self.err("OverflowError", "math range error", sp);
                }
                r
            }
            "modf" => return Ok(tuple(vec![V::Float(if p.is_infinite() { 0.0f64.copysign(p) } else { p.fract() }), V::Float(p.trunc())])),
            "frexp" => {
                let (m, e) = libm::frexp(p);
                return Ok(tuple(vec![V::Float(m), V::Int(e as i64)]));
            }
            _ => return self.err("AttributeError", format!("module 'math' has no attribute '{n}'"), sp),
        }))
    }

    fn os(&mut self, n: &str, a: Vec<V>, kw: Kw, sp: Span) -> R<V> {
        let mut t = vec![];
        for x in &a {
            t.push(match x {
                V::None => String::new(),
                x => self.str(x, sp)?,
            });
        }
        let p = t.first().cloned().unwrap_or_default();
        let base = |p: &str| p.rsplit('/').next().unwrap_or("").to_string();
        Ok(match n {
            "path.join" => {
                let mut o = p;
                for x in &t[1..] {
                    if x.starts_with('/') {
                        o = x.clone();
                    } else {
                        if !o.is_empty() && !o.ends_with('/') {
                            o.push('/')
                        }
                        o.push_str(x);
                    }
                }
                s(o)
            }
            "path.basename" => s(base(&p)),
            "path.dirname" => {
                let d = &p[..p.len() - base(&p).len()];
                s(if d.chars().all(|c| c == '/') { d } else { d.trim_end_matches('/') })
            }
            "path.split" => {
                let b = base(&p);
                let d = &p[..p.len() - b.len()];
                tuple(vec![s(if d.chars().all(|c| c == '/') { d } else { d.trim_end_matches('/') }), s(b)])
            }
            "path.splitext" => {
                let b = base(&p);
                let i = b.rfind('.').filter(|i| !b[..*i].chars().all(|c| c == '.')).map_or(p.len(), |i| p.len() - b.len() + i);
                tuple(vec![s(&p[..i]), s(&p[i..])])
            }
            "path.isabs" => V::Bool(p.starts_with('/')),
            "path.normpath" | "path.abspath" => {
                let p = if n == "path.abspath" && !p.starts_with('/') {
                    let c = self.os("getcwd", vec![], vec![], sp)?;
                    format!("{}/{p}", self.str(&c, sp)?)
                } else {
                    p
                };
                let mut o: Vec<&str> = vec![];
                for x in p.split('/') {
                    match x {
                        "" | "." => {}
                        ".." if o.last().is_some_and(|x| *x != "..") => {
                            o.pop();
                        }
                        ".." if p.starts_with('/') => {}
                        x => o.push(x),
                    }
                }
                let j = o.join("/");
                s(if p.starts_with('/') { format!("/{j}") } else if j.is_empty() { ".".into() } else { j })
            }
            "getcwd" => match host::with(|h| h.file_op("cwd", "", "")) {
                Ok(v) => s(v),
                Err(e) => return self.host_err(e, sp),
            },
            "path.isfile" | "path.isdir" | "path.getsize" | "path.getmtime" | "listdir" | "remove" | "unlink" | "mkdir" | "makedirs" | "rmdir" | "rename" | "replace" => {
                let exist_ok = matches!(kw.iter().find(|k| &*k.0 == "exist_ok"), Some((_, V::Bool(true))));
                let q = if exist_ok { "ok".into() } else { t.get(1).cloned().unwrap_or_default() };
                let r = match host::with(|h| h.file_op(n.trim_start_matches("path."), if n == "listdir" && p.is_empty() { "." } else { &p }, &q)) {
                    Ok(r) => r,
                    Err(e) => return self.host_err(e, sp),
                };
                match n {
                    "path.isfile" | "path.isdir" => V::Bool(!r.is_empty()),
                    "path.getsize" => V::Int(r.parse().unwrap_or(0)),
                    "path.getmtime" => V::Float(r.parse().unwrap_or(0.0)),
                    "listdir" => list(r.split('\0').filter(|x| !x.is_empty()).map(s).collect::<Vec<_>>()),
                    _ => V::None,
                }
            }
            "getpid" => V::Int(host::with(|h| h.pid())),
            "cpu_count" => V::Int(std::thread::available_parallelism().map_or(1, |n| n.get()) as i64),
            "path.expanduser" => {
                let home = if host::with(|h| h.allow_env || h.allow_read) { std::env::var("HOME").unwrap_or_default() } else { String::new() };
                s(match p.strip_prefix('~') {
                    Some(r) if !home.is_empty() && (r.is_empty() || r.starts_with('/')) => format!("{home}{r}"),
                    _ => p,
                })
            }
            "path.realpath" => return self.os("path.abspath", a, kw, sp),
            "path.relpath" => {
                let from = a.get(1).cloned().unwrap_or_else(|| s("."));
                let x = self.os("path.abspath", vec![a[0].clone()], vec![], sp)?;
                let y = self.os("path.abspath", vec![from], vec![], sp)?;
                let (x, y) = (self.str(&x, sp)?, self.str(&y, sp)?);
                let x: Vec<&str> = x.split('/').filter(|p| !p.is_empty()).collect();
                let y: Vec<&str> = y.split('/').filter(|p| !p.is_empty()).collect();
                let k = x.iter().zip(&y).take_while(|(a, b)| a == b).count();
                let o: Vec<&str> = std::iter::repeat_n("..", y.len() - k).chain(x[k..].iter().copied()).collect();
                s(if o.is_empty() { ".".into() } else { o.join("/") })
            }
            "path.commonprefix" | "path.commonpath" => {
                let mut v = vec![];
                for x in self.iter(&a[0].clone(), sp)? {
                    v.push(self.str(&x, sp)?);
                }
                let (Some(lo), Some(hi)) = (v.iter().min(), v.iter().max()) else {
                    return if n == "path.commonprefix" { Ok(s("")) } else { self.err("ValueError", "commonpath() arg is an empty sequence", sp) };
                };
                if n == "path.commonprefix" {
                    s(lo.chars().zip(hi.chars()).take_while(|(a, b)| a == b).map(|x| x.0).collect::<String>())
                } else {
                    let parts: Vec<Vec<&str>> = v.iter().map(|p| p.split('/').filter(|p| !p.is_empty() && *p != ".").collect()).collect();
                    let k = (0..parts[0].len()).take_while(|i| parts.iter().all(|p| p.get(*i) == Some(&parts[0][*i]))).count();
                    s(format!("{}{}", if lo.starts_with('/') { "/" } else { "" }, parts[0][..k].join("/")))
                }
            }
            _ => return self.err("AttributeError", format!("module 'os' has no attribute '{n}'"), sp),
        })
    }

    pub fn memo_method(&mut self, r: &V, n: &str, a: Vec<V>, kw: Kw, sp: Span) -> R<V> {
        let V::Fn(f) = r else { return Ok(V::None) };
        let info = |h: i64, m: i64, max: Option<usize>, n: usize| {
            fv(FnV::Bag("CacheInfo", vec![("hits".into(), V::Int(h)), ("misses".into(), V::Int(m)), ("maxsize".into(), max.map_or(V::None, |m| V::Int(m as i64))), ("currsize".into(), V::Int(n as i64))]))
        };
        Ok(match (&**f, n) {
            (FnV::Memo(g, d, c, max), _) => match n {
                "cache_clear" => {
                    d.borrow_mut().clear();
                    c.set([0; 2]);
                    V::None
                }
                "cache_info" => info(c.get()[0], c.get()[1], *max, d.borrow().len()),
                _ => return self.call(g, a, kw, sp),
            },
            (FnV::User { f, free, .. }, _) if self.is_memo(f) => match n {
                "cache_clear" => {
                    self.memo_clear(f.id);
                    V::None
                }
                "cache_info" => {
                    let (h, m, len) = self.memo_stats(f.id);
                    let d = f.decorators.iter().find(|d| matches!(dec_name(d), "cache" | "lru_cache")).unwrap();
                    let max = self.memo_size(d, &mut crate::interp::Frame { l: vec![], free: free.clone(), f: f.clone() })?;
                    info(h, m, max, len)
                }
                _ => {
                    let defs = self.nothing.clone();
                    return self.call_with(f, free, &defs, a, kw, sp);
                }
            },
            _ => {
                let f = self.attr(r, n, sp)?;
                return self.call(&f, a, kw, sp);
            }
        })
    }

    // ---------------------------------------------- methods of built-in types

    pub fn more_methods(&mut self, r: &V, n: &str, mut a: Vec<V>, kw: Kw, sp: Span) -> R<V> {
        let argc = a.len();
        let kwarg = |n: &str| kw.iter().find(|k| &*k.0 == n).map(|k| k.1.clone());
        if n.starts_with("__") {
            if let Some(v) = self.dunder_method(r, n, &a, sp)? {
                return Ok(v);
            }
        }
        macro_rules! arg {
            ($i:expr) => {
                match a.get($i) {
                    Some(v) => v.clone(),
                    None => return self.err("TypeError", format!("{n}() is missing an argument"), sp),
                }
            };
        }
        match r {
            V::Str(t) => match n {
                "encode" => {
                    let e = match a.first().cloned().or(kwarg("encoding")) {
                        Some(e) => self.str(&e, sp)?,
                        None => "utf-8".into(),
                    };
                    let how = match a.get(1).cloned().or(kwarg("errors")) {
                        Some(e) => self.str(&e, sp)?,
                        None => "strict".into(),
                    };
                    return self.encode(&t.s, &e, &how, sp).map(bytes);
                }
                "translate" => {
                    let m = arg!(0);
                    let mut o = String::new();
                    for c in t.s.chars() {
                        let k = V::Int(c as i64);
                        let x = match &m {
                            V::Dict(d) => d.d.borrow().get(&k).cloned(),
                            m => Some(self.get_item(m, &k, sp)?),
                        };
                        match x {
                            None => o.push(c),
                            Some(V::None) => {}
                            Some(V::Int(i)) => o.push(char::from_u32(i as u32).unwrap_or('\u{fffd}')),
                            Some(v) => o.push_str(&self.str(&v, sp)?),
                        }
                    }
                    return Ok(s(o));
                }
                "maketrans" => return self.more("str.maketrans", a, kw, sp),
                _ => {}
            },
            V::Int(_) | V::Big(_) => match n {
                "bit_length" => return Ok(V::Int(to_big(r).bits() as i64)),
                "bit_count" => return Ok(V::Int(to_big(r).magnitude().count_ones() as i64)),
                "conjugate" => return Ok(r.clone()),
                "is_integer" => return Ok(V::Bool(true)),
                "as_integer_ratio" => return Ok(tuple(vec![r.clone(), V::Int(1)])),
                "from_bytes" => return self.more("int.from_bytes", a, kw, sp),
                "to_bytes" => {
                    let len = match a.first().cloned().or(kwarg("length")) {
                        Some(l) => self.int(&l, sp)?.max(0) as usize,
                        None => 1,
                    };
                    let little = match a.get(1).cloned().or(kwarg("byteorder")) {
                        Some(o) => self.str(&o, sp)? == "little",
                        None => false,
                    };
                    let signed = matches!(kwarg("signed"), Some(V::Bool(true)));
                    let v = to_big(r);
                    if v.is_negative() && !signed {
                        return self.err("OverflowError", "can't convert negative int to unsigned", sp);
                    }
                    let mut b = if signed { v.to_signed_bytes_le() } else { v.magnitude().to_bytes_le() };
                    while b.len() > 1 && *b.last().unwrap() == 0 && !signed {
                        b.pop();
                    }
                    if v.is_zero() {
                        b.clear();
                    }
                    if b.len() > len {
                        return self.err("OverflowError", "int too big to convert", sp);
                    }
                    b.resize(len, if v.is_negative() { 255 } else { 0 });
                    if !little {
                        b.reverse();
                    }
                    return Ok(bytes(b));
                }
                _ => {}
            },
            V::Float(f) => match n {
                "is_integer" => return Ok(V::Bool(f.fract() == 0.0 && f.is_finite())),
                "conjugate" => return Ok(r.clone()),
                "as_integer_ratio" => {
                    if !f.is_finite() {
                        let k = if f.is_nan() { ("ValueError", "cannot convert NaN to integer ratio") } else { ("OverflowError", "cannot convert Infinity to integer ratio") };
                        return self.err(k.0, k.1, sp);
                    }
                    let (mut m, mut e) = libm::frexp(*f);
                    while m.fract() != 0.0 {
                        m *= 2.0;
                        e -= 1;
                    }
                    let (mut p, mut q) = (to_big(&f_to_int(m)), BigInt::one());
                    if e > 0 {
                        p <<= e as u64
                    } else {
                        q <<= (-e) as u64
                    }
                    return Ok(tuple(vec![big(p), big(q)]));
                }
                "hex" => return Ok(s(float_hex(*f))),
                _ => {}
            },
            V::Dict(d) => match n {
                "fromkeys" => return self.more("dict.fromkeys", a, kw, sp),
                "__missing__" => return self.key_error(&arg!(0), sp),
                _ => {
                    let _ = d;
                }
            },
            V::Range(r) => match n {
                "index" | "count" => {
                    let (st, step, len) = &**r;
                    let i = match arg!(0) {
                        V::Int(x) if (x - st) % step == 0 && (0..*len).contains(&((x - st) / step)) => Some((x - st) / step),
                        _ => None,
                    };
                    return match i {
                        _ if n == "count" => Ok(V::Int(i.is_some() as i64)),
                        Some(i) => Ok(V::Int(i)),
                        None => {
                            let x = self.repr(&a[0].clone(), sp)?;
                            self.err("ValueError", format!("{x} is not in range"), sp)
                        }
                    };
                }
                _ => {}
            },
            V::View(_, 0 | 2) if n == "isdisjoint" => {
                let x = self.builtin("set", vec![r.clone()], vec![], sp)?;
                return self.method(&x, n, a, kw, sp);
            }
            V::Slice(p) if n == "indices" => {
                let len = self.int(&arg!(0), sp)?;
                let (st, step, c) = self.slice_of(p, len as usize, sp)?;
                let end = if c == 0 { st } else { st + c * step };
                return Ok(tuple(vec![V::Int(st), V::Int(end.max(-1)), V::Int(step)]));
            }
            V::Iter(o) => match n {
                "send" if o.name == "generator" => {
                    return match self.send(r, Ok(arg!(0)), sp)? {
                        Some(v) => Ok(v),
                        None => self.stop_iteration(r, sp),
                    }
                }
                "throw" if o.name == "generator" => {
                    let e = if argc > 1 && !matches!(a[1], V::None) { a.remove(1) } else { arg!(0) };
                    let e = self.throw(e, false, sp);
                    return match self.send(r, Err(e), sp)? {
                        Some(v) => Ok(v),
                        None => self.stop_iteration(r, sp),
                    };
                }
                "close" if o.name == "generator" => {
                    let k = std::mem::replace(&mut *o.k.borrow_mut(), It::Done);
                    if let It::Gen(mut g) = k {
                        self.close(&mut g)?;
                    }
                    return Ok(V::None);
                }
                _ => {}
            },
            V::Bytes(b) => {
                if let Some(v) = self.bytes_method(r, b, n, &mut a, &kw, sp)? {
                    return Ok(v);
                }
            }
            V::File(f) => {
                if let Some(v) = self.file_method(r, f, n, &a, sp)? {
                    return Ok(v);
                }
            }
            _ => {}
        }
        if let Some(v) = self.value_attr(r, n) {
            return self.call(&v, a, kw, sp);
        }
        let t = self.type_name(r);
        self.err("AttributeError", format!("'{t}' object has no attribute '{n}'"), sp)
    }
    fn stop_iteration(&mut self, r: &V, sp: Span) -> R<V> {
        let v = if let V::Iter(o) = r { std::mem::replace(&mut *o.ret.borrow_mut(), V::None) } else { V::None };
        let o = obj(self.cs.exc("StopIteration"), vec![tuple(if let V::None = v { vec![] } else { vec![v] })]);
        Err(self.raise(o, sp, false))
    }

    /// `(5).__add__(3)` and the like: the operator, called by name.
    fn dunder_method(&mut self, r: &V, n: &str, a: &[V], sp: Span) -> R<Option<V>> {
        if !self.knows(r, n) && !matches!(n, "__exit__" | "__enter__") {
            return Ok(None);
        }
        let x = a.first().cloned().unwrap_or(V::None);
        let bin = [
            ("add", Op::Add), ("sub", Op::Sub), ("mul", Op::Mul), ("truediv", Op::Div), ("floordiv", Op::FloorDiv), ("mod", Op::Mod), ("pow", Op::Pow), ("and", Op::BitAnd),
            ("or", Op::BitOr), ("xor", Op::BitXor),
        ];
        let core = &n[2..n.len() - 2];
        if let Some((_, op)) = bin.iter().find(|b| b.0 == core) {
            return self.bin(*op, r, &x, sp).map(Some);
        }
        if let Some((_, op)) = bin.iter().find(|b| core.strip_prefix('r') == Some(b.0)) {
            return self.bin(*op, &x, r, sp).map(Some);
        }
        let cmp = [("eq", CmpOp::Eq), ("ne", CmpOp::Ne), ("lt", CmpOp::Lt), ("le", CmpOp::Le), ("gt", CmpOp::Gt), ("ge", CmpOp::Ge)];
        if let Some((_, op)) = cmp.iter().find(|b| b.0 == core) {
            return self.cmp(*op, r, &x, sp).map(|b| Some(V::Bool(b)));
        }
        Ok(Some(match n {
            "__len__" => self.builtin("len", vec![r.clone()], vec![], sp)?,
            "__iter__" => self.iterator(r, sp)?,
            "__next__" => self.builtin("next", vec![r.clone()], vec![], sp)?,
            "__reversed__" => self.builtin("reversed", vec![r.clone()], vec![], sp)?,
            "__contains__" => V::Bool(self.contains(r, &x, sp)?),
            "__getitem__" => self.get_item(r, &x, sp)?,
            "__setitem__" => {
                self.set_item(r, x, a[1].clone(), sp)?;
                V::None
            }
            "__delitem__" => {
                if let V::Dict(d) = r {
                    if d.d.borrow_mut().remove(&x).is_none() {
                        return self.key_error(&x, sp);
                    }
                } else {
                    self.method(r, "pop", vec![x], vec![], sp)?;
                }
                V::None
            }
            "__str__" => s(self.str(r, sp)?),
            "__repr__" => s(self.repr(r, sp)?),
            "__hash__" => self.builtin("hash", vec![r.clone()], vec![], sp)?,
            "__format__" => {
                let f = self.str(&x, sp)?;
                s(self.format(r, &f, sp)?)
            }
            "__bool__" => V::Bool(self.truthy(r, sp)?),
            "__int__" | "__trunc__" | "__index__" => self.builtin("int", vec![r.clone()], vec![], sp)?,
            "__float__" => self.builtin("float", vec![r.clone()], vec![], sp)?,
            "__abs__" => self.builtin("abs", vec![r.clone()], vec![], sp)?,
            "__neg__" => self.un(UnOp::Neg, r.clone(), sp)?,
            "__pos__" => r.clone(),
            "__round__" => {
                let mut v = vec![r.clone()];
                v.extend(a.iter().cloned());
                self.builtin("round", v, vec![], sp)?
            }
            "__floor__" => self.builtin("math.floor", vec![r.clone()], vec![], sp)?,
            "__ceil__" => self.builtin("math.ceil", vec![r.clone()], vec![], sp)?,
            "__divmod__" => self.builtin("divmod", vec![r.clone(), x], vec![], sp)?,
            "__sizeof__" => V::Int(self.size(r)),
            "__dir__" => self.builtin("dir", vec![r.clone()], vec![], sp)?,
            "__init__" => V::None,
            "__call__" => return self.call(r, a.to_vec(), vec![], sp).map(Some),
            "__enter__" => r.clone(),
            "__exit__" => {
                self.method(r, "close", vec![], vec![], sp)?;
                V::None
            }
            _ => return Ok(None),
        }))
    }

    fn bytes_method(&mut self, r: &V, b: &Rc<BytesO>, n: &str, a: &mut Vec<V>, kw: &[(Rc<str>, V)], sp: Span) -> R<Option<V>> {
        let make = |v: Vec<u8>| V::Bytes(Rc::new(BytesO { b: RefCell::new(v), array: b.array }));
        let kwarg = |n: &str| kw.iter().find(|k| &*k.0 == n).map(|k| k.1.clone());
        if b.array {
            match n {
                "append" => {
                    let x = self.byte(&a[0].clone(), sp)?;
                    b.b.borrow_mut().push(x);
                    return Ok(Some(V::None));
                }
                "extend" => {
                    let x = self.to_bytes(&a[0].clone(), sp)?;
                    b.b.borrow_mut().extend(x);
                    return Ok(Some(V::None));
                }
                "clear" => {
                    b.b.borrow_mut().clear();
                    return Ok(Some(V::None));
                }
                "reverse" => {
                    b.b.borrow_mut().reverse();
                    return Ok(Some(V::None));
                }
                "copy" => return Ok(Some(make(b.b.borrow().clone()))),
                "insert" | "pop" | "remove" => {
                    let l = list(self.iter(r, sp)?);
                    let v = self.method(&l, n, std::mem::take(a), vec![], sp)?;
                    *b.b.borrow_mut() = self.to_bytes(&l, sp)?;
                    return Ok(Some(v));
                }
                _ => {}
            }
        }
        let v = b.b.borrow().clone();
        Ok(Some(match n {
            "decode" => {
                let e = match a.first().cloned().or(kwarg("encoding")) {
                    Some(e) => self.str(&e, sp)?,
                    None => "utf-8".into(),
                };
                let how = match a.get(1).cloned().or(kwarg("errors")) {
                    Some(e) => self.str(&e, sp)?,
                    None => "strict".into(),
                };
                s(self.decode(&v, &e, &how, sp)?)
            }
            "hex" => {
                let h: Vec<String> = v.iter().map(|b| format!("{b:02x}")).collect();
                let sep = match a.first() {
                    Some(x) => self.str(&x.clone(), sp)?,
                    None => String::new(),
                };
                s(h.join(&sep))
            }
            "fromhex" => return self.more("bytes.fromhex", std::mem::take(a), vec![], sp).map(Some),
            "join" => {
                let mut o = vec![];
                for (i, x) in self.iter(&a[0].clone(), sp)?.iter().enumerate() {
                    if i > 0 {
                        o.extend(&v);
                    }
                    o.extend(self.to_bytes(x, sp)?);
                }
                make(o)
            }
            "translate" => {
                let t = self.to_bytes(&a[0].clone(), sp)?;
                make(v.iter().map(|b| t.get(*b as usize).copied().unwrap_or(*b)).collect())
            }
            _ if self.knows(r, n) => {
                // The rest work as they do on text, one character for each byte.
                let up = |v: &V| match v {
                    V::Bytes(b) => s(b.b.borrow().iter().map(|b| *b as char).collect::<String>()),
                    v => v.clone(),
                };
                let args = a
                    .iter()
                    .map(|v| match v {
                        V::Tuple(t) => tuple(t.iter().map(up).collect()),
                        V::Int(i) if matches!(n, "find" | "count" | "index" | "rfind") && !a.is_empty() && matches!(a[0], V::Int(_)) => s(((*i as u8) as char).to_string()),
                        v => up(v),
                    })
                    .collect();
                let x = self.method(&up(r), n, args, kw.to_vec(), sp)?;
                let down = |v: &V| match v {
                    V::Str(t) => make(t.s.chars().map(|c| c as u32 as u8).collect()),
                    v => v.clone(),
                };
                match &x {
                    V::List(l) => list(l.v.borrow().iter().map(down).collect::<Vec<_>>()),
                    V::Tuple(t) => tuple(t.iter().map(down).collect()),
                    x => down(x),
                }
            }
            _ => return Ok(None),
        }))
    }

    fn file_method(&mut self, r: &V, f: &Rc<FileO>, n: &str, a: &[V], sp: Span) -> R<Option<V>> {
        // Files opened for bytes have a capital mode and hold one character for each byte.
        let bin = f.mode.is_ascii_uppercase();
        let mem = matches!(&*f.path, "<string>" | "<bytes>");
        let give = |t: &str| if bin { bytes(t.chars().map(|c| c as u32 as u8).collect()) } else { s(t) };
        if f.pos.get() == usize::MAX && !matches!(n, "close" | "__exit__") {
            return self.err("ValueError", "I/O operation on closed file.", sp);
        }
        let reads = matches!(f.mode, b'r' | b'R' | b'+' | b'P');
        if matches!(n, "read" | "readline" | "readlines") && !reads {
            return self.lib_err("UnsupportedOperation", "OSError", "not readable", sp);
        }
        Ok(Some(match n {
            "read" => {
                let t = f.text.borrow();
                let rest = &t[f.pos.get().min(t.len())..];
                let k = match a.first() {
                    Some(V::Int(k)) if *k >= 0 => byte_at(rest, *k as usize),
                    _ => rest.len(),
                };
                let v = give(&rest[..k]);
                f.pos.set(f.pos.get() + k);
                v
            }
            "readline" => {
                let t = f.text.borrow();
                let l = t[f.pos.get().min(t.len())..].split_inclusive('\n').next().unwrap_or("");
                f.pos.set(f.pos.get() + l.len());
                give(l)
            }
            "readlines" => list(self.iter(r, sp)?),
            "write" => {
                let t = match (a.first(), bin) {
                    (Some(V::Str(t)), false) => t.s.to_string(),
                    (Some(V::Bytes(b)), true) => b.b.borrow().iter().map(|b| *b as char).collect(),
                    (x, _) => {
                        let t = self.type_name(&x.cloned().unwrap_or(V::None));
                        let m = if bin { format!("a bytes-like object is required, not '{t}'") } else { format!("write() argument must be str, not {t}") };
                        return self.err("TypeError", m, sp);
                    }
                };
                let k = t.chars().count() as i64;
                match &*f.path {
                    "<stdout>" => {
                        if !host::with(|h| h.print(&t)) {
                            return Err(spent());
                        }
                    }
                    "<stderr>" => self.complain(&t),
                    _ if mem => {
                        crate::mem::fits(t.len());
                        let mut x = f.text.borrow_mut();
                        let p = f.pos.get().min(x.len());
                        let e = byte_at(&x[p..], k as usize) + p;
                        x.replace_range(p..e, &t);
                        f.pos.set(p + t.len());
                    }
                    _ if matches!(f.mode, b'+' | b'P') => {
                        let mut x = f.text.borrow_mut();
                        let p = f.pos.get().min(x.len());
                        let e = byte_at(&x[p..], k as usize) + p;
                        x.replace_range(p..e, &t);
                        f.pos.set(p + t.len());
                        let w = if bin { host::with(|h| h.write_bytes(&f.path, &x, false)) } else { host::with(|h| h.write_file(&f.path, &x, false)) };
                        if let Err(e) = w {
                            return self.host_err(e, sp);
                        }
                    }
                    _ => {
                        if reads {
                            return self.lib_err("UnsupportedOperation", "OSError", "not writable", sp);
                        }
                        let w = if bin { host::with(|h| h.write_bytes(&f.path, &t, true)) } else { host::with(|h| h.write_file(&f.path, &t, true)) };
                        if let Err(e) = w {
                            return self.host_err(e, sp);
                        }
                    }
                }
                V::Int(k)
            }
            "writelines" => {
                for x in self.iter(&a[0].clone(), sp)? {
                    self.method(r, "write", vec![x], vec![], sp)?;
                }
                V::None
            }
            "getvalue" if mem => give(&f.text.borrow()),
            "seek" => {
                let k = self.int(&a[0].clone(), sp)?;
                let len = f.text.borrow().len();
                let p = match a.get(1) {
                    Some(V::Int(2)) => len as i64 + k,
                    Some(V::Int(1)) => f.pos.get() as i64 + k,
                    _ => byte_at(&f.text.borrow(), k.max(0) as usize) as i64,
                };
                f.pos.set(p.clamp(0, len as i64) as usize);
                V::Int(p)
            }
            "tell" => V::Int(f.text.borrow()[..f.pos.get()].chars().count() as i64),
            "truncate" if mem => {
                let k = match a.first() {
                    Some(v) => byte_at(&f.text.borrow(), self.int(&v.clone(), sp)?.max(0) as usize),
                    None => f.pos.get(),
                };
                f.text.borrow_mut().truncate(k);
                V::Int(k as i64)
            }
            "close" => {
                if !matches!(&*f.path, "<stdin>" | "<stdout>" | "<stderr>") {
                    f.pos.set(usize::MAX);
                }
                V::None
            }
            "flush" => {
                if &*f.path == "<stdout>" {
                    host::with(|h| h.flush());
                }
                V::None
            }
            "readable" => V::Bool(reads),
            "writable" => V::Bool(!reads || mem),
            "seekable" => V::Bool(true),
            "isatty" => V::Bool(false),
            "fileno" => V::Int(["<stdin>", "<stdout>", "<stderr>"].iter().position(|p| **p == *f.path).unwrap_or(3) as i64),
            _ => return Ok(None),
        }))
    }
}

const LANCZOS: [(f64, f64); 13] = [
    (23531376880.410759688572007674451636754734846804940, 0.0),
    (42919803642.649098768957899047001988850926355848959, 39916800.0),
    (35711959237.355668049440185451547166705960488635843, 120543840.0),
    (17921034426.037209699919755754458931112671403265390, 150917976.0),
    (6039542586.3520280050642916443072979210699388420708, 105258076.0),
    (1439720407.3117216736632230727949123939715485786372, 45995730.0),
    (248874557.86205415651146038641322942321632125127801, 13339535.0),
    (31426415.585400194380614231628318205362874684987640, 2637558.0),
    (2876370.6289353724412254090516208496135991145378768, 357423.0),
    (186056.26539522349504029498971604569928220784236328, 32670.0),
    (8071.6720023658162106380029022722506138218516325024, 1925.0),
    (210.82427775157934587250973392071336271166969580291, 66.0),
    (2.5066282746310002701649081771338373386264310793408, 1.0),
];
fn lanczos(x: f64) -> f64 {
    let (mut n, mut d) = (0.0, 0.0);
    if x < 5.0 {
        for (a, b) in LANCZOS.iter().rev() {
            n = n * x + a;
            d = d * x + b;
        }
    } else {
        for (a, b) in LANCZOS {
            n = n / x + a;
            d = d / x + b;
        }
    }
    n / d
}
fn sinpi(x: f64) -> f64 {
    use std::f64::consts::PI;
    let y = x.abs() % 2.0;
    let r = match (2.0 * y).round() as i32 {
        0 => (PI * y).sin(),
        1 => (PI * (y - 0.5)).cos(),
        2 => (PI * (1.0 - y)).sin(),
        3 => -(PI * (y - 1.5)).cos(),
        _ => (PI * (y - 2.0)).sin(),
    };
    r.copysign(1.0f64.copysign(x) * r)
}
const G: f64 = 6.024680040776729583740234375;
/// Lanczos' approximation, in the same steps as CPython so that the last digit agrees.
fn gamma(x: f64) -> f64 {
    use std::f64::consts::PI;
    let a = x.abs();
    if !x.is_finite() || a < 1e-20 {
        return if x == f64::NEG_INFINITY || x.is_nan() { f64::NAN } else if a == f64::INFINITY { x } else { 1.0 / x };
    }
    if a > 200.0 {
        return if x < 0.0 { 0.0 / sinpi(x) } else { f64::INFINITY };
    }
    let h = G - 0.5;
    let y = a + h;
    let z = if a > h { y - a - h } else { y - h - a } * G / y;
    let mut r = if x < 0.0 { -PI / sinpi(a) / a * y.exp() / lanczos(a) } else { lanczos(a) / y.exp() };
    r += if x < 0.0 { -z * r } else { z * r };
    let p = if a < 140.0 { y.powf(a - 0.5) } else { y.powf(a / 2.0 - 0.25) };
    for _ in 0..if a < 140.0 { 1 } else { 2 } {
        r = if x < 0.0 { r / p } else { r * p };
    }
    r
}
fn lgamma(x: f64) -> f64 {
    let a = x.abs();
    if x.is_nan() {
        return x;
    }
    if x.is_infinite() {
        return f64::INFINITY;
    }
    if x.fract() == 0.0 && x <= 2.0 && x > 0.0 {
        return 0.0;
    }
    if a < 1e-20 {
        return -a.ln();
    }
    let r = lanczos(a).ln() - G + (a - 0.5) * ((a + G - 0.5).ln() - 1.0);
    if x < 0.0 {
        1.144729885849400174143427351353058711647 - sinpi(a).abs().ln() - a.ln() - r
    } else {
        r
    }
}

/// The machine's own versions, so that the last digit agrees with other programs here.
#[cfg(unix)]
mod cm {
    macro_rules! c {
        ($($n:ident)*) => { $(pub fn $n(x: f64) -> f64 {
            extern "C" { fn $n(x: f64) -> f64; }
            unsafe { $n(x) }
        })* };
    }
    c!(asinh acosh atanh erf erfc);
}
#[cfg(not(unix))]
use libm as cm;

/// Exactly rounded sum.
pub fn fsum(x: &[f64]) -> f64 {
    let mut p: Vec<f64> = vec![];
    for &v in x {
        let mut v = v;
        let mut k = 0;
        for i in 0..p.len() {
            let mut y = p[i];
            if v.abs() < y.abs() {
                std::mem::swap(&mut v, &mut y);
            }
            let hi = v + y;
            let lo = y - (hi - v);
            if lo != 0.0 {
                p[k] = lo;
                k += 1;
            }
            v = hi;
        }
        p.truncate(k);
        p.push(v);
    }
    if p.iter().any(|v| !v.is_finite()) {
        return x.iter().sum();
    }
    let Some(mut hi) = p.pop() else { return 0.0 };
    let mut lo = 0.0;
    while let Some(y) = p.pop() {
        let x = hi;
        hi = x + y;
        lo = y - (hi - x);
        if lo != 0.0 {
            break;
        }
    }
    if let Some(l) = p.last() {
        if (lo < 0.0 && *l < 0.0) || (lo > 0.0 && *l > 0.0) {
            let y = lo * 2.0;
            let x = hi + y;
            if y == x - hi {
                hi = x;
            }
        }
    }
    hi
}
fn float_hex(f: f64) -> String {
    if !f.is_finite() {
        return float_repr(f);
    }
    let b = f.to_bits();
    let (e, m) = ((b >> 52 & 0x7ff) as i64, b & ((1 << 52) - 1));
    let sign = if f.is_sign_negative() { "-" } else { "" };
    if e == 0 && m == 0 {
        return format!("{sign}0x0.0p+0");
    }
    let (l, e) = if e == 0 { (0, -1022) } else { (1, e - 1023) };
    format!("{sign}0x{l}.{m:013x}p{e:+}")
}
#[allow(unused)]
fn unused(_: MKind) -> Option<i64> {
    BigInt::zero().to_i64()
}
