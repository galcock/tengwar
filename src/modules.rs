//! The parts of the standard library that are written in Rust because they need speed or the machine:
//! regular expressions, hashes, encodings, random numbers and clocks.
use crate::ast::Span;
use crate::host;
use crate::interp::{spent, Interp, Stop, R};
use crate::num::Mt;
use crate::re::{self, Mode, Prog, Text};
use crate::value::*;
use num_bigint::BigInt;
use std::cell::RefCell;
use std::rc::Rc;

type Kw = Vec<(Rc<str>, V)>;

/// One match of a regular expression.
pub struct MatchO {
    pub p: Rc<Prog>,
    pub text: V,
    t: Rc<Subject>,
    pub spans: Vec<Option<(usize, usize)>>,
    pub last: Option<usize>,
    pub pos: usize,
    pub endpos: usize,
}
/// The text a pattern is applied to, by character.
enum Subject {
    Str(Rc<StrO>),
    Chars(Vec<char>),
    Bytes(Vec<u8>),
}
impl Subject {
    fn text(&self) -> Text<'_> {
        match self {
            Subject::Str(s) => Text::B(s.s.as_bytes()),
            Subject::Bytes(b) => Text::B(b),
            Subject::Chars(c) => Text::C(c),
        }
    }
    fn cut(&self, a: usize, b: usize) -> V {
        match self {
            Subject::Str(t) => s(&t.s[a..b]),
            Subject::Chars(c) => s(c[a..b].iter().collect::<String>()),
            Subject::Bytes(x) => bytes(x[a..b].to_vec()),
        }
    }
    fn push(&self, o: &mut String, a: usize, b: usize) {
        match self {
            Subject::Str(t) => o.push_str(&t.s[a..b]),
            Subject::Chars(c) => o.extend(&c[a..b]),
            Subject::Bytes(x) => o.extend(x[a..b].iter().map(|b| *b as char)),
        }
    }
}
fn fv(f: FnV) -> V {
    V::Fn(Rc::new(f))
}

impl Interp {
    pub fn native_lib(&mut self, b: &str, mut a: Vec<V>, kw: Kw, sp: Span) -> R<V> {
        if let Some(n) = b.strip_prefix("re.") {
            return self.re_fn(n, a, kw, sp);
        }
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
        macro_rules! rng {
            () => {
                match &arg!(0) {
                    V::Fn(f) if matches!(**f, FnV::Rng(_)) => f.clone(),
                    _ => return self.err("TypeError", "not a random state", sp),
                }
            };
        }
        Ok(match b {
            "hashlib._digest" => {
                let n = self.str(&arg!(0), sp)?;
                let d = self.to_bytes(&arg!(1), sp)?;
                match digest(&n, &d) {
                    Some(d) => bytes(d),
                    None => return self.err("ValueError", format!("unsupported hash type {n}"), sp),
                }
            }
            "zlib.crc32" => {
                let d = self.to_bytes(&arg!(0), sp)?;
                let mut c = !(if argc > 1 { self.int(&a[1].clone(), sp)? as u32 } else { 0 });
                for b in d {
                    c ^= b as u32;
                    for _ in 0..8 {
                        c = if c & 1 == 1 { c >> 1 ^ 0xedb8_8320 } else { c >> 1 };
                    }
                }
                V::Int(!c as i64)
            }
            "zlib.adler32" => {
                let (mut x, mut y) = (1u32, 0u32);
                for b in self.to_bytes(&arg!(0), sp)? {
                    x = (x + b as u32) % 65521;
                    y = (y + x) % 65521;
                }
                V::Int((y << 16 | x) as i64)
            }
            "base64.b64encode" | "base64.urlsafe_b64encode" | "base64.standard_b64encode" | "base64.encodebytes" => {
                let d = self.to_bytes(&arg!(0), sp)?;
                bytes(b64(&d, b.contains("urlsafe")).into_bytes())
            }
            "base64.b64decode" | "base64.urlsafe_b64decode" | "base64.standard_b64decode" => {
                let d = match arg!(0) {
                    V::Str(t) => t.s.as_bytes().to_vec(),
                    v => self.to_bytes(&v, sp)?,
                };
                match unb64(&d) {
                    Ok(v) => bytes(v),
                    Err(m) => return self.lib_err("Error", "ValueError", m, sp),
                }
            }
            "base64.b16encode" | "binascii.hexlify" => {
                let d = self.to_bytes(&arg!(0), sp)?;
                bytes(d.iter().map(|x| if b.starts_with("base") { format!("{x:02X}") } else { format!("{x:02x}") }).collect::<String>().into_bytes())
            }
            "base64.b16decode" | "binascii.unhexlify" => {
                let d = match arg!(0) {
                    V::Str(t) => t.s.to_string(),
                    v => String::from_utf8_lossy(&self.to_bytes(&v, sp)?).into_owned(),
                };
                return self.more("bytes.fromhex", vec![s(d)], vec![], sp);
            }
            "base64.b85encode" => {
                let d = self.to_bytes(&arg!(0), sp)?;
                let mut o = vec![];
                for c in d.chunks(4) {
                    let mut x = [0u8; 4];
                    x[..c.len()].copy_from_slice(c);
                    let mut n = u32::from_be_bytes(x);
                    let mut five = [0u8; 5];
                    for d in five.iter_mut().rev() {
                        *d = B85[(n % 85) as usize];
                        n /= 85;
                    }
                    o.extend(&five[..c.len() + 1]);
                }
                bytes(o)
            }
            "base64.b85decode" => {
                let d = match arg!(0) {
                    V::Str(t) => t.s.as_bytes().to_vec(),
                    v => self.to_bytes(&v, sp)?,
                };
                let mut o = vec![];
                for (i, c) in d.chunks(5).enumerate() {
                    let mut n = 0u64;
                    for j in 0..5 {
                        let k = match c.get(j) {
                            Some(b) => match B85.iter().position(|x| x == b) {
                                Some(k) => k,
                                None => return self.err("ValueError", format!("bad base85 character at position {}", i * 5 + j), sp),
                            },
                            None => 84,
                        };
                        n = n * 85 + k as u64;
                    }
                    if n > u32::MAX as u64 {
                        return self.err("ValueError", format!("base85 overflow in hunk starting at byte {}", i * 5), sp);
                    }
                    o.extend(&(n as u32).to_be_bytes()[..c.len() - 1]);
                }
                bytes(o)
            }
            "base64.b32encode" => {
                let d = self.to_bytes(&arg!(0), sp)?;
                let mut o = vec![];
                for c in d.chunks(5) {
                    let mut x = [0u8; 5];
                    x[..c.len()].copy_from_slice(c);
                    let n = x.iter().fold(0u64, |n, b| n << 8 | *b as u64);
                    let used = (c.len() * 8).div_ceil(5);
                    for i in 0..8 {
                        o.push(if i < used { b"ABCDEFGHIJKLMNOPQRSTUVWXYZ234567"[(n >> (35 - 5 * i) & 31) as usize] } else { b'=' });
                    }
                }
                bytes(o)
            }
            "base64.b32decode" => {
                let d = match arg!(0) {
                    V::Str(t) => t.s.as_bytes().to_vec(),
                    v => self.to_bytes(&v, sp)?,
                };
                let (mut n, mut k, mut o) = (0u64, 0, vec![]);
                for c in d.iter().filter(|c| **c != b'=') {
                    let v = match c {
                        b'A'..=b'Z' => c - b'A',
                        b'2'..=b'7' => c - b'2' + 26,
                        _ => return self.lib_err("Error", "ValueError", "Non-base32 digit found", sp),
                    };
                    n = n << 5 | v as u64;
                    k += 5;
                    if k >= 8 {
                        k -= 8;
                        o.push((n >> k) as u8);
                    }
                }
                bytes(o)
            }
            // Random numbers with their own state, for `random.Random`.
            "random._new" => {
                let seed = self.seed_key(a.first().cloned(), sp)?;
                fv(FnV::Rng(RefCell::new(Mt::keyed(&seed))))
            }
            "random._seed" => {
                let seed = self.seed_key(a.get(1).cloned(), sp)?;
                let f = rng!();
                if let FnV::Rng(r) = &*f {
                    *r.borrow_mut() = Mt::keyed(&seed);
                }
                V::None
            }
            "random._random" => {
                let f = rng!();
                let FnV::Rng(r) = &*f else { return Ok(V::None) };
                let x = r.borrow_mut().random();
                V::Float(x)
            }
            "random._bits" => {
                let f = rng!();
                let k = self.int(&arg!(1), sp)?;
                let FnV::Rng(r) = &*f else { return Ok(V::None) };
                let x = big_bits(&mut r.borrow_mut(), k);
                big(x)
            }
            "random._copy" => {
                let f = rng!();
                let FnV::Rng(r) = &*f else { return Ok(V::None) };
                let x = r.borrow().clone();
                fv(FnV::Rng(RefCell::new(x)))
            }
            "secrets._bytes" | "os.urandom" => {
                let n = self.int(&arg!(0), sp)?.max(0) as usize;
                bytes((0..n).map(|_| host::with(|h| h.entropy()) as u8).collect())
            }
            "time.time_ns" => V::Int((host::with(|h| h.now(true)) * 1e9) as i64),
            "time.perf_counter_ns" | "time.monotonic_ns" | "time.process_time_ns" => V::Int((host::with(|h| h.now(false)) * 1e9) as i64),
            "time.process_time" | "time.thread_time" => V::Float(host::with(|h| h.now(false))),
            "time._offset" => {
                let t = self.num(&arg!(0), sp)?;
                V::Int(host::with(|h| h.utc_offset(t)))
            }
            "itertools.tee" => {
                // Copies share what has been read so far.
                let n = if argc > 1 { self.int(&a[1].clone(), sp)? } else { 2 };
                let it = self.iterator(&a.remove(0), sp)?;
                let seen = list(vec![]);
                tuple((0..n).map(|_| iter_of(It::Tee(it.clone(), seen.clone(), 0), "itertools._tee")).collect())
            }
            _ => {
                let _ = kwarg("");
                return self.err("NameError", format!("{b} is not available"), sp);
            }
        })
    }
    /// The number `random.seed(x)` starts from.
    pub fn seed_key(&mut self, v: Option<V>, sp: Span) -> R<BigInt> {
        Ok(match v {
            None | Some(V::None) => {
                let (x, y) = host::with(|h| (h.entropy(), h.entropy()));
                BigInt::from(x) << 63 | BigInt::from(y)
            }
            Some(v @ (V::Int(_) | V::Big(_) | V::Bool(_))) => crate::interp::to_big(&v),
            Some(v @ (V::Str(_) | V::Bytes(_))) => {
                let mut b = match &v {
                    V::Str(t) => t.s.as_bytes().to_vec(),
                    v => self.to_bytes(v, sp)?,
                };
                let d = digest("sha512", &b).unwrap();
                b.extend(d);
                BigInt::from_bytes_be(num_bigint::Sign::Plus, &b)
            }
            Some(v @ V::Float(_)) => BigInt::from(py_hash_float(self.num(&v, sp)?)),
            Some(_) => return self.err("TypeError", "The only supported seed types are:\nNone, int, float, str, bytes, and bytearray.", sp),
        })
    }

    // ------------------------------------------------------------------- re

    fn re_fail<T>(&mut self, f: re::Fail, pat: &str, sp: Span) -> R<T> {
        if let Some(n) = f.msg.strip_prefix('\0') {
            return self.err("IndexError", format!("unknown group name '{n}'"), sp);
        }
        let more = if pat.contains('\n') {
            let head: String = pat.chars().take(f.pos).collect();
            format!(" (line {}, column {})", head.matches('\n').count() + 1, head.chars().rev().take_while(|c| *c != '\n').count() + 1)
        } else {
            String::new()
        };
        let r: R<T> = self.lib_err("PatternError", "ValueError", format!("{} at position {}{more}", f.msg, f.pos), sp);
        if let Err(Stop::Exc(x)) = &r {
            if let V::Obj(o) = &x.obj {
                o.x.borrow_mut().extend([("msg".into(), s(f.msg)), ("pattern".into(), s(pat)), ("pos".into(), V::Int(f.pos as i64))]);
            }
        }
        r
    }
    fn pattern(&mut self, v: &V, flags: u32, sp: Span) -> R<Rc<Prog>> {
        let (t, by) = match v {
            V::Fn(f) => match &**f {
                FnV::Re(p) if flags == 0 => return Ok(p.clone()),
                FnV::Re(_) => return self.err("ValueError", "cannot process flags argument with a compiled pattern", sp),
                _ => return self.err("TypeError", "first argument must be string or compiled pattern", sp),
            },
            V::Str(t) => (t.s.to_string(), false),
            V::Bytes(b) => (b.b.borrow().iter().map(|b| *b as char).collect(), true),
            _ => return self.err("TypeError", "first argument must be string or compiled pattern", sp),
        };
        let key = (t, flags, by);
        if let Some(p) = self.regexes.get(&key) {
            return Ok(p.clone());
        }
        let p = match re::compile(&key.0, flags & !re::U, by) {
            Ok(p) => Rc::new(p),
            Err(f) => return self.re_fail(f, &key.0, sp),
        };
        if self.regexes.len() > 500 {
            self.regexes.clear();
        }
        self.regexes.insert(key, p.clone());
        Ok(p)
    }
    fn re_fn(&mut self, n: &str, mut a: Vec<V>, mut kw: Kw, sp: Span) -> R<V> {
        match n {
            "escape" => {
                return Ok(match a.first() {
                    Some(V::Str(t)) => s(re::escape(&t.s)),
                    Some(V::Bytes(b)) => {
                        let t: String = b.b.borrow().iter().map(|b| *b as char).collect();
                        bytes(re::escape(&t).chars().map(|c| c as u32 as u8).collect())
                    }
                    _ => return self.err("TypeError", "expected a string", sp),
                })
            }
            "purge" => {
                self.regexes.clear();
                return Ok(V::None);
            }
            _ => {}
        }
        // Flags come last, by position or by name.
        let nth = match n {
            "compile" => 1,
            "sub" | "subn" => 4,
            "split" => 3,
            _ => 2,
        };
        let mut flags = V::Int(0);
        if a.len() > nth {
            flags = a.remove(nth);
        }
        if let Some(i) = kw.iter().position(|k| &*k.0 == "flags") {
            flags = kw.remove(i).1;
        }
        let flags = self.int(&flags, sp)? as u32;
        for (i, n) in ["pattern", if n.starts_with("sub") { "repl" } else { "string" }, "string"].iter().enumerate() {
            if a.len() == i {
                if let Some(k) = kw.iter().position(|k| &*k.0 == *n) {
                    a.push(kw.remove(k).1);
                }
            }
        }
        if a.is_empty() {
            return self.err("TypeError", format!("{n}() missing 1 required positional argument: 'pattern'"), sp);
        }
        let p = a.remove(0);
        let p = self.pattern(&p, flags, sp)?;
        if n == "compile" {
            return Ok(fv(FnV::Re(p)));
        }
        self.re_method(&p, n, a, kw, sp)
    }
    fn subject(&mut self, v: &V, p: &Prog, sp: Span) -> R<Rc<Subject>> {
        Ok(Rc::new(match v {
            V::Str(_) if p.bytes => return self.err("TypeError", "cannot use a bytes pattern on a string-like object", sp),
            V::Bytes(_) if !p.bytes => return self.err("TypeError", "cannot use a string pattern on a bytes-like object", sp),
            V::Str(t) if t.ascii => Subject::Str(t.clone()),
            V::Str(t) => Subject::Chars(t.s.chars().collect()),
            V::Bytes(b) => Subject::Bytes(b.b.borrow().clone()),
            v => match self.inner(v) {
                Some(x @ V::Str(_)) => return self.subject(&x, p, sp),
                _ => {
                    let t = self.type_name(v);
                    return self.err("TypeError", format!("expected string or bytes-like object, got '{t}'"), sp);
                }
            },
        }))
    }
    fn find(&mut self, p: &Prog, t: &Subject, from: usize, end: usize, mode: Mode) -> R<Option<re::Spans>> {
        let mut over = false;
        let r = re::exec(p, t.text(), from, end, mode, &mut |n| match self.charge(n / 16) {
            Ok(()) => true,
            Err(_) => {
                over = true;
                false
            }
        });
        match r {
            Some(r) => Ok(r),
            None => Err(spent()),
        }
    }
    /// Every match, left to right.
    fn find_all(&mut self, p: &Prog, t: &Subject, from: usize, end: usize, max: usize) -> R<Vec<re::Spans>> {
        let mut out: Vec<re::Spans> = vec![];
        let mut i = from;
        let mut mode = Mode::Search;
        let end = end.min(t.text().len());
        while i <= end && out.len() < max {
            let Some(m) = self.find(p, t, i, end, mode)? else { break };
            let (a, b) = m.0[0].unwrap();
            i = b;
            // After an empty match, the next one must either get further or start later.
            mode = if a == b { Mode::Next } else { Mode::Search };
            out.push(m);
        }
        Ok(out)
    }

    pub fn re_method(&mut self, p: &Rc<Prog>, n: &str, mut a: Vec<V>, kw: Kw, sp: Span) -> R<V> {
        let kwarg = |n: &str| kw.iter().find(|k| &*k.0 == n).map(|k| k.1.clone());
        let mut repl = V::None;
        if matches!(n, "sub" | "subn") {
            if a.is_empty() {
                return self.err("TypeError", format!("{n}() missing required argument 'repl' (pos 1)"), sp);
            }
            repl = a.remove(0);
        }
        let v = match a.first().cloned().or(kwarg("string")) {
            Some(v) => v,
            None => return self.err("TypeError", format!("{n}() missing required argument 'string' (pos 1)"), sp),
        };
        let t = self.subject(&v, p, sp)?;
        let len = t.text().len();
        let lim = |me: &mut Self, i: usize, n: &str, d: usize| -> R<usize> {
            match a.get(i).cloned().or(kwarg(n)) {
                Some(v) => Ok(me.int(&v, sp)?.max(0) as usize),
                None => Ok(d),
            }
        };
        match n {
            "match" | "fullmatch" | "search" => {
                let (from, end) = (lim(self, 1, "pos", 0)?.min(len), lim(self, 2, "endpos", len)?.min(len));
                let mode = match n {
                    "match" => Mode::Match,
                    "search" => Mode::Search,
                    _ => Mode::Full,
                };
                Ok(match self.find(p, &t, from, end, mode)? {
                    Some((spans, last)) => fv(FnV::Match(MatchO { p: p.clone(), text: v, t, spans, last, pos: from, endpos: end })),
                    None => V::None,
                })
            }
            "findall" | "finditer" => {
                let (from, end) = (lim(self, 1, "pos", 0)?.min(len), lim(self, 2, "endpos", len)?.min(len));
                let all = self.find_all(p, &t, from, end, usize::MAX)?;
                if n == "finditer" {
                    let v: Vec<V> = all.into_iter().map(|(spans, last)| fv(FnV::Match(MatchO { p: p.clone(), text: v.clone(), t: t.clone(), spans, last, pos: from, endpos: end }))).collect();
                    return Ok(iter_of(It::Vec(v.into_iter()), "callable_iterator"));
                }
                let cut = |s: &Option<(usize, usize)>| s.map_or(t.cut(0, 0), |(a, b)| t.cut(a, b));
                Ok(list(
                    all.iter()
                        .map(|(m, _)| match p.groups {
                            0 => cut(&m[0]),
                            1 => cut(&m[1]),
                            _ => tuple(m[1..].iter().map(cut).collect()),
                        })
                        .collect::<Vec<_>>(),
                ))
            }
            "split" => {
                let max = match lim(self, 1, "maxsplit", 0)? {
                    0 => usize::MAX,
                    m => m,
                };
                let mut out = vec![];
                let mut at = 0;
                for (m, _) in self.find_all(p, &t, 0, len, max)? {
                    let (x, y) = m[0].unwrap();
                    out.push(t.cut(at, x));
                    out.extend(m[1..].iter().map(|s| s.map_or(V::None, |(a, b)| t.cut(a, b))));
                    at = y;
                }
                out.push(t.cut(at, len));
                Ok(list(out))
            }
            "sub" | "subn" => {
                let max = match lim(self, 1, "count", 0)? {
                    0 => usize::MAX,
                    m => m,
                };
                let parts = match &repl {
                    V::Fn(_) => None,
                    V::Obj(_) if self.inner(&repl).is_none() => None,
                    r => {
                        let r = match r {
                            V::Bytes(b) => b.b.borrow().iter().map(|b| *b as char).collect(),
                            r => self.str(r, sp)?,
                        };
                        match re::template(&r, p) {
                            Ok(p) => Some(p),
                            Err(f) => return self.re_fail(f, &r, sp),
                        }
                    }
                };
                let mut o = String::new();
                let mut at = 0;
                let all = self.find_all(p, &t, 0, len, max)?;
                let count = all.len();
                for (m, last) in all {
                    let (x, y) = m[0].unwrap();
                    t.push(&mut o, at, x);
                    match &parts {
                        Some(ps) => {
                            for q in ps {
                                match q {
                                    re::Part::Text(x) => o.push_str(x),
                                    re::Part::Group(g) => {
                                        if let Some((a, b)) = m[*g] {
                                            t.push(&mut o, a, b)
                                        }
                                    }
                                }
                            }
                        }
                        None => {
                            let m = fv(FnV::Match(MatchO { p: p.clone(), text: v.clone(), t: t.clone(), spans: m, last, pos: 0, endpos: len }));
                            match self.call(&repl, vec![m], vec![], sp)? {
                                V::Bytes(b) => o.extend(b.b.borrow().iter().map(|b| *b as char)),
                                V::None => {}
                                r => match if let V::Str(_) = r { Some(r.clone()) } else { self.inner(&r) } {
                                    Some(V::Str(r)) => o.push_str(&r.s),
                                    _ => {
                                        let t = self.type_name(&r);
                                        return self.err("TypeError", format!("expected str instance, {t} found"), sp);
                                    }
                                },
                            }
                        }
                    }
                    at = y;
                }
                t.push(&mut o, at, len);
                let r = if p.bytes { bytes(o.chars().map(|c| c as u32 as u8).collect()) } else { s(o) };
                Ok(if n == "subn" { tuple(vec![r, V::Int(count as i64)]) } else { r })
            }
            _ => self.err("AttributeError", format!("'re.Pattern' object has no attribute '{n}'"), sp),
        }
    }
    fn group_of(&mut self, m: &MatchO, g: &V, sp: Span) -> R<usize> {
        let i = match g {
            V::Str(n) => m.p.names.iter().find(|x| *x.0 == *n.s).map(|x| x.1),
            V::Int(i) if *i >= 0 && *i <= m.p.groups as i64 => Some(*i as usize),
            _ => None,
        };
        match i {
            Some(i) => Ok(i),
            None => self.err("IndexError", "no such group", sp),
        }
    }
    pub fn match_method(&mut self, m: &MatchO, n: &str, a: Vec<V>, kw: Kw, sp: Span) -> R<V> {
        let cut = |s: Option<(usize, usize)>, d: &V| s.map_or(d.clone(), |(a, b)| m.t.cut(a, b));
        let or = a.first().cloned().or(kw.first().map(|k| k.1.clone())).unwrap_or(V::None);
        Ok(match n {
            "group" | "__getitem__" => {
                let mut out = vec![];
                for g in &a {
                    let i = self.group_of(m, g, sp)?;
                    out.push(cut(m.spans[i], &V::None));
                }
                match out.len() {
                    0 => cut(m.spans[0], &V::None),
                    1 => out.pop().unwrap(),
                    _ => tuple(out),
                }
            }
            "groups" => tuple(m.spans[1..].iter().map(|s| cut(*s, &or)).collect()),
            "groupdict" => {
                let mut d = Dict::default();
                m.p.names.iter().for_each(|(n, i)| d.insert(s(&**n), cut(m.spans[*i], &or)));
                dict(d)
            }
            "start" | "end" | "span" => {
                let i = if a.is_empty() { 0 } else { self.group_of(m, &a[0], sp)? };
                let (x, y) = m.spans[i].map_or((-1, -1), |(a, b)| (a as i64, b as i64));
                match n {
                    "start" => V::Int(x),
                    "end" => V::Int(y),
                    _ => tuple(vec![V::Int(x), V::Int(y)]),
                }
            }
            "expand" => {
                let r = self.str(&or, sp)?;
                let ps = match re::template(&r, &m.p) {
                    Ok(p) => p,
                    Err(f) => return self.re_fail(f, &r, sp),
                };
                let mut o = String::new();
                for q in ps {
                    match q {
                        re::Part::Text(x) => o.push_str(&x),
                        re::Part::Group(g) => {
                            if let Some((a, b)) = m.spans[g] {
                                m.t.push(&mut o, a, b)
                            }
                        }
                    }
                }
                s(o)
            }
            _ => return self.err("AttributeError", format!("'re.Match' object has no attribute '{n}'"), sp),
        })
    }
    /// Attributes of patterns and matches.
    pub fn re_attr(&mut self, v: &V, f: &FnV, n: &str) -> Option<V> {
        let method = || Some(fv(FnV::Method(v.clone(), n.into())));
        match f {
            FnV::Re(p) => Some(match n {
                "pattern" if p.bytes => bytes(p.pattern.chars().map(|c| c as u32 as u8).collect()),
                "pattern" => s(&*p.pattern),
                "flags" => V::Int(p.flags as i64),
                "groups" => V::Int(p.groups as i64),
                "groupindex" => {
                    let mut d = Dict::default();
                    p.names.iter().for_each(|(n, i)| d.insert(s(&**n), V::Int(*i as i64)));
                    dict(d)
                }
                "match" | "fullmatch" | "search" | "findall" | "finditer" | "split" | "sub" | "subn" => return method(),
                _ => return None,
            }),
            FnV::Match(m) => Some(match n {
                "re" => fv(FnV::Re(m.p.clone())),
                "string" => m.text.clone(),
                "pos" => V::Int(m.pos as i64),
                "endpos" => V::Int(m.endpos as i64),
                "lastindex" => m.last.map_or(V::None, |l| V::Int(l as i64)),
                "lastgroup" => m.last.and_then(|l| m.p.names.iter().find(|x| x.1 == l)).map_or(V::None, |x| s(&*x.0)),
                "group" | "groups" | "groupdict" | "start" | "end" | "span" | "expand" | "__getitem__" => return method(),
                _ => return None,
            }),
            _ => None,
        }
    }
    pub fn re_repr(&mut self, f: &FnV, sp: Span) -> R<String> {
        Ok(match f {
            FnV::Re(p) => {
                let t = if p.bytes { bytes_of(&p.pattern) } else { s(&*p.pattern) };
                let mut o = format!("re.compile({}", self.repr(&t, sp)?);
                let names: Vec<&str> =
                    [(re::I, "re.IGNORECASE"), (re::M, "re.MULTILINE"), (re::S, "re.DOTALL"), (re::X, "re.VERBOSE"), (re::A, "re.ASCII")].iter().filter(|x| p.flags & x.0 != 0).map(|x| x.1).collect();
                if !names.is_empty() {
                    o.push_str(&format!(", {}", names.join("|")));
                }
                o + ")"
            }
            FnV::Match(m) => {
                let (a, b) = m.spans[0].unwrap();
                let t = self.repr(&m.t.cut(a, b), sp)?;
                format!("<re.Match object; span=({a}, {b}), match={}>", t.chars().take(50).collect::<String>())
            }
            _ => String::new(),
        })
    }
}
fn bytes_of(t: &str) -> V {
    bytes(t.chars().map(|c| c as u32 as u8).collect())
}
pub fn big_bits(r: &mut Mt, k: i64) -> BigInt {
    let mut words = vec![];
    let mut k = k;
    while k > 0 {
        let mut w = r.u32();
        if k < 32 {
            w >>= 32 - k;
        }
        words.push(w);
        k -= 32;
    }
    BigInt::from_slice(num_bigint::Sign::Plus, &words)
}
/// CPython's `hash` of a float, which `random.seed` uses.
pub fn py_hash_float(f: f64) -> i64 {
    const P: u64 = (1 << 61) - 1;
    if !f.is_finite() {
        return if f.is_nan() { 0 } else { 314159i64.copysign_i(f < 0.0) };
    }
    let (mut m, mut e) = libm::frexp(f.abs());
    let mut x: u64 = 0;
    while m != 0.0 {
        x = ((x << 28) & P) | x >> 33;
        m *= 268435456.0;
        e -= 28;
        let y = m as u64;
        m -= y as f64;
        x += y;
        if x >= P {
            x -= P;
        }
    }
    let e = e.rem_euclid(61);
    x = ((x << e) & P) | x >> (61 - e);
    let r = (x as i64).copysign_i(f < 0.0);
    if r == -1 {
        -2
    } else {
        r
    }
}
trait CopySign {
    fn copysign_i(self, neg: bool) -> i64;
}
impl CopySign for i64 {
    fn copysign_i(self, neg: bool) -> i64 {
        if neg {
            -self
        } else {
            self
        }
    }
}
pub fn digest(name: &str, d: &[u8]) -> Option<Vec<u8>> {
    use sha2::Digest;
    Some(match name {
        "md5" => md5::Md5::digest(d).to_vec(),
        "sha1" => sha1::Sha1::digest(d).to_vec(),
        "sha224" => sha2::Sha224::digest(d).to_vec(),
        "sha256" => sha2::Sha256::digest(d).to_vec(),
        "sha384" => sha2::Sha384::digest(d).to_vec(),
        "sha512" => sha2::Sha512::digest(d).to_vec(),
        _ => return None,
    })
}
fn b64(d: &[u8], url: bool) -> String {
    let t: &[u8; 64] =
        if url { b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_" } else { b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/" };
    let mut o = String::new();
    for c in d.chunks(3) {
        let n = (c[0] as u32) << 16 | (*c.get(1).unwrap_or(&0) as u32) << 8 | *c.get(2).unwrap_or(&0) as u32;
        for i in 0..4 {
            o.push(if i <= c.len() { t[(n >> (18 - 6 * i) & 63) as usize] as char } else { '=' });
        }
    }
    o
}
fn unb64(d: &[u8]) -> Result<Vec<u8>, String> {
    let (mut n, mut k, mut o, mut pad, mut count) = (0u32, 0, vec![], 0, 0);
    for c in d {
        let v = match c {
            b'A'..=b'Z' => c - b'A',
            b'a'..=b'z' => c - b'a' + 26,
            b'0'..=b'9' => c - b'0' + 52,
            b'+' | b'-' => 62,
            b'/' | b'_' => 63,
            b'=' => {
                pad += 1;
                continue;
            }
            _ => continue,
        };
        count += 1;
        n = n << 6 | v as u32;
        k += 6;
        if k >= 8 {
            k -= 8;
            o.push((n >> k) as u8);
        }
    }
    if count % 4 == 1 {
        return Err(format!("Invalid base64-encoded string: number of data characters ({count}) cannot be 1 more than a multiple of 4"));
    }
    if (count + pad) % 4 != 0 && count % 4 != 0 {
        return Err("Incorrect padding".into());
    }
    Ok(o)
}

const B85: &[u8; 85] = b"0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz!#$%&()*+-;<=>?@^_`{|}~";
