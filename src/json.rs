//! JSON reading and writing, generic over which engine's values it builds.
use crate::value::{self, V};

pub trait Build {
    type T;
    fn null(&mut self) -> Self::T;
    fn bool(&mut self, b: bool) -> Self::T;
    fn int(&mut self, s: &str) -> Self::T;
    fn float(&mut self, s: &str) -> Self::T;
    fn str(&mut self, s: String) -> Self::T;
    fn list(&mut self, v: Vec<Self::T>) -> Self::T;
    fn dict(&mut self, v: Vec<(String, Self::T)>) -> Self::T;
}
pub struct Dyn;
impl Build for Dyn {
    type T = V;
    fn null(&mut self) -> V {
        V::None
    }
    fn bool(&mut self, b: bool) -> V {
        V::Bool(b)
    }
    fn int(&mut self, s: &str) -> V {
        value::big(s.parse().unwrap())
    }
    fn float(&mut self, s: &str) -> V {
        V::Float(s.parse().unwrap_or(f64::NAN))
    }
    fn str(&mut self, s: String) -> V {
        value::s(s)
    }
    fn list(&mut self, v: Vec<V>) -> V {
        value::list(v)
    }
    fn dict(&mut self, v: Vec<(String, V)>) -> V {
        let mut d = value::Dict::default();
        v.into_iter().for_each(|(k, v)| d.insert(value::s(k), v));
        value::dict(d)
    }
}

/// Keeps numbers as written and objects as pairs, for `object_hook` and friends.
pub enum Raw {
    V(V),
    Int(String),
    Float(String),
    List(Vec<Raw>),
    Dict(Vec<(String, Raw)>),
}
pub struct Keep;
impl Build for Keep {
    type T = Raw;
    fn null(&mut self) -> Raw {
        Raw::V(V::None)
    }
    fn bool(&mut self, b: bool) -> Raw {
        Raw::V(V::Bool(b))
    }
    fn int(&mut self, s: &str) -> Raw {
        Raw::Int(s.into())
    }
    fn float(&mut self, s: &str) -> Raw {
        Raw::Float(s.into())
    }
    fn str(&mut self, s: String) -> Raw {
        Raw::V(value::s(s))
    }
    fn list(&mut self, v: Vec<Raw>) -> Raw {
        Raw::List(v)
    }
    fn dict(&mut self, v: Vec<(String, Raw)>) -> Raw {
        Raw::Dict(v)
    }
}

struct P<'a> {
    s: &'a str,
    i: usize,
}
/// What is wrong and at which byte.
type Bad = (String, usize);
pub fn parse<B: Build>(s: &str, b: &mut B) -> Result<B::T, String> {
    parse_at(s, b).map_err(|(m, i)| {
        let (l, c) = crate::ast::line_col(s, i as u32);
        format!("{m}: line {l} column {c} (char {})", s[..i].chars().count())
    })
}
pub fn parse_at<B: Build>(s: &str, b: &mut B) -> Result<B::T, Bad> {
    let mut p = P { s, i: 0 };
    let v = p.value(b, 0)?;
    p.ws();
    if p.i < s.len() {
        return Err(p.fail("Extra data"));
    }
    Ok(v)
}
impl P<'_> {
    fn fail(&self, m: &str) -> Bad {
        let mut i = self.i.min(self.s.len());
        while !self.s.is_char_boundary(i) {
            i -= 1
        }
        (m.into(), i)
    }
    fn at(&self) -> u8 {
        *self.s.as_bytes().get(self.i).unwrap_or(&0)
    }
    fn ws(&mut self) {
        while matches!(self.at(), b' ' | b'\n' | b'\t' | b'\r') {
            self.i += 1
        }
    }
    fn value<B: Build>(&mut self, b: &mut B, depth: usize) -> Result<B::T, Bad> {
        if depth > 500 {
            return Err(self.fail("Too deeply nested"));
        }
        self.ws();
        let r = &self.s[self.i..];
        for (t, k) in [("null", 0), ("true", 1), ("false", 2)] {
            if r.starts_with(t) {
                self.i += t.len();
                return Ok(if k == 0 { b.null() } else { b.bool(k == 1) });
            }
        }
        match self.at() {
            b'"' => {
                let s = self.string()?;
                Ok(b.str(s))
            }
            b'[' => {
                self.i += 1;
                let mut v = vec![];
                self.ws();
                if self.at() == b']' {
                    self.i += 1;
                    return Ok(b.list(v));
                }
                loop {
                    v.push(self.value(b, depth + 1)?);
                    self.ws();
                    match self.at() {
                        b',' => self.comma(b']', "Illegal trailing comma before end of array")?,
                        b']' => {
                            self.i += 1;
                            return Ok(b.list(v));
                        }
                        _ => return Err(self.fail("Expecting ',' delimiter")),
                    }
                }
            }
            b'{' => {
                self.i += 1;
                let mut v = vec![];
                self.ws();
                if self.at() == b'}' {
                    self.i += 1;
                    return Ok(b.dict(v));
                }
                loop {
                    self.ws();
                    if self.at() != b'"' {
                        return Err(self.fail("Expecting property name enclosed in double quotes"));
                    }
                    let k = self.string()?;
                    self.ws();
                    if self.at() != b':' {
                        return Err(self.fail("Expecting ':' delimiter"));
                    }
                    self.i += 1;
                    v.push((k, self.value(b, depth + 1)?));
                    self.ws();
                    match self.at() {
                        b',' => self.comma(b'}', "Illegal trailing comma before end of object")?,
                        b'}' => {
                            self.i += 1;
                            return Ok(b.dict(v));
                        }
                        _ => return Err(self.fail("Expecting ',' delimiter")),
                    }
                }
            }
            b'-' | b'0'..=b'9' => {
                // -?(0|[1-9][0-9]*)(\.[0-9]+)?([eE][-+]?[0-9]+)?
                let t = r.as_bytes();
                let digits = |mut i: usize| {
                    while t.get(i).is_some_and(|c| c.is_ascii_digit()) {
                        i += 1
                    }
                    i
                };
                let neg = (t[0] == b'-') as usize;
                if r[neg..].starts_with("Infinity") {
                    self.i += neg + 8;
                    return Ok(b.float(if neg == 1 { "-inf" } else { "inf" }));
                }
                let int = if t.get(neg) == Some(&b'0') { neg + 1 } else { digits(neg) };
                if int == neg {
                    return Err(self.fail("Expecting value"));
                }
                let mut n = int;
                if t.get(n) == Some(&b'.') && digits(n + 1) > n + 1 {
                    n = digits(n + 1);
                }
                if matches!(t.get(n), Some(b'e' | b'E')) {
                    let k = n + 1 + matches!(t.get(n + 1), Some(b'+' | b'-')) as usize;
                    if digits(k) > k {
                        n = digits(k);
                    }
                }
                self.i += n;
                Ok(if n == int { b.int(&r[..n]) } else { b.float(&r[..n]) })
            }
            b'N' | b'I' if r.starts_with("NaN") || r.starts_with("Infinity") => {
                self.i += if r.starts_with('N') { 3 } else { 8 };
                Ok(b.float(if r.starts_with('N') { "nan" } else { "inf" }))
            }
            _ => Err(self.fail("Expecting value")),
        }
    }
    fn comma(&mut self, end: u8, m: &str) -> Result<(), Bad> {
        let at = self.i;
        self.i += 1;
        self.ws();
        if self.at() == end {
            return Err((m.into(), at));
        }
        Ok(())
    }
    fn string(&mut self) -> Result<String, Bad> {
        let start = self.i;
        self.i += 1;
        let mut o = String::new();
        loop {
            let r = &self.s[self.i..];
            let Some(k) = r.find(|c: char| c == '"' || c == '\\' || c < ' ') else { return Err(("Unterminated string starting at".into(), start)) };
            o.push_str(&r[..k]);
            self.i += k + 1;
            let here = self.i - 1;
            match r.as_bytes()[k] {
                b'"' => return Ok(o),
                b'\\' => {}
                _ => return Err(("Invalid control character at".into(), here)),
            }
            let c = self.at();
            self.i += 1;
            o.push(match c {
                b'n' => '\n',
                b't' => '\t',
                b'r' => '\r',
                b'b' => '\x08',
                b'f' => '\x0c',
                b'"' | b'\\' | b'/' => c as char,
                b'u' => {
                    let hex = |p: &mut Self| {
                        let h = p.s.get(p.i..p.i + 4).and_then(|h| u32::from_str_radix(h, 16).ok());
                        p.i += 4;
                        h
                    };
                    let mut u = hex(self).ok_or(("Invalid \\uXXXX escape".to_string(), here + 1))?;
                    if (0xd800..0xdc00).contains(&u) && self.s[self.i.min(self.s.len())..].starts_with("\\u") {
                        self.i += 2;
                        let l = hex(self).unwrap_or(0xdc00);
                        u = 0x10000 + ((u - 0xd800) << 10) + (l.wrapping_sub(0xdc00) & 0x3ff);
                    }
                    char::from_u32(u).unwrap_or('\u{fffd}')
                }
                0 if self.i > self.s.len() => return Err(("Unterminated string starting at".into(), start)),
                _ => return Err(("Invalid \\escape".into(), here)),
            });
        }
    }
}

pub fn quote(s: &str, ascii: bool, o: &mut String) {
    o.push('"');
    for c in s.chars() {
        match c {
            '"' => o.push_str("\\\""),
            '\\' => o.push_str("\\\\"),
            '\n' => o.push_str("\\n"),
            '\r' => o.push_str("\\r"),
            '\t' => o.push_str("\\t"),
            '\x08' => o.push_str("\\b"),
            '\x0c' => o.push_str("\\f"),
            c if (c as u32) < 32 || (ascii && !c.is_ascii()) => {
                let mut b = [0; 2];
                for u in c.encode_utf16(&mut b) {
                    o.push_str(&format!("\\u{u:04x}"));
                }
            }
            c => o.push(c),
        }
    }
    o.push('"');
}
pub fn float(f: f64) -> String {
    if f.is_nan() {
        "NaN".into()
    } else if f.is_infinite() {
        if f > 0.0 { "Infinity" } else { "-Infinity" }.into()
    } else {
        crate::num::float_repr(f)
    }
}
