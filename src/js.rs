//! JSON for messages to and from tools.
use crate::json;
use std::fmt;

#[derive(Clone, Debug, PartialEq)]
pub enum Js {
    Null,
    B(bool),
    I(i64),
    F(f64),
    S(String),
    A(Vec<Js>),
    O(Vec<(String, Js)>),
    /// A number kept as written.
    N(String),
}
use Js::*;

struct Mk;
impl json::Build for Mk {
    type T = Js;
    fn null(&mut self) -> Js {
        Null
    }
    fn bool(&mut self, b: bool) -> Js {
        B(b)
    }
    fn int(&mut self, s: &str) -> Js {
        s.parse().map_or_else(|_| N(s.into()), I)
    }
    fn float(&mut self, f: &str) -> Js {
        let f: f64 = f.parse().unwrap_or(f64::NAN);
        F(f)
    }
    fn str(&mut self, s: String) -> Js {
        S(s)
    }
    fn list(&mut self, v: Vec<Js>) -> Js {
        A(v)
    }
    fn dict(&mut self, v: Vec<(String, Js)>) -> Js {
        O(v)
    }
}
pub fn parse(s: &str) -> Result<Js, String> {
    json::parse(s, &mut Mk)
}
pub fn obj<const N: usize>(v: [(&str, Js); N]) -> Js {
    O(v.into_iter().map(|(k, v)| (k.to_string(), v)).collect())
}
impl Js {
    pub fn get(&self, k: &str) -> &Js {
        match self {
            O(v) => v.iter().find(|x| x.0 == k).map_or(&Null, |x| &x.1),
            _ => &Null,
        }
    }
    pub fn str(&self) -> Option<&str> {
        match self {
            S(s) => Some(s),
            _ => None,
        }
    }
    pub fn num(&self) -> Option<f64> {
        match self {
            I(i) => Some(*i as f64),
            F(f) => Some(*f),
            _ => None,
        }
    }
    pub fn put(&mut self, k: &str, v: Js) {
        if let O(o) = self {
            match o.iter_mut().find(|x| x.0 == k) {
                Some(x) => x.1 = v,
                None => o.push((k.to_string(), v)),
            }
        }
    }
}
impl From<&str> for Js {
    fn from(s: &str) -> Js {
        S(s.into())
    }
}
impl From<String> for Js {
    fn from(s: String) -> Js {
        S(s)
    }
}
impl From<bool> for Js {
    fn from(b: bool) -> Js {
        B(b)
    }
}
impl From<usize> for Js {
    fn from(n: usize) -> Js {
        I(n as i64)
    }
}
impl fmt::Display for Js {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        let q = |s: &str| {
            let mut o = String::new();
            json::quote(s, false, &mut o);
            o
        };
        match self {
            Null => f.write_str("null"),
            B(b) => write!(f, "{b}"),
            I(i) => write!(f, "{i}"),
            F(x) if x.is_finite() => f.write_str(&json::float(*x)),
            F(_) => f.write_str("null"),
            N(s) => f.write_str(s),
            S(s) => f.write_str(&q(s)),
            A(v) => {
                f.write_str("[")?;
                for (i, x) in v.iter().enumerate() {
                    write!(f, "{}{x}", if i > 0 { "," } else { "" })?;
                }
                f.write_str("]")
            }
            O(v) => {
                f.write_str("{")?;
                for (i, (k, x)) in v.iter().enumerate() {
                    write!(f, "{}{}:{x}", if i > 0 { "," } else { "" }, q(k))?;
                }
                f.write_str("}")
            }
        }
    }
}
