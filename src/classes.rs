//! Class layout, shared by both engines.
use crate::ast::*;
use crate::prelude;
use std::collections::HashMap;
use std::rc::Rc;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum MKind {
    Normal,
    Static,
    Class,
    Property,
}

#[derive(Debug)]
pub struct ClassInfo {
    pub name: Rc<str>,
    pub base: Option<u32>,
    pub decl: Option<Rc<Class>>,
    /// Instance fields, inherited ones first.
    pub fields: Vec<Rc<str>>,
    /// Constructor fields of a dataclass, inherited ones first.
    pub init_fields: Vec<FieldDecl>,
    pub methods: HashMap<Rc<str>, (Rc<Func>, MKind)>,
    /// Class-level variables: name and initial value.
    pub statics: Vec<(Rc<str>, Expr)>,
    pub dataclass: bool,
    pub frozen: bool,
    pub ordered: bool,
    pub is_enum: bool,
    pub is_exc: bool,
    pub subclasses: Vec<u32>,
}

pub struct Classes {
    pub v: Vec<ClassInfo>,
    /// First built-in exception class.
    pub exc0: u32,
    /// function id -> class that defines it
    pub owner: HashMap<u32, u32>,
}

fn dec_name(d: &Expr) -> &str {
    match &d.k {
        EK::Name(n, _) => n,
        EK::Attr(_, n) => n,
        EK::Call(f, ..) => dec_name(f),
        _ => "",
    }
}

/// Attributes assigned through `self` in a method body.
fn self_fields(b: &[Stmt], me: &str, out: &mut Vec<Rc<str>>) {
    let mut target = |t: &Expr| {
        fn go(t: &Expr, me: &str, out: &mut Vec<Rc<str>>) {
            match &t.k {
                EK::Attr(b, n) if matches!(&b.k, EK::Name(x, _) if &**x == me) => {
                    if !out.contains(n) {
                        out.push(n.clone())
                    }
                }
                EK::Tuple(v) | EK::List(v) => v.iter().for_each(|x| go(x, me, out)),
                _ => {}
            }
        }
        go(t, me, out)
    };
    for s in b {
        match &s.k {
            SK::Assign(ts, _) => ts.iter().for_each(&mut target),
            SK::Ann(t, ..) => target(t),
            _ => {}
        }
    }
    for s in b {
        match &s.k {
            SK::If(_, a, b) | SK::While(_, a, b) | SK::For(_, _, a, b) => {
                self_fields(a, me, out);
                self_fields(b, me, out)
            }
            SK::With(_, a) => self_fields(a, me, out),
            SK::Try(a, h, b, c) => {
                [a, b, c].iter().for_each(|x| self_fields(x, me, out));
                h.iter().for_each(|h| self_fields(&h.body, me, out))
            }
            SK::Match(_, c) => c.iter().for_each(|c| self_fields(&c.body, me, out)),
            _ => {}
        }
    }
}

impl Classes {
    pub fn build(m: &Module, diags: &mut Vec<Diag>) -> Classes {
        let n = m.classes.len() as u32;
        let mut cs = Classes { v: vec![], exc0: n, owner: HashMap::new() };
        let exc_ix = |name: &str| {
            let name = if name == "IOError" { "OSError" } else { name };
            prelude::EXCEPTIONS.iter().position(|e| e.0 == name).map(|i| n + i as u32)
        };
        for (i, c) in m.classes.iter().enumerate() {
            let mut base = None;
            let (mut is_enum, mut nt) = (false, false);
            for b in &c.bases {
                match m.res(b) {
                    Some(Res::Class(k)) if (k as usize) < i => {
                        if base.is_some() {
                            diags.push(Diag::err("E301", b.span, "a class can have only one base class"));
                        }
                        base = Some(k)
                    }
                    _ => match dec_name(b) {
                        "Enum" | "IntEnum" | "StrEnum" => is_enum = true,
                        "NamedTuple" => nt = true,
                        "ABC" | "object" | "Protocol" | "" => {}
                        x => match exc_ix(x) {
                            Some(k) => base = Some(k),
                            None if m.classes.iter().any(|c| &*c.name == x) => diags.push(
                                Diag::err("E302", b.span, format!("`{x}` must be defined above `{}`", c.name)),
                            ),
                            None => diags.push(Diag::err("E303", b.span, format!("cannot inherit from `{x}`"))),
                        },
                    },
                }
            }
            let parent = base.and_then(|b: u32| cs.v.get(b as usize));
            let dataclass = c.is_dataclass() || nt;
            let mut fields = parent.map_or(vec![], |p| p.fields.clone());
            let mut init_fields = parent.map_or(vec![], |p| p.init_fields.clone());
            let is_exc = base.is_some_and(|b| b >= n) || parent.is_some_and(|p| p.is_exc);
            let is_enum = is_enum || parent.is_some_and(|p| p.is_enum);
            if is_exc && fields.is_empty() {
                fields.push("args".into());
            }
            if is_enum && fields.is_empty() {
                fields = vec!["name".into(), "value".into()];
            }
            let mut statics = vec![];
            let mut methods = HashMap::new();
            for f in &c.methods {
                let mut k = MKind::Normal;
                let mut skip = false;
                for d in &f.decorators {
                    match dec_name(d) {
                        "staticmethod" => k = MKind::Static,
                        "classmethod" => k = MKind::Class,
                        "property" => k = MKind::Property,
                        "setter" => {
                            diags.push(
                                Diag::err("E304", d.span, "property setters are not supported")
                                    .hint("add a method such as `set_x(self, v)`"),
                            );
                            skip = true
                        }
                        _ => {}
                    }
                }
                if skip {
                    continue;
                }
                cs.owner.insert(f.id, i as u32);
                methods.insert(f.name.clone(), (f.clone(), k));
                if let (Some(p), MKind::Normal) = (f.params.first(), k) {
                    self_fields(&f.body, &p.name, &mut fields);
                }
            }
            for f in &c.fields {
                if dataclass && f.ann.is_some() {
                    if !fields.contains(&f.name) {
                        fields.push(f.name.clone());
                    }
                    match init_fields.iter_mut().find(|x| x.name == f.name) {
                        Some(x) => *x = f.clone(),
                        None => init_fields.push(f.clone()),
                    }
                } else if let Some(d) = &f.default {
                    statics.push((f.name.clone(), d.clone()));
                } else if !fields.contains(&f.name) {
                    fields.push(f.name.clone());
                }
            }
            if let Some(b) = base {
                if b < n {
                    cs.v[b as usize].subclasses.push(i as u32);
                }
            }
            cs.v.push(ClassInfo {
                name: c.name.clone(),
                base,
                decl: Some(c.clone()),
                fields,
                init_fields,
                methods,
                statics,
                dataclass: dataclass || cs.v.get(base.unwrap_or(u32::MAX) as usize).is_some_and(|p| p.dataclass),
                frozen: c.dataclass_flag("frozen") || nt,
                ordered: c.dataclass_flag("order") || nt,
                is_enum,
                is_exc,
                subclasses: vec![],
            });
        }
        for (name, b) in prelude::EXCEPTIONS {
            cs.v.push(ClassInfo {
                name: (*name).into(),
                base: exc_ix(b),
                decl: None,
                fields: vec!["args".into()],
                init_fields: vec![],
                methods: HashMap::new(),
                statics: vec![],
                dataclass: false,
                frozen: false,
                ordered: false,
                is_enum: false,
                is_exc: true,
                subclasses: vec![],
            });
        }
        for i in 0..cs.v.len() {
            if let Some(b) = cs.v[i].base {
                if b >= n {
                    cs.v[b as usize].subclasses.push(i as u32);
                }
            }
        }
        cs
    }
    pub fn exc(&self, name: &str) -> u32 {
        let name = if name == "IOError" { "OSError" } else { name };
        self.exc0 + prelude::EXCEPTIONS.iter().position(|e| e.0 == name).unwrap_or(1) as u32
    }
    pub fn method(&self, mut c: u32, name: &str) -> Option<(Rc<Func>, MKind, u32)> {
        loop {
            let k = &self.v[c as usize];
            if let Some((f, m)) = k.methods.get(name) {
                return Some((f.clone(), *m, c));
            }
            c = k.base?;
        }
    }
    /// Class variable: defining class and index.
    pub fn static_var(&self, mut c: u32, name: &str) -> Option<(u32, usize)> {
        loop {
            let k = &self.v[c as usize];
            if let Some(i) = k.statics.iter().position(|s| &*s.0 == name) {
                return Some((c, i));
            }
            c = k.base?;
        }
    }
    pub fn is_sub(&self, mut c: u32, base: u32) -> bool {
        loop {
            if c == base {
                return true;
            }
            match self.v[c as usize].base {
                Some(b) => c = b,
                None => return false,
            }
        }
    }
    pub fn field(&self, c: u32, name: &str) -> Option<usize> {
        self.v[c as usize].fields.iter().position(|f| &**f == name)
    }
}
/// `field(default_factory=X)` in a dataclass body.
pub fn default_factory(e: &Expr) -> Option<&Expr> {
    match &e.k {
        EK::Call(f, _, kw) if dec_name(f) == "field" => kw.iter().find(|k| &*k.0 == "default_factory").map(|k| &k.1),
        _ => None,
    }
}
pub fn field_default(e: &Expr) -> Option<&Expr> {
    match &e.k {
        EK::Call(f, _, kw) if dec_name(f) == "field" => kw.iter().find(|k| &*k.0 == "default").map(|k| &k.1),
        _ => Some(e),
    }
}
