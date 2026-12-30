//! Class layout, shared by both engines.
use crate::ast::*;
use crate::prelude;
use crate::value::HashMap;
use std::rc::Rc;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum MKind {
    Normal,
    Static,
    Class,
    Property,
    /// Computed once, then stored on the object.
    Cached,
}

#[derive(Debug, Clone)]
pub struct ClassInfo {
    pub name: Rc<str>,
    /// `Outer.Inner`, or the plain name.
    pub qual: Rc<str>,
    pub base: Option<u32>,
    pub bases: Vec<u32>,
    /// This class and everything it inherits from, in lookup order.
    pub mro: Vec<u32>,
    /// The built-in type it extends, such as `dict` or `str`.
    pub mixin: Option<&'static str>,
    pub named_tuple: bool,
    pub setters: HashMap<Rc<str>, Rc<Func>>,
    pub abstracts: Vec<Rc<str>>,
    /// Only the names in `__slots__` can be set.
    pub slots: bool,
    pub no_eq: bool,
    /// Why this class only runs on the exact engine.
    pub odd: Option<&'static str>,
    /// So unusual that the checker does not know what its objects can do either.
    pub opaque: bool,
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
    /// Setting a declared field does that and nothing else.
    pub simple_set: bool,
}

#[derive(Clone)]
pub struct Classes {
    pub v: Vec<ClassInfo>,
    /// First built-in exception class.
    pub exc0: u32,
    /// function id -> class that defines it
    pub owner: HashMap<u32, u32>,
}

pub fn dec_name(d: &Expr) -> &str {
    match &d.k {
        EK::Name(n, _) => n,
        EK::Attr(_, n) => n,
        EK::Call(f, ..) => dec_name(f),
        _ => "",
    }
}

const MIXINS: [&str; 13] =
    ["int", "float", "str", "bytes", "list", "tuple", "dict", "set", "frozenset", "type", "deque", "defaultdict", "OrderedDict"];
/// Methods whose meaning the native compiler does not know.
const ODD_METHODS: [&str; 13] = [
    "__new__", "__getattr__", "__getattribute__", "__setattr__", "__delattr__", "__get__", "__set__", "__set_name__", "__init_subclass__",
    "__class_getitem__", "__format__", "__del__", "__missing__",
];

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
        let m_len = m.user_len;
        let mut cs = Classes { v: vec![], exc0: n, owner: HashMap::default() };
        let exc_ix = |name: &str| {
            let name = if name == "IOError" { "OSError" } else { name };
            prelude::EXCEPTIONS.iter().position(|e| e.0 == name).map(|i| n + i as u32)
        };
        for (i, c) in m.classes.iter().enumerate() {
            let mut bases: Vec<u32> = vec![];
            let mut mixin = None;
            let mut odd = None;
            let mut opaque = c.span.s >= m_len;
            let (mut is_enum, mut nt) = (false, false);
            for b in &c.bases {
                let b = if let EK::Index(b, _) = &b.k { b } else { b };
                match m.res(b) {
                    Some(Res::Class(k)) if (k as usize) < i => bases.push(k),
                    _ => match dec_name(b) {
                        "Enum" | "Flag" => is_enum = true,
                        "IntEnum" | "IntFlag" => (is_enum, mixin) = (true, Some("int")),
                        "StrEnum" => (is_enum, mixin) = (true, Some("str")),
                        "NamedTuple" => nt = true,
                        "ABC" | "object" | "Protocol" | "Generic" | "" => {}
                        "TypedDict" | "UserDict" => mixin = Some("dict"),
                        "UserList" => mixin = Some("list"),
                        x => match (exc_ix(x), MIXINS.iter().find(|m| **m == x)) {
                            (Some(k), _) => bases.push(k),
                            (_, Some(m)) => mixin = Some(*m),
                            _ if m.classes.iter().any(|c| &*c.name == x) => diags.push(
                                Diag::err("E302", b.span, format!("`{x}` must be defined above `{}`", c.name)),
                            ),
                            _ if prelude::TYPE_NAMES.contains(&x) => {}
                            _ => diags.push(Diag::err("E303", b.span, format!("cannot inherit from `{x}`"))),
                        },
                    },
                }
            }
            if bases.len() > 1 {
                odd = Some("a class has several base classes");
                opaque = true;
            }
            for b in &bases {
                if let Some(p) = cs.v.get(*b as usize) {
                    mixin = mixin.or(p.mixin);
                    odd = odd.or(p.odd);
                    opaque |= p.opaque;
                    is_enum |= p.is_enum;
                }
            }
            if mixin.is_some() {
                odd = Some("a class extends a built-in type");
                opaque = true;
            }
            let base = bases.first().copied();
            let mro = cs.merge(i as u32, &bases);
            if !c.inner.is_empty() || !c.also.is_empty() || c.slot.get() != Res::Unresolved {
                odd = Some("a class is defined inside a function or class");
                opaque = true;
            }
            let parent = base.and_then(|b: u32| cs.v.get(b as usize));
            let dataclass = c.is_dataclass() || nt;
            let mut fields = parent.map_or(vec![], |p| p.fields.clone());
            let own = fields.len();
            let mut init_fields = parent.map_or(vec![], |p| p.init_fields.clone());
            for b in bases.iter().skip(1) {
                let Some(p) = cs.v.get(*b as usize) else { continue };
                for f in &p.fields {
                    if !fields.contains(f) {
                        fields.push(f.clone())
                    }
                }
                for f in &p.init_fields {
                    if !init_fields.iter().any(|x| x.name == f.name) {
                        init_fields.push(f.clone())
                    }
                }
            }
            let named_tuple = nt || parent.is_some_and(|p| p.named_tuple);
            let is_exc = bases.iter().any(|b| *b >= n || cs.v.get(*b as usize).is_some_and(|p| p.is_exc));
            if is_exc && !fields.iter().any(|f| &**f == "args") {
                fields.insert(0, "args".into());
            }
            if is_enum && fields.is_empty() {
                fields = vec!["name".into(), "value".into()];
            }
            let mut statics = vec![];
            let mut methods: HashMap<Rc<str>, (Rc<Func>, MKind)> = HashMap::default();
            let mut setters = bases.iter().filter_map(|b| cs.v.get(*b as usize)).fold(HashMap::default(), |mut a: HashMap<_, _>, p| {
                a.extend(p.setters.iter().map(|(k, v)| (k.clone(), v.clone())));
                a
            });
            let mut abstracts: Vec<Rc<str>> = bases.iter().filter_map(|b| cs.v.get(*b as usize)).flat_map(|p| p.abstracts.clone()).collect();
            for f in &c.methods {
                let mut k = MKind::Normal;
                let mut skip = false;
                abstracts.retain(|a| *a != f.name);
                for d in &f.decorators {
                    match dec_name(d) {
                        "staticmethod" => k = MKind::Static,
                        "classmethod" => k = MKind::Class,
                        "property" => k = MKind::Property,
                        "setter" | "deleter" => {
                            if dec_name(d) == "setter" {
                                setters.insert(f.name.clone(), f.clone());
                            }
                            cs.owner.insert(f.id, i as u32);
                            odd = Some("a class has a property setter");
                            skip = true
                        }
                        "cached_property" => {
                            k = MKind::Cached;
                            odd = Some("a class has a cached property");
                        }
                        "abstractmethod" | "abstractproperty" => abstracts.push(f.name.clone()),
                        "override" | "final" | "overload" | "cache" | "lru_cache" => {}
                        _ => {
                            odd = Some("a method has a custom decorator");
                            opaque = true;
                        }
                    }
                }
                if skip {
                    continue;
                }
                cs.owner.insert(f.id, i as u32);
                if f.wrapped.get() {
                    // The decorated function is an ordinary class variable.
                    statics.push((f.name.clone(), Expr { k: EK::None, span: f.span }));
                    odd = Some("a method has a custom decorator");
                    opaque = true;
                    continue;
                }
                methods.insert(f.name.clone(), (f.clone(), k));
                if ODD_METHODS.contains(&&*f.name) {
                    odd = Some("a class defines a method only the exact engine supports");
                    opaque |= !matches!(&*f.name, "__format__" | "__del__" | "__setattr__" | "__delattr__" | "__init_subclass__" | "__class_getitem__");
                }
                if let (Some(p), MKind::Normal) = (f.params.first(), k) {
                    if !named_tuple {
                        self_fields(&f.body, &p.name, &mut fields);
                    }
                }
            }
            for f in setters.values() {
                self_fields(&f.body, &f.params[0].name, &mut fields);
            }
            // A property hides a field of the same name.
            fields.retain(|f| !methods.get(f).is_some_and(|m| m.1 == MKind::Property) || is_exc && &**f == "args");
            for (new, old) in &c.also {
                if let Some(m) = methods.get(old).cloned() {
                    methods.insert(new.clone(), m);
                }
            }
            for f in &c.fields {
                if f.ann.as_ref().is_some_and(|a| dec_name(a) == "KW_ONLY") {
                    odd = Some("a dataclass has keyword-only fields");
                    continue;
                }
                let class_var = f.ann.as_ref().is_some_and(|a| dec_name(if let EK::Index(b, _) = &a.k { b } else { a }) == "ClassVar");
                if &*f.name == "__slots__" {
                    if let Some(Expr { k: EK::Tuple(v) | EK::List(v), .. }) = &f.default {
                        for x in v {
                            if let EK::Str(n) = &x.k {
                                if !fields.contains(n) {
                                    fields.push(n.clone())
                                }
                            }
                        }
                    }
                }
                abstracts.retain(|a| *a != f.name);
                let f_name = f.name.clone();
                if dataclass && f.ann.is_some() && !class_var {
                    if let Some(Expr { k: EK::Call(g, _, kw), .. }) = &f.default {
                        if dec_name(g) == "field" {
                            let set = |f: &Func| f.body.iter().any(|s| matches!(&s.k, SK::Assign(t, _) if t.iter().any(|t| matches!(&t.k, EK::Attr(_, n) if *n == f_name))));
                            let ok = match field_opts(&f.default) {
                                Some(o) => o.init || kw.iter().any(|k| k.0.starts_with("default")) || c.methods.iter().any(|m| &*m.name == "__post_init__" && set(m)),
                                None => false,
                            };
                            if !ok {
                                odd = Some("a dataclass field has unusual options");
                            }
                        }
                    }
                    let init_var = f.ann.as_ref().is_some_and(|a| dec_name(if let EK::Index(b, _) = &a.k { b } else { a }) == "InitVar");
                    if init_var {
                        odd = Some("a dataclass has an InitVar");
                    }
                    if !fields.contains(&f.name) && !init_var {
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
            let name: Rc<str> = match c.name.split_once("__") {
                Some((m, n)) if !m.is_empty() && !n.is_empty() && c.span.s >= m_len => n.into(),
                _ => c.shown.clone().unwrap_or_else(|| c.name.clone()),
            };
            abstracts.sort();
            abstracts.dedup();
            if opaque {
                odd = odd.or(Some("it uses a library class only the exact engine has"));
            }
            // Declared fields come in the order written, before those only a method sets.
            if dataclass {
                let mut rest = fields.split_off(own);
                rest.sort_by_key(|n| init_fields.iter().position(|f| f.name == *n).unwrap_or(usize::MAX));
                fields.extend(rest);
            }
            if let Some(f) = c.fields.iter().find(|f| &*f.name == "__slots__") {
                let named: Vec<Rc<str>> = match f.default.as_ref().map(|d| &d.k) {
                    Some(EK::Tuple(v) | EK::List(v)) => v.iter().filter_map(|x| if let EK::Str(n) = &x.k { Some(n.clone()) } else { None }).collect(),
                    _ => vec![],
                };
                let inherited = |n: &Rc<str>| bases.iter().any(|b| cs.v.get(*b as usize).is_some_and(|p| p.fields.contains(n)));
                if fields.iter().any(|n| !named.contains(n) && !inherited(n)) {
                    odd = odd.or(Some("a class sets something its `__slots__` leaves out"));
                }
            }
            let slots = c.fields.iter().any(|f| &*f.name == "__slots__") && bases.iter().all(|b| cs.v.get(*b as usize).is_some_and(|p| p.slots));
            cs.v.push(ClassInfo {
                qual: if c.span.s >= m_len || c.shown.is_some() { name.clone() } else { c.qual.borrow().clone() },
                name,
                bases,
                mro,
                mixin,
                named_tuple,
                setters,
                abstracts,
                slots,
                no_eq: c.decorators.iter().any(|d| matches!(&d.k, EK::Call(_, _, kw) if kw.iter().any(|(k, v)| &**k == "eq" && matches!(v.k, EK::Bool(false))))),
                odd,
                opaque,
                base,
                decl: Some(c.clone()),
                fields,
                init_fields,
                methods,
                statics,
                dataclass: dataclass || cs.v.get(base.unwrap_or(u32::MAX) as usize).is_some_and(|p| p.dataclass),
                frozen: c.dataclass_flag("frozen") || named_tuple,
                ordered: c.dataclass_flag("order") || named_tuple,
                is_enum,
                is_exc,
                subclasses: vec![],
                simple_set: false,
            });
        }
        for (name, b) in prelude::EXCEPTIONS {
            cs.v.push(ClassInfo {
                name: (*name).into(),
                qual: (*name).into(),
                bases: exc_ix(b).into_iter().collect(),
                mro: vec![],
                mixin: None,
                named_tuple: false,
                setters: HashMap::default(),
                abstracts: vec![],
                slots: false,
                no_eq: false,
                odd: None,
                opaque: false,
                base: exc_ix(b),
                decl: None,
                fields: vec!["args".into()],
                init_fields: vec![],
                methods: HashMap::default(),
                statics: vec![],
                dataclass: false,
                frozen: false,
                ordered: false,
                is_enum: false,
                is_exc: true,
                subclasses: vec![],
                simple_set: false,
            });
        }
        for i in n as usize..cs.v.len() {
            let mut k = Some(i as u32);
            while let Some(c) = k {
                cs.v[i].mro.push(c);
                k = cs.v[c as usize].base;
            }
        }
        // The built-in exceptions were not in place yet when the program's own classes were laid out.
        for i in 0..n as usize {
            let own: Vec<u32> = std::mem::take(&mut cs.v[i].mro);
            let mut full: Vec<u32> = own.iter().copied().filter(|c| *c < n).collect();
            for c in own.into_iter().filter(|c| *c >= n) {
                for e in cs.v[c as usize].mro.clone() {
                    full.retain(|x| *x != e);
                    full.push(e);
                }
            }
            cs.v[i].mro = full;
        }
        for i in 0..cs.v.len() {
            cs.v[i].simple_set = !cs.v[i].is_enum
                && cs.v[i].mro.iter().map(|k| &cs.v[*k as usize]).all(|c| !c.frozen && c.setters.is_empty() && c.statics.is_empty() && !c.methods.contains_key("__setattr__"));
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
    /// C3 order: each class before its parents, parents in the order given.
    pub fn merge(&self, me: u32, bases: &[u32]) -> Vec<u32> {
        let mut lists: Vec<Vec<u32>> =
            bases.iter().map(|b| self.v.get(*b as usize).map_or(vec![*b], |k| k.mro.clone())).chain([bases.to_vec()]).collect();
        let mut out = vec![me];
        loop {
            lists.retain(|l| !l.is_empty());
            if lists.is_empty() {
                return out;
            }
            let next = lists.iter().map(|l| l[0]).find(|h| !lists.iter().any(|l| l[1..].contains(h))).unwrap_or(lists[0][0]);
            out.push(next);
            lists.iter_mut().for_each(|l| l.retain(|x| *x != next));
        }
    }
    pub fn method(&self, c: u32, name: &str) -> Option<(Rc<Func>, MKind, u32)> {
        self.v[c as usize].mro.iter().find_map(|k| self.v[*k as usize].methods.get(name).map(|(f, m)| (f.clone(), *m, *k)))
    }
    pub fn has(&self, c: u32, name: &str) -> bool {
        self.v[c as usize].mro.iter().any(|k| self.v[*k as usize].methods.contains_key(name))
    }
    /// What positional patterns such as `case Point(x, y)` refer to.
    pub fn match_args(&self, c: u32) -> Vec<Rc<str>> {
        if let Some((k, i)) = self.static_var(c, "__match_args__") {
            if let EK::Tuple(v) | EK::List(v) = &self.v[k as usize].statics[i].1.k {
                return v.iter().filter_map(|x| if let EK::Str(s) = &x.k { Some((**s).into()) } else { None }).collect();
            }
        }
        self.v[c as usize].init_fields.iter().map(|f| f.name.clone()).collect()
    }
    /// Class variable: defining class and index.
    pub fn static_var(&self, c: u32, name: &str) -> Option<(u32, usize)> {
        self.v[c as usize].mro.iter().find_map(|k| self.v[*k as usize].statics.iter().rposition(|s| &*s.0 == name).map(|i| (*k, i)))
    }
    pub fn is_sub(&self, c: u32, base: u32) -> bool {
        c == base || self.v[c as usize].mro.contains(&base)
    }
    pub fn field(&self, c: u32, name: &str) -> Option<usize> {
        let f = &self.v[c as usize].fields;
        let first = name.as_bytes().first();
        f.iter().position(|f| std::ptr::eq(&**f, name)).or_else(|| f.iter().position(|f| f.len() == name.len() && f.as_bytes().first() == first && &**f == name))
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

/// What `field(...)` says about a dataclass field.
#[derive(Clone, Copy)]
pub struct FieldOpts {
    pub init: bool,
    pub repr: bool,
    pub compare: bool,
}
/// `None` when an option is not a plain `True` or `False`, or not one compiled code knows.
pub fn field_opts(d: &Option<Expr>) -> Option<FieldOpts> {
    let mut o = FieldOpts { init: true, repr: true, compare: true };
    let Some(Expr { k: EK::Call(g, _, kw), .. }) = d else { return Some(o) };
    if dec_name(g) != "field" {
        return Some(o);
    }
    for (k, v) in kw {
        match (&**k, &v.k) {
            ("default" | "default_factory" | "metadata" | "doc", _) => {}
            ("init", EK::Bool(b)) => o.init = *b,
            ("repr", EK::Bool(b)) => o.repr = *b,
            ("compare", EK::Bool(b)) => o.compare = *b,
            ("kw_only", EK::Bool(false)) => {}
            _ => return None,
        }
    }
    Some(o)
}
