//! Objects, classes and attributes in the exact engine.
use crate::ast::*;
use crate::classes::*;
use crate::interp::{Frame, Interp, R};
use crate::value::*;
use std::cell::RefCell;
use std::rc::Rc;

/// What the parts of a dataclass field say.
#[derive(Clone)]
pub struct FieldInfo {
    pub default: Option<V>,
    pub factory: Option<V>,
    pub init: bool,
    pub repr: bool,
    pub compare: bool,
    pub kw_only: bool,
    /// `InitVar`: passed on to `__post_init__`, not stored.
    pub init_var: bool,
}
enum Init {
    User(Rc<Func>, u32),
    Data,
    None,
}
fn fv(f: FnV) -> V {
    V::Fn(Rc::new(f))
}
pub fn type_v(n: &str) -> V {
    fv(FnV::Builtin(n.into()))
}
pub fn list_and(v: &[String]) -> String {
    match v {
        [] => String::new(),
        [a] => a.clone(),
        [a, b] => format!("{a} and {b}"),
        _ => format!("{}, and {}", v[..v.len() - 1].join(", "), v[v.len() - 1]),
    }
}

impl Interp {
    pub fn is_exc(&self, v: &V, name: &str) -> bool {
        matches!(v, V::Obj(o) if self.cs.is_sub(o.class, self.cs.exc(name)))
    }
    pub fn class_v(&self, c: u32) -> V {
        self.classes[c as usize].clone()
    }
    /// `type(v)`
    pub fn class_of(&self, v: &V) -> V {
        match v {
            V::Obj(o) => self.class_v(o.class),
            V::Fn(f) => match &**f {
                FnV::Class(c) => match self.meta(*c) {
                    Some(m) => self.class_v(m),
                    None => type_v("type"),
                },
                FnV::Object => type_v("object"),
                _ => type_v(&self.type_name(v)),
            },
            V::Dict(d) if d.kind != DK::Plain => type_v(&format!("collections.{}", self.type_name(v))),
            V::List(l) if l.deque => type_v("collections.deque"),
            v => type_v(&self.type_name(v)),
        }
    }
    /// The built-in value behind an object, for classes that extend `dict`, `str` and so on.
    pub fn inner(&self, v: &V) -> Option<V> {
        let V::Obj(o) = v else { return None };
        let c = &self.cs.v[o.class as usize];
        if c.named_tuple {
            return Some(tuple(o.f.borrow()[..c.init_fields.len()].to_vec()));
        }
        c.mixin?;
        if c.is_enum {
            return Some(o.f.borrow()[1].clone());
        }
        o.x.borrow().iter().find(|k| &*k.0 == ".").map(|k| k.1.clone())
    }
    /// Members of an enum, without aliases.
    pub fn members(&self, c: u32) -> Vec<V> {
        let mut out: Vec<V> = vec![];
        for v in &self.statics[c as usize] {
            if matches!(v, V::Obj(o) if o.class == c) && !out.iter().any(|x| same(x, v)) {
                out.push(v.clone())
            }
        }
        out
    }
    pub fn meta(&self, c: u32) -> Option<u32> {
        self.cs.v[c as usize].mro.iter().find_map(|k| {
            let d = self.cs.v[*k as usize].decl.as_ref()?;
            let e = &d.kw.iter().find(|k| &*k.0 == "metaclass")?.1;
            match self.m.res(e) {
                Some(Res::Class(k)) => Some(k),
                _ => None,
            }
        })
    }
    /// Variables a method uses from the function its class was defined in.
    pub fn mfree(&self, c: u32, f: &Func) -> Rc<Vec<V>> {
        if self.cfree.is_empty() {
            return self.nothing.clone();
        }
        self.cfree.get(&(c, f.id)).cloned().unwrap_or_else(|| self.nothing.clone())
    }
    fn bound(&self, c: u32, f: Rc<Func>, me: Option<V>) -> V {
        let free = self.mfree(c, &f);
        fv(FnV::User { f, free, bound: me, defs: self.nothing.clone() })
    }

    /// A class variable, seen from the class itself.
    fn class_attr(&self, c: u32, n: &str) -> Option<V> {
        for k in &self.cs.v[c as usize].mro {
            if !self.cattrs.is_empty() {
                if let Some(v) = self.cattrs.get(&(*k, n.into())) {
                    return Some(v.clone());
                }
            }
            if let Some(i) = self.cs.v[*k as usize].statics.iter().rposition(|s| &*s.0 == n) {
                match &self.statics[*k as usize][i] {
                    V::Undef => {}
                    v => return Some(v.clone()),
                }
            }
        }
        None
    }
    fn own_attr(&self, o: &ObjO, n: &str) -> Option<V> {
        if let Some(i) = self.cs.field(o.class, n) {
            match &o.f.borrow()[i] {
                V::Undef => {}
                v => return Some(v.clone()),
            }
        }
        o.x.borrow().iter().find(|k| &*k.0 == n && n != ".").map(|k| k.1.clone())
    }
    fn is_desc(&self, v: &V, m: &str) -> bool {
        matches!(v, V::Obj(o) if self.cs.has(o.class, m))
    }
    /// A class variable read through an instance: functions become methods.
    fn bind(&mut self, x: V, me: &V, cls: u32, sp: Span) -> R<V> {
        match &x {
            V::Fn(f) => Ok(match &**f {
                FnV::User { f, free, bound: None, defs } => {
                    fv(FnV::User { f: f.clone(), free: free.clone(), bound: Some(me.clone()), defs: defs.clone() })
                }
                FnV::Memo(..) => fv(FnV::Partial(x.clone(), vec![me.clone()], vec![])),
                FnV::Desc(0, g) => return self.call(&g.clone(), vec![me.clone()], vec![], sp),
                FnV::Desc(1, g) => fv(FnV::Partial(g.clone(), vec![self.class_v(cls)], vec![])),
                FnV::Desc(_, g) => g.clone(),
                _ => x,
            }),
            V::Obj(_) if self.is_desc(&x, "__get__") => {
                let c = self.class_v(cls);
                self.method(&x, "__get__", vec![me.clone(), c], vec![], sp)
            }
            _ => Ok(x),
        }
    }

    pub fn attr(&mut self, v: &V, n: &str, sp: Span) -> R<V> {
        match self.attr_opt(v, n, sp)? {
            Some(x) => Ok(x),
            None => {
                let m = match v {
                    V::Fn(f) => match &**f {
                        FnV::Class(c) => format!("type object '{}' has no attribute '{n}'", self.cs.v[*c as usize].name),
                        FnV::Super(_, _, None) => format!("'super' object has no attribute '{n}'"),
                        FnV::Builtin(b) if self.is_type(b) => format!("type object '{b}' has no attribute '{n}'"),
                        _ => format!("'{}' object has no attribute '{n}'", self.type_name(v)),
                    },
                    _ => format!("'{}' object has no attribute '{n}'", self.type_name(v)),
                };
                self.err("AttributeError", m, sp)
            }
        }
    }
    pub fn attr_opt(&mut self, v: &V, n: &str, sp: Span) -> R<Option<V>> {
        match v {
            V::Obj(o) => {
                if let Some(x) = self.obj_attr(v, o, n, sp)? {
                    return Ok(Some(x));
                }
                if self.cs.has(o.class, "__getattr__") {
                    return self.method(v, "__getattr__", vec![s(n)], vec![], sp).map(Some);
                }
                Ok(None)
            }
            V::Fn(f) => self.fn_attr(v, &f.clone(), n, sp),
            _ => {
                if let Some(x) = self.value_attr(v, n) {
                    return Ok(Some(x));
                }
                if self.knows(v, n) {
                    return Ok(Some(fv(FnV::Method(v.clone(), n.into()))));
                }
                Ok(None)
            }
        }
    }
    fn obj_attr(&mut self, v: &V, o: &Rc<ObjO>, n: &str, sp: Span) -> R<Option<V>> {
        let c = o.class;
        if let Some(i) = self.cs.field(c, n) {
            let x = o.f.borrow()[i].clone();
            if !matches!(x, V::Undef) {
                return Ok(Some(x));
            }
        }
        let found = self.cs.method(c, n);
        if let Some((f, MKind::Property, k)) = &found {
            let free = self.mfree(*k, f);
            return self.call_user(f, &free, vec![v.clone()], vec![], sp).map(Some);
        }
        let st = self.class_attr(c, n);
        if let Some(d) = &st {
            let data = self.is_desc(d, "__set__") || matches!(d, V::Fn(f) if matches!(**f, FnV::Desc(0, _)));
            if data {
                return self.bind(d.clone(), v, c, sp).map(Some);
            }
        }
        if let Some(x) = self.own_attr(o, n) {
            return Ok(Some(x));
        }
        if let Some((f, k, kc)) = found {
            let me = match k {
                MKind::Static => None,
                MKind::Class => Some(self.class_v(c)),
                MKind::Cached => {
                    let free = self.mfree(kc, &f);
                    let x = self.call_user(&f, &free, vec![v.clone()], vec![], sp)?;
                    o.x.borrow_mut().push((n.into(), x.clone()));
                    return Ok(Some(x));
                }
                _ => Some(v.clone()),
            };
            return Ok(Some(self.bound(kc, f, me)));
        }
        if let Some(x) = st {
            return self.bind(x, v, c, sp).map(Some);
        }
        let ci = self.cs.v[c as usize].clone();
        Ok(Some(match n {
            "__class__" => self.class_v(c),
            "__dict__" => {
                let mut d = Dict::default();
                for (f, x) in ci.fields.iter().zip(o.f.borrow().iter()) {
                    if !matches!(x, V::Undef) {
                        d.insert(s(&**f), x.clone())
                    }
                }
                o.x.borrow().iter().filter(|k| &*k.0 != ".").for_each(|(k, x)| d.insert(s(&**k), x.clone()));
                dict(d)
            }
            "__doc__" => ci.decl.and_then(|d| d.doc.clone()).map_or(V::None, |d| s(&*d.0)),
            "__module__" => s(self.name),
            "__cause__" | "__context__" | "__traceback__" if ci.is_exc => V::None,
            "__notes__" if ci.is_exc => return Ok(None),
            "value" if self.is_exc(v, "StopIteration") => match &o.f.borrow()[0] {
                V::Tuple(t) => t.first().cloned().unwrap_or(V::None),
                _ => V::None,
            },
            "code" if self.is_exc(v, "SystemExit") => match &o.f.borrow()[0] {
                V::Tuple(t) => t.first().cloned().unwrap_or(V::None),
                _ => V::None,
            },
            "errno" | "strerror" | "filename" if self.is_exc(v, "OSError") => match &o.f.borrow()[0] {
                V::Tuple(t) if t.len() > 1 => t.get(["errno", "strerror", "filename"].iter().position(|x| *x == n).unwrap()).cloned().unwrap_or(V::None),
                // Raised by the host as `[Errno 2] No such file or directory: 'x'`.
                V::Tuple(t) if t.len() == 1 => {
                    let parts = match &t[0] {
                        V::Str(t) => t.s.strip_prefix("[Errno ").and_then(|t| t.split_once("] ")).map(|(k, m)| (k.parse().unwrap_or(0), m.to_string())),
                        _ => None,
                    };
                    let Some((k, m)) = parts else { return Ok(Some(V::None)) };
                    let (what, file) = m.rsplit_once(": ").map_or((&*m, None), |(a, b)| (a, Some(b.trim_matches(['\'', '"']))));
                    match n {
                        "errno" => V::Int(k),
                        "strerror" => s(what),
                        _ => file.map_or(V::None, s),
                    }
                }
                _ => V::None,
            },
            "_value_" if ci.is_enum => o.f.borrow()[1].clone(),
            "_name_" if ci.is_enum => o.f.borrow()[0].clone(),
            "_fields" if ci.named_tuple => tuple(ci.init_fields.iter().map(|f| s(&*f.name)).collect()),
            "default_factory" => return Ok(None),
            _ if self.native_method(&ci, n) => fv(FnV::Super(u32::MAX, v.clone(), Some(n.into()))),
            _ => match self.inner(v) {
                Some(x) => match self.attr_opt(&x, n, sp)? {
                    Some(x) => x,
                    None => return Ok(None),
                },
                None => return Ok(None),
            },
        }))
    }
    /// Methods every object, exception or named tuple has without defining them.
    fn native_method(&self, c: &ClassInfo, n: &str) -> bool {
        matches!(n, "__str__" | "__repr__" | "__eq__" | "__ne__" | "__hash__" | "__setattr__" | "__getattribute__" | "__delattr__" | "__format__" | "__init__" | "__dir__" | "__sizeof__")
            || c.is_exc && matches!(n, "with_traceback" | "add_note")
            || c.named_tuple && matches!(n, "_asdict" | "_replace")
            || c.dataclass && c.ordered && matches!(n, "__lt__" | "__le__" | "__gt__" | "__ge__")
    }

    fn fn_attr(&mut self, v: &V, f: &Rc<FnV>, n: &str, sp: Span) -> R<Option<V>> {
        if let Some((_, a)) = self.fattrs.get(&(Rc::as_ptr(f) as usize)) {
            if let Some(x) = a.iter().find(|x| &*x.0 == n) {
                return Ok(Some(x.1.clone()));
            }
        }
        Ok(Some(match &**f {
            FnV::Class(c) => {
                let c = *c;
                let ci = self.cs.v[c as usize].clone();
                match n {
                    "__name__" => return Ok(Some(s(&*ci.name))),
                    "__qualname__" => return Ok(Some(s(&*ci.qual))),
                    "__doc__" => return Ok(Some(ci.decl.and_then(|d| d.doc.clone()).map_or(V::None, |d| s(&*d.0)))),
                    "__module__" => return Ok(Some(s(if ci.decl.is_some() { "__main__" } else { "builtins" }))),
                    _ => {}
                }
                if let Some(x) = self.class_attr(c, n) {
                    return Ok(Some(match &x {
                        V::Fn(g) => match &**g {
                            FnV::Desc(1, g) => fv(FnV::Partial(g.clone(), vec![v.clone()], vec![])),
                            FnV::Desc(2, g) => g.clone(),
                            _ => x,
                        },
                        V::Obj(_) if self.is_desc(&x, "__get__") => return self.method(&x, "__get__", vec![V::None, v.clone()], vec![], sp).map(Some),
                        _ => x,
                    }));
                }
                if let Some((f, k, kc)) = self.cs.method(c, n) {
                    if k == MKind::Property || k == MKind::Cached {
                        let g = self.bound(kc, f, None);
                        return Ok(Some(fv(FnV::Desc(0, g))));
                    }
                    let me = (k == MKind::Class || matches!(n, "__init_subclass__" | "__class_getitem__")).then(|| v.clone());
                    return Ok(Some(self.bound(kc, f, me)));
                }
                if let Some(m) = self.meta(c) {
                    if let Some((f, k, kc)) = self.cs.method(m, n) {
                        if k == MKind::Property {
                            let free = self.mfree(kc, &f);
                            return self.call_user(&f, &free, vec![v.clone()], vec![], sp).map(Some);
                        }
                        return Ok(Some(self.bound(kc, f, Some(v.clone()))));
                    }
                    if let Some(x) = self.class_attr(m, n) {
                        return Ok(Some(x));
                    }
                }
                match n {
                    "__class__" => self.class_of(v),
                    "__mro__" => {
                        let mut v: Vec<V> = ci.mro.iter().map(|k| self.class_v(*k)).collect();
                        v.extend(ci.mixin.map(type_v));
                        v.push(type_v("object"));
                        tuple(v)
                    }
                    "__bases__" => {
                        let mut v: Vec<V> = ci.bases.iter().map(|k| self.class_v(*k)).collect();
                        v.extend(ci.mixin.map(type_v));
                        if v.is_empty() {
                            v.push(type_v("object"))
                        }
                        tuple(v)
                    }
                    "__base__" => ci.base.map_or(type_v("object"), |b| self.class_v(b)),
                    "__members__" if ci.is_enum => {
                        let mut d = Dict::default();
                        for (n, v) in ci.statics.iter().zip(&self.statics[c as usize]) {
                            if matches!(v, V::Obj(o) if o.class == c) {
                                d.insert(s(&*n.0), v.clone())
                            }
                        }
                        dict(d)
                    }
                    "_fields" if ci.named_tuple => tuple(ci.init_fields.iter().map(|f| s(&*f.name)).collect()),
                    "_field_defaults" if ci.named_tuple => {
                        let mut d = Dict::default();
                        for f in &ci.init_fields {
                            if let Some(x) = self.field_info(c, &f.name).default {
                                d.insert(s(&*f.name), x)
                            }
                        }
                        dict(d)
                    }
                    "__annotations__" => {
                        let mut d = Dict::default();
                        for f in ci.decl.iter().flat_map(|d| d.fields.iter()) {
                            if let Some(a) = &f.ann {
                                let t = self.ann_value(a);
                                d.insert(s(&*f.name), t)
                            }
                        }
                        dict(d)
                    }
                    "__match_args__" => tuple(self.cs.match_args(c).iter().map(|n| s(&**n)).collect()),
                    "__abstractmethods__" => {
                        let mut d = Dict::default();
                        ci.abstracts.iter().for_each(|a| d.insert(s(&**a), V::None));
                        V::Set(Rc::new(SetO { d: RefCell::new(d), frozen: true }))
                    }
                    "__dataclass_fields__" if ci.dataclass => {
                        let mut d = Dict::default();
                        ci.init_fields.iter().for_each(|f| d.insert(s(&*f.name), s(&*f.name)));
                        dict(d)
                    }
                    "__dict__" => {
                        let mut d = Dict::default();
                        for k in ci.decl.iter().flat_map(|d| d.methods.iter()) {
                            d.insert(s(&*k.name), self.bound(c, k.clone(), None))
                        }
                        for (n, v) in ci.statics.iter().zip(&self.statics[c as usize]) {
                            d.insert(s(&*n.0), v.clone())
                        }
                        dict(d)
                    }
                    "__subclasses__" | "mro" | "_make" => fv(FnV::Super(u32::MAX, v.clone(), Some(n.into()))),
                    _ if ci.is_exc || matches!(n, "__init__" | "__new__" | "__str__" | "__repr__" | "__setattr__" | "__eq__" | "__hash__" | "__getattribute__" | "__delattr__") => {
                        if ci.is_exc && !matches!(n, "__init__" | "__new__" | "__str__" | "__repr__") {
                            return Ok(None);
                        }
                        fv(FnV::Builtin(format!("object.{n}").into()))
                    }
                    _ => {
                        if let (Some(x), false) = (self.field_default(c, n), ci.named_tuple) {
                            return Ok(Some(x));
                        }
                        return match ci.mixin {
                            Some(m) => self.fn_attr(v, &Rc::new(FnV::Builtin(m.into())), n, sp),
                            None => Ok(None),
                        };
                    }
                }
            }
            FnV::Super(k, me, None) => {
                let (k, me) = (*k, me.clone());
                return self.super_attr(k, &me, n, sp);
            }
            FnV::User { f, bound, .. } => match n {
                "__name__" => s(&*f.name),
                "__qualname__" => s(self.qual(f)),
                "__doc__" => f.doc.as_ref().map_or(V::None, |d| s(clean_doc(&d.0))),
                "__module__" => s("__main__"),
                "__self__" => match bound {
                    Some(b) => b.clone(),
                    None => return Ok(None),
                },
                "__func__" => self.bound(0, f.clone(), None),
                "__dict__" => dict(Dict::default()),
                "__defaults__" => {
                    let FnV::User { defs, .. } = &**v_fn(v) else { unreachable!() };
                    let d: Vec<V> = defs.iter().filter(|v| !matches!(v, V::Undef)).cloned().collect();
                    if d.is_empty() { V::None } else { tuple(d) }
                }
                "__tw_sig__" => {
                    let FnV::User { defs, .. } = &**v_fn(v) else { unreachable!() };
                    let mut o = vec![];
                    let mut star = false;
                    for (i, p) in f.params.iter().enumerate() {
                        if i == 0 && bound.is_some() {
                            continue;
                        }
                        let kind = if p.star { 2 } else if p.dstar { 4 } else if p.kwonly || star { 3 } else { 1 };
                        star |= p.star;
                        let d = defs.get(i).filter(|v| !matches!(v, V::Undef)).cloned();
                        let t = p.ann.as_ref().map(|a| self.ann_value(a));
                        o.push(tuple(vec![s(&*p.name), V::Int(kind), V::Bool(d.is_some()), d.unwrap_or(V::None), V::Bool(t.is_some()), t.unwrap_or(V::None)]));
                    }
                    let r = f.ret.as_ref().map(|a| self.ann_value(a));
                    tuple(vec![list(o), V::Bool(r.is_some()), r.unwrap_or(V::None)])
                }
                "__annotations__" => {
                    let mut d = Dict::default();
                    for p in &f.params {
                        if let Some(a) = &p.ann {
                            let t = self.ann_value(a);
                            d.insert(s(&*p.name), t)
                        }
                    }
                    if let Some(r) = &f.ret {
                        let t = self.ann_value(r);
                        d.insert(s("return"), t)
                    }
                    dict(d)
                }
                "__call__" => v.clone(),
                "cache_info" | "cache_clear" | "__wrapped__" if self.is_memo(f) => fv(FnV::Method(v.clone(), n.into())),
                _ => return Ok(None),
            },
            FnV::Memo(g, ..) => match n {
                "cache_info" | "cache_clear" => fv(FnV::Method(v.clone(), n.into())),
                "__wrapped__" => g.clone(),
                _ => return self.attr_opt(&g.clone(), n, sp),
            },
            FnV::Partial(g, a, k) => match n {
                "func" => g.clone(),
                "args" => tuple(a.clone()),
                "keywords" => {
                    let mut d = Dict::default();
                    k.iter().for_each(|(k, v)| d.insert(s(&**k), v.clone()));
                    dict(d)
                }
                _ => return Ok(None),
            },
            FnV::Re(_) | FnV::Match(_) => return Ok(self.re_attr(v, f, n)),
            FnV::Bag(_, k) => return Ok(k.iter().find(|k| &*k.0 == n).map(|k| k.1.clone())),
            FnV::Desc(_, g) if n == "fget" => g.clone(),
            FnV::Method(r, m) => match n {
                "__name__" => s(&**m),
                "__self__" => r.clone(),
                _ => return Ok(None),
            },
            FnV::Builtin(b) => {
                let b = b.clone();
                match n {
                    "__name__" | "__qualname__" => return Ok(Some(s(b.rsplit('.').next().unwrap()))),
                    "__module__" => return Ok(Some(s(b.rsplit_once('.').map_or("builtins", |x| x.0)))),
                    "__doc__" => return Ok(Some(V::None)),
                    "__class__" => return Ok(Some(type_v(if self.is_type(&b) { "type" } else { "builtin_function_or_method" }))),
                    "__mro__" | "__bases__" if self.is_type(&b) => {
                        let up = match &*b {
                            "bool" => Some("int"),
                            "collections.Counter" | "collections.defaultdict" | "collections.OrderedDict" => Some("dict"),
                            _ => None,
                        };
                        let mut o = if n == "__mro__" { vec![v.clone()] } else { vec![] };
                        o.extend(up.map(type_v));
                        if &*b != "object" && (n == "__mro__" || up.is_none()) {
                            o.push(type_v("object"));
                        }
                        return Ok(Some(tuple(o)));
                    }
                    _ => {}
                }
                if matches!(
                    (&*b, n),
                    ("dict", "fromkeys") | ("collections.OrderedDict", "fromkeys") | ("collections.Counter", "fromkeys") | ("str", "maketrans") | ("bytes" | "bytearray", "fromhex")
                        | ("int", "from_bytes") | ("float", "fromhex") | ("object", "__new__")
                ) {
                    return Ok(Some(fv(FnV::Builtin(format!("{}.{n}", b.rsplit('.').next().unwrap()).into()))));
                }
                if self.is_type(&b) {
                    let probe = match &*b {
                        "str" => s(""),
                        "int" => V::Int(0),
                        "float" => V::Float(0.0),
                        "bool" => V::Bool(false),
                        "list" => list(vec![]),
                        "dict" | "collections.OrderedDict" => dict(Dict::default()),
                        "set" => set(Dict::default()),
                        "tuple" => tuple(vec![]),
                        "bytes" => bytes(vec![]),
                        "object" | "type" => return Ok(Some(fv(FnV::Builtin(format!("object.{n}").into())))),
                        _ => return Ok(Some(fv(FnV::Builtin(format!(".{n}").into())))),
                    };
                    if !self.knows(&probe, n) {
                        return Ok(None);
                    }
                    return Ok(Some(fv(FnV::Builtin(format!(".{n}").into()))));
                }
                return Ok(None);
            }
            FnV::Object if n == "__class__" => type_v("object"),
            _ => return Ok(None),
        }))
    }
    pub fn is_type(&self, b: &str) -> bool {
        matches!(
            b,
            "int" | "float" | "str" | "bool" | "list" | "dict" | "set" | "frozenset" | "tuple" | "bytes" | "bytearray" | "object" | "type" | "range" | "NoneType"
                | "collections.deque" | "collections.Counter" | "collections.defaultdict" | "collections.OrderedDict" | "enumerate" | "zip" | "map" | "filter" | "reversed"
                | "function" | "generator" | "slice" | "property" | "complex" | "deque" | "Counter" | "defaultdict"
        )
    }

    /// `super().n`, looking past class `k`.
    fn super_attr(&mut self, k: u32, me: &V, n: &str, sp: Span) -> R<Option<V>> {
        let (c, cls) = match me {
            V::Obj(o) => (o.class, false),
            V::Fn(f) => match **f {
                FnV::Class(c) => (c, true),
                _ => return Ok(None),
            },
            _ => return Ok(None),
        };
        let mro = self.cs.v[c as usize].mro.clone();
        let from = mro.iter().position(|x| *x == k).map_or(0, |i| i + 1);
        for k in &mro[from.min(mro.len())..] {
            let ci = &self.cs.v[*k as usize];
            if let Some((f, m)) = ci.methods.get(n).cloned() {
                let free = self.mfree(*k, &f);
                return Ok(Some(match m {
                    MKind::Property | MKind::Cached => return self.call_user(&f, &free, vec![me.clone()], vec![], sp).map(Some),
                    MKind::Static => self.bound(*k, f, None),
                    MKind::Class => {
                        let c = self.class_v(c);
                        self.bound(*k, f, Some(c))
                    }
                    MKind::Normal if n == "__new__" => self.bound(*k, f, None),
                    MKind::Normal => self.bound(*k, f, Some(me.clone())),
                }));
            }
            if n == "__init__" && ci.decl.as_ref().is_some_and(|d| d.is_dataclass()) {
                return Ok(Some(fv(FnV::Super(*k, me.clone(), Some("__init__".into())))));
            }
            if let Some(i) = ci.statics.iter().rposition(|s| &*s.0 == n) {
                let x = self.statics[*k as usize][i].clone();
                return if cls { Ok(Some(x)) } else { self.bind(x, me, c, sp).map(Some) };
            }
        }
        let known = matches!(
            n,
            "__init__" | "__new__" | "__init_subclass__" | "__set_name__" | "__setattr__" | "__getattribute__" | "__delattr__" | "__str__" | "__repr__" | "__eq__" | "__ne__"
                | "__hash__" | "__call__" | "__format__" | "__post_init__" | "__dir__"
        );
        if known && n != "__post_init__" {
            return Ok(Some(fv(FnV::Super(u32::MAX, me.clone(), Some(n.into())))));
        }
        match self.inner(me) {
            Some(x) => self.attr_opt(&x, n, sp),
            None if self.cs.v[c as usize].is_exc && matches!(n, "with_traceback" | "add_note") => Ok(Some(fv(FnV::Super(u32::MAX, me.clone(), Some(n.into()))))),
            None => Ok(None),
        }
    }

    /// Methods that `object`, `type`, exceptions and named tuples provide themselves.
    pub fn native_call(&mut self, k: u32, me: &V, n: &str, mut a: Vec<V>, kw: Vec<(Rc<str>, V)>, sp: Span) -> R<V> {
        let name = |a: &[V]| match a.first() {
            Some(V::Str(n)) => n.s.to_string(),
            _ => String::new(),
        };
        Ok(match (me, n) {
            (V::Obj(o), "__init__") => {
                let c = if k == u32::MAX { o.class } else { k };
                if k != u32::MAX {
                    self.data_init(c, me, a, kw, sp)?;
                } else {
                    self.object_init(o.class, me, a, kw, sp)?;
                }
                V::None
            }
            (_, "__new__") => {
                if a.is_empty() {
                    return self.err("TypeError", "object.__new__(): not enough arguments", sp);
                }
                let c = a.remove(0);
                match &c {
                    V::Fn(f) => match **f {
                        FnV::Class(c) => self.alloc(c, &a, sp)?,
                        _ => return self.err("TypeError", "object.__new__(X): X is not a type object", sp),
                    },
                    _ => return self.err("TypeError", "object.__new__(X): X is not a type object", sp),
                }
            }
            (V::Fn(f), "__call__") => match **f {
                FnV::Class(c) => self.make(c, a, kw, sp)?,
                _ => return self.call(me, a, kw, sp),
            },
            (V::Fn(f), "__subclasses__") => {
                let FnV::Class(c) = **f else { return Ok(list(vec![])) };
                let v: Vec<V> = (0..self.cs.v.len() as u32).filter(|k| self.cs.v[*k as usize].bases.contains(&c)).map(|k| self.class_v(k)).collect();
                list(v)
            }
            (_, "mro") => {
                let m = self.attr(me, "__mro__", sp)?;
                list(self.iter(&m, sp)?)
            }
            (_, "_make") => {
                let v = self.iter(&a[0].clone(), sp)?;
                return self.call(me, v, vec![], sp);
            }
            (V::Obj(o), "_asdict") => {
                let mut d = Dict::default();
                let ci = &self.cs.v[o.class as usize];
                ci.init_fields.iter().zip(o.f.borrow().iter()).for_each(|(f, v)| d.insert(s(&*f.name), v.clone()));
                dict(d)
            }
            (V::Obj(o), "_replace") => {
                let f = o.f.borrow().clone();
                let new = obj(o.class, f);
                for (k, v) in kw {
                    let Some(i) = self.cs.field(o.class, &k) else {
                        return self.err("TypeError", format!("Got unexpected field names: ['{k}']"), sp);
                    };
                    if let V::Obj(n) = &new {
                        n.f.borrow_mut()[i] = v
                    }
                }
                new
            }
            (_, "__init_subclass__" | "__set_name__") => V::None,
            (V::Obj(_), "__setattr__") => {
                let n = name(&a);
                self.put(me, &n, a[1].clone(), true, sp)?;
                V::None
            }
            (V::Obj(_), "__delattr__") => {
                let n = name(&a);
                self.drop_attr(me, &n, true, sp)?;
                V::None
            }
            (V::Obj(o), "__getattribute__") => {
                let n = name(&a);
                match self.obj_attr(me, &o.clone(), &n, sp)? {
                    Some(v) => v,
                    None => {
                        let t = self.type_name(me);
                        return self.err("AttributeError", format!("'{t}' object has no attribute '{n}'"), sp);
                    }
                }
            }
            (V::Obj(o), "__str__" | "__repr__") => {
                if self.cs.v[o.class as usize].is_exc && n == "__str__" {
                    return Ok(s(self.exc_str(me, sp)?));
                }
                if let Some(x) = self.inner(me).filter(|_| !self.cs.v[o.class as usize].is_enum && !self.cs.v[o.class as usize].named_tuple) {
                    return Ok(s(if n == "__str__" { self.str(&x, sp)? } else { self.repr(&x, sp)? }));
                }
                if n == "__str__" && self.cs.v[o.class as usize].is_enum {
                    return Ok(s(self.enum_str(me, sp)?));
                }
                if n == "__str__" {
                    return Ok(s(self.repr(me, sp)?));
                }
                s(self.plain_repr(me, sp)?)
            }
            (_, "__format__") => {
                let t = self.str(me, sp)?;
                let f = name(&a);
                s(self.format(&s(t), &f, sp)?)
            }
            (V::Obj(o), "__eq__" | "__ne__") => {
                let b = &a[0];
                let ci = &self.cs.v[o.class as usize];
                let r = match b {
                    _ if same(me, b) => true,
                    V::Obj(p) if ci.dataclass && p.class == o.class => self.plain_eq(me, b, sp)?,
                    _ => match self.inner(me) {
                        Some(x) => self.eq(&x, b, sp)?,
                        None => return Ok(type_v("NotImplemented")),
                    },
                };
                V::Bool(r == (n == "__eq__"))
            }
            (V::Obj(_), "__lt__" | "__le__" | "__gt__" | "__ge__") => {
                let op = [("__lt__", CmpOp::Lt), ("__le__", CmpOp::Le), ("__gt__", CmpOp::Gt), ("__ge__", CmpOp::Ge)].iter().find(|x| x.0 == n).unwrap().1;
                V::Bool(self.cmp(op, me, &a[0].clone(), sp)?)
            }
            (V::Obj(o), "__hash__") => match self.inner(me) {
                Some(x) => V::Int(hash_i64(&x)),
                None => V::Int(Rc::as_ptr(o) as *const u8 as i64 >> 4),
            },
            (_, "with_traceback") => me.clone(),
            (V::Obj(o), "add_note") => {
                let mut x = o.x.borrow_mut();
                match x.iter().find(|k| &*k.0 == "__notes__") {
                    Some((_, V::List(l))) => l.v.borrow_mut().push_back(a.remove(0)),
                    _ => x.push(("__notes__".into(), list(vec![a.remove(0)]))),
                }
                V::None
            }
            (_, "__dir__") => self.builtin("dir", vec![me.clone()], vec![], sp)?,
            (_, "__sizeof__") => V::Int(56),
            _ => {
                let t = self.type_name(me);
                return self.err("AttributeError", format!("'{t}' object has no attribute '{n}'"), sp);
            }
        })
    }

    pub fn set_attr(&mut self, ov: &V, n: &str, v: V, sp: Span) -> R<()> {
        self.put(ov, n, v, false, sp)
    }
    /// `raw` is `object.__setattr__`: it skips `__setattr__` and `frozen`.
    fn put(&mut self, ov: &V, n: &str, v: V, raw: bool, sp: Span) -> R<()> {
        match ov {
            V::Obj(o) => {
                let c = o.class;
                if self.cs.v[c as usize].simple_set && !self.descs {
                    // Nothing about this class makes setting a declared field special.
                    if let Some(i) = self.cs.field(c, n) {
                        o.f.borrow_mut()[i] = v;
                        return Ok(());
                    }
                }
                if !raw && self.cs.has(c, "__setattr__") {
                    return self.method(ov, "__setattr__", vec![s(n), v], vec![], sp).map(|_| ());
                }
                let ci = &self.cs.v[c as usize];
                if ci.frozen && !raw {
                    return if ci.named_tuple {
                        self.err("AttributeError", "can't set attribute", sp)
                    } else {
                        self.err("FrozenInstanceError", format!("cannot assign to field '{n}'"), sp)
                    };
                }
                if let Some(f) = ci.setters.get(n).cloned() {
                    let k = self.cs.owner.get(&f.id).copied().unwrap_or(c);
                    let k = self.live(k, c);
                    let free = self.mfree(k, &f);
                    return self.call_user(&f, &free, vec![ov.clone(), v], vec![], sp).map(|_| ());
                }
                if let Some(i) = self.cs.field(c, n) {
                    if !ci.statics.is_empty() || self.descs {
                        if let Some(d) = self.class_attr(c, n).filter(|d| self.is_desc(d, "__set__")) {
                            return self.method(&d, "__set__", vec![ov.clone(), v], vec![], sp).map(|_| ());
                        }
                    }
                    o.f.borrow_mut()[i] = v;
                    return Ok(());
                }
                if let Some((_, MKind::Property, _)) = self.cs.method(c, n) {
                    let t = self.type_name(ov);
                    return self.err("AttributeError", format!("property '{n}' of '{t}' object has no setter"), sp);
                }
                if let Some(d) = self.class_attr(c, n) {
                    if self.is_desc(&d, "__set__") {
                        return self.method(&d, "__set__", vec![ov.clone(), v], vec![], sp).map(|_| ());
                    }
                }
                if self.cs.v[c as usize].slots {
                    let t = self.type_name(ov);
                    return self.err("AttributeError", format!("'{t}' object has no attribute '{n}' and no __dict__ for setting new attributes"), sp);
                }
                if self.cs.v[c as usize].is_enum && matches!(n, "name" | "value") {
                    return self.err("AttributeError", format!("<enum 'Enum'> cannot set attribute '{n}'"), sp);
                }
                let mut x = o.x.borrow_mut();
                match x.iter_mut().find(|k| &*k.0 == n) {
                    Some(k) => k.1 = v,
                    None => x.push((n.into(), v)),
                }
                Ok(())
            }
            V::Fn(f) => {
                if let FnV::Class(c) = **f {
                    if self.cs.v[c as usize].is_enum && self.class_attr(c, n).is_some() {
                        return self.err("AttributeError", format!("cannot reassign member '{n}'"), sp);
                    }
                    if let Some(i) = self.cs.v[c as usize].statics.iter().rposition(|s| &*s.0 == n) {
                        self.statics[c as usize][i] = v;
                    } else {
                        self.cattrs.insert((c, n.into()), v);
                    }
                    return Ok(());
                }
                if matches!(&**f, FnV::Builtin(_)) {
                    let t = self.type_name(ov);
                    return self.err("AttributeError", format!("'{t}' object has no attribute '{n}'"), sp);
                }
                let a = &mut self.fattrs.entry(Rc::as_ptr(f) as usize).or_insert_with(|| (ov.clone(), vec![])).1;
                match a.iter_mut().find(|k| &*k.0 == n) {
                    Some(k) => k.1 = v,
                    None => a.push((n.into(), v)),
                }
                Ok(())
            }
            _ => {
                let t = self.type_name(ov);
                self.err("AttributeError", format!("'{t}' object has no attribute '{n}'"), sp)
            }
        }
    }
    pub fn drop_attr(&mut self, ov: &V, n: &str, raw: bool, sp: Span) -> R<()> {
        if let V::Obj(o) = ov {
            if !raw && self.cs.has(o.class, "__delattr__") {
                return self.method(ov, "__delattr__", vec![s(n)], vec![], sp).map(|_| ());
            }
            if self.cs.v[o.class as usize].frozen && !raw {
                return self.err("FrozenInstanceError", format!("cannot delete field '{n}'"), sp);
            }
            if let Some(i) = self.cs.field(o.class, n) {
                if !matches!(o.f.borrow()[i], V::Undef) {
                    o.f.borrow_mut()[i] = V::Undef;
                    return Ok(());
                }
            }
            let i = o.x.borrow().iter().position(|k| &*k.0 == n);
            if let Some(i) = i {
                o.x.borrow_mut().remove(i);
                return Ok(());
            }
        }
        if let V::Fn(f) = ov {
            if let FnV::Class(c) = **f {
                if self.cattrs.remove(&(c, n.into())).is_some() {
                    return Ok(());
                }
                if let Some(i) = self.cs.v[c as usize].statics.iter().rposition(|s| &*s.0 == n) {
                    self.statics[c as usize][i] = V::Undef;
                    return Ok(());
                }
            }
        }
        let t = self.type_name(ov);
        self.err("AttributeError", format!("'{t}' object has no attribute '{n}'"), sp)
    }

    // ------------------------------------------------------- making objects

    /// Is `k`, or the copy of it that `c` descends from, in use? Classes made by a function are copied each time it runs.
    pub fn live(&self, k: u32, c: u32) -> u32 {
        let id = |k: u32| self.cs.v[k as usize].decl.as_ref().map(|d| d.id);
        let want = id(k);
        self.cs.v[c as usize].mro.iter().copied().find(|x| *x == k || want.is_some() && id(*x) == want).unwrap_or(k)
    }

    pub fn construct(&mut self, c: u32, args: Vec<V>, kw: Vec<(Rc<str>, V)>, sp: Span) -> R<V> {
        if let Some(m) = self.meta(c) {
            if let Some((f, _, k)) = self.cs.method(m, "__call__") {
                let mut v = vec![self.class_v(c)];
                v.extend(args);
                let free = self.mfree(k, &f);
                return self.call_user(&f, &free, v, kw, sp);
            }
        }
        self.make(c, args, kw, sp)
    }
    fn make(&mut self, c: u32, args: Vec<V>, kw: Vec<(Rc<str>, V)>, sp: Span) -> R<V> {
        let ci = &self.cs.v[c as usize];
        if ci.is_enum {
            let Some(want) = args.first().cloned() else {
                return self.err("TypeError", format!("{}() missing 1 required positional argument: 'value'", ci.name), sp);
            };
            if matches!(&want, V::Obj(o) if o.class == c) {
                return Ok(want);
            }
            let name = ci.name.clone();
            for v in self.members(c) {
                let V::Obj(o) = &v else { continue };
                let x = o.f.borrow()[1].clone();
                if self.eq(&x, &want, sp)? {
                    return Ok(v);
                }
            }
            if let Some((f, _, k)) = self.cs.method(c, "_missing_") {
                let free = self.mfree(k, &f);
                let v = self.call_user(&f, &free, vec![self.class_v(c), want.clone()], vec![], sp)?;
                if !matches!(v, V::None) {
                    return Ok(v);
                }
            }
            let r = self.repr(&want, sp)?;
            return self.err("ValueError", format!("{r} is not a valid {name}"), sp);
        }
        if !ci.abstracts.is_empty() {
            let v: Vec<String> = ci.abstracts.iter().map(|a| format!("'{a}'")).collect();
            let m = format!("Can't instantiate abstract class {} without an implementation for abstract method{} {}", ci.name, if v.len() > 1 { "s" } else { "" }, v.join(", "));
            return self.err("TypeError", m, sp);
        }
        let o = match self.cs.method(c, "__new__") {
            Some((f, _, k)) => {
                let mut v = vec![self.class_v(c)];
                v.extend(args.iter().cloned());
                let free = self.mfree(k, &f);
                let o = self.call_user(&f, &free, v, kw.clone(), sp)?;
                if !matches!(&o, V::Obj(x) if self.cs.is_sub(x.class, c)) {
                    return Ok(o);
                }
                if matches!(self.init_of(c), Init::None) {
                    return Ok(o);
                }
                o
            }
            None => self.alloc(c, &args, sp)?,
        };
        self.init(c, &o, args, kw, sp)?;
        Ok(o)
    }
    fn alloc(&mut self, c: u32, args: &[V], sp: Span) -> R<V> {
        let ci = &self.cs.v[c as usize];
        if !ci.abstracts.is_empty() {
            let v: Vec<String> = ci.abstracts.iter().map(|a| format!("'{a}'")).collect();
            let m = format!("Can't instantiate abstract class {} without an implementation for abstract method{} {}", ci.name, if v.len() > 1 { "s" } else { "" }, v.join(", "));
            return self.err("TypeError", m, sp);
        }
        let (exc, mixin) = (ci.is_exc, ci.mixin);
        let o = obj(c, vec![V::Undef; ci.fields.len()]);
        let V::Obj(x) = &o else { unreachable!() };
        if exc {
            let i = self.cs.field(c, "args").unwrap_or(0);
            x.f.borrow_mut()[i] = tuple(args.to_vec());
        }
        if let Some(m) = mixin {
            let fixed = matches!(m, "int" | "float" | "str" | "bytes" | "tuple" | "frozenset");
            let own = !matches!(self.init_of(c), Init::None) && !self.cs.has(c, "__new__");
            let a = if fixed { args.iter().take(if own { 1 } else { 3 }).cloned().collect() } else { vec![] };
            let m = if matches!(m, "deque" | "defaultdict" | "OrderedDict") { format!("collections.{m}") } else { m.to_string() };
            let v = self.builtin(&m, a, vec![], sp)?;
            x.x.borrow_mut().push((".".into(), v));
        }
        Ok(o)
    }
    fn init_of(&self, c: u32) -> Init {
        for k in &self.cs.v[c as usize].mro {
            let ci = &self.cs.v[*k as usize];
            if let Some((f, _)) = ci.methods.get("__init__") {
                return Init::User(f.clone(), *k);
            }
            if ci.decl.as_ref().is_some_and(|d| d.is_dataclass()) || ci.named_tuple {
                return Init::Data;
            }
        }
        Init::None
    }
    fn init(&mut self, c: u32, o: &V, args: Vec<V>, kw: Vec<(Rc<str>, V)>, sp: Span) -> R<()> {
        match self.init_of(c) {
            Init::User(f, k) => {
                let mut v = Vec::with_capacity(args.len() + 1);
                v.push(o.clone());
                v.extend(args);
                let free = self.mfree(k, &f);
                match self.call_user(&f, &free, v, kw, sp)? {
                    V::None => Ok(()),
                    r => {
                        let t = self.type_name(&r);
                        self.err("TypeError", format!("__init__() should return None, not '{t}'"), sp)
                    }
                }
            }
            Init::Data => self.data_init(c, o, args, kw, sp),
            Init::None => self.object_init(c, o, args, kw, sp),
        }
    }
    /// `object.__init__`, and the ones of exceptions and built-in containers.
    fn object_init(&mut self, c: u32, o: &V, args: Vec<V>, kw: Vec<(Rc<str>, V)>, sp: Span) -> R<()> {
        let ci = &self.cs.v[c as usize];
        let (name, V::Obj(x)) = (ci.name.clone(), o) else { return Ok(()) };
        if ci.is_exc {
            if !kw.is_empty() {
                return self.err("TypeError", format!("{name}() takes no keyword arguments"), sp);
            }
            let i = self.cs.field(c, "args").unwrap_or(0);
            x.f.borrow_mut()[i] = tuple(args);
            return Ok(());
        }
        if let Some(m) = ci.mixin {
            if matches!(m, "list" | "dict" | "set" | "deque" | "defaultdict" | "OrderedDict") && !(args.is_empty() && kw.is_empty()) {
                let m = if matches!(m, "deque" | "defaultdict" | "OrderedDict") { format!("collections.{m}") } else { m.to_string() };
                let v = self.builtin(&m, args, kw, sp)?;
                if let Some(k) = x.x.borrow_mut().iter_mut().find(|k| &*k.0 == ".") {
                    k.1 = v;
                }
            }
            return Ok(());
        }
        if !args.is_empty() || !kw.is_empty() {
            return self.err("TypeError", format!("{name}() takes no arguments"), sp);
        }
        Ok(())
    }

    pub fn field_info(&self, c: u32, n: &str) -> FieldInfo {
        for k in &self.cs.v[c as usize].mro {
            if let Some(f) = self.finfo.get(&(*k, n.into())) {
                return f.clone();
            }
        }
        FieldInfo { default: None, factory: None, init: true, repr: true, compare: true, kw_only: false, init_var: false }
    }
    fn field_default(&self, c: u32, n: &str) -> Option<V> {
        if self.finfo.is_empty() {
            return None;
        }
        self.field_info(c, n).default
    }
    /// The constructor a dataclass or named tuple gets by itself.
    fn data_init(&mut self, c: u32, o: &V, args: Vec<V>, kw: Vec<(Rc<str>, V)>, sp: Span) -> R<()> {
        let ci = &self.cs.v[c as usize];
        let (fields, V::Obj(x), named) = (ci.init_fields.clone(), o, ci.named_tuple) else { return Ok(()) };
        let what = if named { format!("{}.__new__()", ci.name) } else { format!("{}.__init__()", ci.qual) };
        let info: Vec<FieldInfo> = fields.iter().map(|f| self.field_info(c, &f.name)).collect();
        let pos: Vec<usize> = (0..fields.len()).filter(|i| info[*i].init && !info[*i].kw_only).collect();
        if args.len() > pos.len() {
            let least = pos.iter().filter(|i| info[**i].default.is_none() && info[**i].factory.is_none()).count() + 1;
            let n = pos.len() + 1;
            let takes = if least < n { format!("from {least} to {n}") } else { n.to_string() };
            let m = format!("{what} takes {takes} positional argument{} but {} were given", if n == 1 { "" } else { "s" }, args.len() + 1);
            return self.err("TypeError", m, sp);
        }
        let mut vals: Vec<Option<V>> = vec![None; fields.len()];
        for (i, v) in pos.iter().zip(args) {
            vals[*i] = Some(v);
        }
        for (n, v) in kw {
            match fields.iter().position(|f| f.name == n).filter(|i| info[*i].init) {
                Some(i) if vals[i].is_none() => vals[i] = Some(v),
                Some(_) => return self.err("TypeError", format!("{what} got multiple values for argument '{n}'"), sp),
                None => return self.err("TypeError", format!("{what} got an unexpected keyword argument '{n}'"), sp),
            }
        }
        let mut lost = vec![];
        for (i, f) in fields.iter().enumerate() {
            if vals[i].is_none() && info[i].init && info[i].default.is_none() && info[i].factory.is_none() {
                lost.push(format!("'{}'", f.name));
            }
        }
        if !lost.is_empty() {
            let m = format!("{what} missing {} required positional argument{}: {}", lost.len(), if lost.len() == 1 { "" } else { "s" }, list_and(&lost));
            return self.err("TypeError", m, sp);
        }
        let mut pass = vec![];
        for ((f, v), i) in fields.iter().zip(vals).zip(info) {
            let v = match (v, i.default, i.factory) {
                (Some(v), ..) => v,
                (_, Some(d), _) => d,
                (_, _, Some(g)) => self.call(&g, vec![], vec![], sp)?,
                _ => continue,
            };
            if i.init_var {
                pass.push(v);
                continue;
            }
            match self.cs.field(c, &f.name) {
                Some(j) => x.f.borrow_mut()[j] = v,
                None => self.put(o, &f.name, v, false, sp)?,
            }
        }
        if let V::Obj(x) = o {
            if let Some((f, _, k)) = self.cs.method(x.class, "__post_init__") {
                let free = self.mfree(k, &f);
                let mut v = vec![o.clone()];
                v.extend(pass);
                self.call_user(&f, &free, v, vec![], sp)?;
            }
        }
        Ok(())
    }

    // -------------------------------------------------------- class statement

    pub fn run_class(&mut self, d: &Rc<Class>, fr: &mut Frame) -> R<()> {
        let Some(mut c) = self.class_ids.get(&d.id).copied() else { return Ok(()) };
        for i in &d.inner {
            self.run_class(i, fr)?;
        }
        if !self.ran.insert(c) {
            c = self.copy_class(c, d, fr)?;
        }
        for f in &d.methods {
            if !f.scope.borrow().captures.is_empty() {
                if let V::Fn(g) = self.closure(f, fr)? {
                    if let FnV::User { free, .. } = &*g {
                        self.cfree.insert((c, f.id), free.clone());
                    }
                }
            }
        }
        self.body_of.push(c);
        let r = self.class_body(c, d, fr);
        self.body_of.pop();
        r?;
        let sp = d.span;
        let me = self.class_v(c);
        for i in 0..self.statics[c as usize].len() {
            let v = self.statics[c as usize][i].clone();
            if self.is_desc(&v, "__set_name__") {
                let n = self.cs.v[c as usize].statics[i].0.clone();
                self.method(&v, "__set_name__", vec![me.clone(), s(&*n)], vec![], sp)?;
            }
            self.descs |= self.is_desc(&v, "__set__");
        }
        let hook = self.cs.v[c as usize].mro[1..].iter().find_map(|k| self.cs.v[*k as usize].methods.get("__init_subclass__").map(|f| (f.0.clone(), *k)));
        if let Some((f, k)) = hook {
            let mut kw = vec![];
            for (n, e) in d.kw.iter().filter(|k| &*k.0 != "metaclass") {
                kw.push((n.clone(), self.eval(e, fr)?));
            }
            let free = self.mfree(k, &f);
            self.call_user(&f, &free, vec![me.clone()], kw, sp)?;
        }
        let mut v = me;
        if d.wrapped.get() {
            for x in d.decorators.iter().rev() {
                if !known_dec(x) {
                    let g = self.eval(x, fr)?;
                    v = self.call(&g, vec![v], vec![], x.span)?;
                }
            }
        }
        if d.slot.get() != Res::Unresolved {
            let t = Expr { k: EK::Name(d.name.clone(), std::cell::Cell::new(d.slot.get())), span: sp };
            self.assign(&t, v, fr)?;
        }
        Ok(())
    }
    fn copy_class(&mut self, c: u32, d: &Rc<Class>, fr: &mut Frame) -> R<u32> {
        let mut ci = self.cs.v[c as usize].clone();
        let n = self.cs.v.len() as u32;
        let mut bases = vec![];
        for b in &d.bases {
            let b = if let EK::Index(b, _) = &b.k { b } else { b };
            if self.m.res(b).is_some() && !matches!(self.m.res(b), Some(Res::Builtin(_))) {
                if let V::Fn(f) = self.eval(b, fr)? {
                    if let FnV::Class(k) = *f {
                        bases.push(k)
                    }
                }
            }
        }
        if bases.len() == ci.bases.len() {
            ci.bases = bases;
        }
        ci.base = ci.bases.first().copied();
        let mro = self.cs.merge(n, &ci.bases.clone());
        ci.mro = mro;
        let w = ci.statics.len();
        Rc::make_mut(&mut self.cs).v.push(ci);
        self.classes.push(fv(FnV::Class(n)));
        self.statics.push(vec![V::Undef; w]);
        Ok(n)
    }
    fn class_body(&mut self, c: u32, d: &Rc<Class>, fr: &mut Frame) -> R<()> {
        let (is_enum, data) = {
            let ci = &self.cs.v[c as usize];
            (ci.is_enum, ci.dataclass)
        };
        let kw_only = d.dataclass_flag("kw_only");
        let mut parts: Vec<(u32, usize, bool)> = d.fields.iter().enumerate().map(|(i, f)| (f.span.s, i, false)).collect();
        parts.extend(d.methods.iter().enumerate().map(|(i, f)| (f.span.s, i, true)));
        parts.sort();
        let mut auto = V::Int(0);
        let mut after = false;
        let mut seen: std::collections::HashMap<Rc<str>, usize> = Default::default();
        for (_, i, method) in parts {
            if method {
                let f = &d.methods[i];
                self.keep_defaults(f, fr)?;
                if f.wrapped.get() {
                    let mut v = self.closure(f, fr)?;
                    for x in f.decorators.iter().rev() {
                        v = match dec_name(x) {
                            _ if !known_dec(x) => {
                                let g = self.eval(x, fr)?;
                                self.call(&g, vec![v], vec![], x.span)?
                            }
                            "property" => fv(FnV::Desc(0, v)),
                            "classmethod" => fv(FnV::Desc(1, v)),
                            "staticmethod" => fv(FnV::Desc(2, v)),
                            "cache" | "lru_cache" => self.memoize(v, x, fr)?,
                            _ => v,
                        }
                    }
                    if let Some(k) = self.cs.v[c as usize].statics.iter().rposition(|s| s.0 == f.name) {
                        self.statics[c as usize][k] = v;
                    }
                }
                continue;
            }
            let f = &d.fields[i];
            let field = data && self.cs.v[c as usize].init_fields.iter().any(|x| x.name == f.name) && f.ann.is_some();
            if field {
                let mut fi = self.read_field(f, fr)?;
                if dec_name(f.ann.as_ref().unwrap()) == "KW_ONLY" {
                    after = true;
                    continue;
                }
                fi.kw_only |= kw_only || after;
                if let Some(V::List(_) | V::Dict(_) | V::Set(_)) = &fi.default {
                    let t = self.class_of(fi.default.as_ref().unwrap());
                    let t = self.repr(&t, f.span)?;
                    return self.err("ValueError", format!("mutable default {t} for field {} is not allowed: use default_factory", f.name), f.span);
                }
                self.finfo.insert((c, f.name.clone()), fi);
                continue;
            }
            let Some(e) = &f.default else { continue };
            // The n-th value given to this name.
            let nth = seen.entry(f.name.clone()).or_insert(0);
            let slot = self.cs.v[c as usize].statics.iter().enumerate().filter(|s| s.1 .0 == f.name).nth(*nth).map(|s| s.0);
            *nth += 1;
            let is_auto = is_enum && matches!(&e.k, EK::Call(g, a, _) if a.is_empty() && dec_name(g) == "auto");
            let v = if is_auto {
                match self.cs.v[c as usize].mixin {
                    Some("str") => s(f.name.to_lowercase()),
                    _ => {
                        let flag = d.bases.iter().any(|b| matches!(dec_name(b), "Flag" | "IntFlag"));
                        match &auto {
                            V::Int(0) => V::Int(1),
                            V::Int(n) if flag => V::Int(n * 2),
                            v => self.bin(Op::Add, &v.clone(), &V::Int(1), f.span)?,
                        }
                    }
                }
            } else {
                self.eval(e, fr)?
            };
            if let V::Int(_) = v {
                auto = v.clone();
            }
            if let Some(k) = slot {
                self.statics[c as usize][k] = v;
            }
        }
        if data {
            let mut opt: Option<Rc<str>> = None;
            for f in self.cs.v[c as usize].init_fields.clone() {
                let i = self.field_info(c, &f.name);
                if !i.init || i.kw_only {
                    continue;
                }
                if i.default.is_some() || i.factory.is_some() {
                    opt = Some(f.name.clone());
                } else if let Some(o) = opt {
                    return self.err("TypeError", format!("non-default argument '{}' follows default argument '{o}'", f.name), d.span);
                }
            }
        }
        if is_enum {
            for k in 0..self.statics[c as usize].len() {
                let v = self.statics[c as usize][k].clone();
                let n = self.cs.v[c as usize].statics[k].0.clone();
                if n.starts_with('_') || matches!(&v, V::Fn(f) if !matches!(**f, FnV::Class(_) | FnV::Builtin(_) | FnV::Partial(..))) || matches!(v, V::Undef) {
                    continue;
                }
                let mut same_as = None;
                for m in self.members(c) {
                    let V::Obj(o) = &m else { continue };
                    let x = o.f.borrow()[1].clone();
                    if self.eq(&x, &v, d.span)? {
                        same_as = Some(m.clone());
                    }
                }
                if let Some(m) = same_as {
                    if d.decorators.iter().any(|x| dec_name(x) == "unique") {
                        let V::Obj(o) = &m else { unreachable!() };
                        let first = self.str(&o.f.borrow()[0].clone(), d.span)?;
                        return self.err("ValueError", format!("duplicate values found in <enum '{}'>: {n} -> {first}", d.name), d.span);
                    }
                    self.statics[c as usize][k] = m;
                    continue;
                }
                let mut f = vec![V::Undef; self.cs.v[c as usize].fields.len()];
                (f[0], f[1]) = (s(&*n), v.clone());
                let m = obj(c, f);
                if let Some((g, _, kc)) = self.cs.method(c, "__new__") {
                    // `obj = object.__new__(cls); obj._value_ = ...`
                    let mut a = vec![self.class_v(c)];
                    a.extend(if let V::Tuple(t) = &v { t.to_vec() } else { vec![v.clone()] });
                    let free = self.mfree(kc, &g);
                    let made = self.call_user(&g, &free, a, vec![], d.span)?;
                    if let (V::Obj(new), V::Obj(m)) = (&made, &m) {
                        let mut x = new.x.borrow().clone();
                        if let Some(i) = x.iter().position(|k| &*k.0 == "_value_") {
                            m.f.borrow_mut()[1] = x.remove(i).1;
                        }
                        for (i, v) in new.f.borrow().iter().enumerate().skip(2) {
                            m.f.borrow_mut()[i] = v.clone();
                        }
                        *m.x.borrow_mut() = x;
                    }
                }
                if let Some((g, _, kc)) = self.cs.method(c, "__init__") {
                    let mut a = vec![m.clone()];
                    a.extend(if let V::Tuple(t) = &v { t.to_vec() } else { vec![v] });
                    let free = self.mfree(kc, &g);
                    self.call_user(&g, &free, a, vec![], d.span)?;
                }
                self.statics[c as usize][k] = m;
            }
        }
        Ok(())
    }
    fn read_field(&mut self, f: &FieldDecl, fr: &mut Frame) -> R<FieldInfo> {
        let mut i = FieldInfo { default: None, factory: None, init: true, repr: true, compare: true, kw_only: false, init_var: false };
        i.init_var = f.ann.as_ref().is_some_and(|a| dec_name(if let EK::Index(b, _) = &a.k { b } else { a }) == "InitVar");
        let Some(d) = &f.default else { return Ok(i) };
        match &d.k {
            EK::Call(g, _, kw) if dec_name(g) == "field" => {
                for (k, e) in kw {
                    let v = self.eval(e, fr)?;
                    let on = self.truthy(&v, e.span)?;
                    match &**k {
                        "default" => i.default = Some(v),
                        "default_factory" => i.factory = Some(v),
                        "init" => i.init = on,
                        "repr" => i.repr = on,
                        "compare" => i.compare = on,
                        "kw_only" => i.kw_only = on,
                        _ => {}
                    }
                }
            }
            _ => i.default = Some(self.eval(d, fr)?),
        }
        Ok(i)
    }
    /// The type an annotation names, as far as it matters at run time.
    pub fn ann_value(&mut self, a: &Expr) -> V {
        match &a.k {
            EK::None => V::None,
            EK::Str(x) => s(&**x),
            EK::Name(n, _) | EK::Attr(_, n) => {
                if let Some(c) = self.cs.v.iter().position(|c| c.name == *n) {
                    return self.class_v(c as u32);
                }
                type_v(n)
            }
            EK::Index(b, _) => self.ann_value(b),
            EK::Bin(Op::BitOr, a, b) => {
                let (a, b) = (self.ann_value(a), self.ann_value(b));
                fv(FnV::Union(vec![a, b]))
            }
            _ => V::None,
        }
    }
}

pub fn dec_name(d: &Expr) -> &str {
    match &d.k {
        EK::Call(f, ..) => dec_name(f),
        EK::Name(n, _) | EK::Attr(_, n) => n,
        _ => "",
    }
}
/// A decorator the engine applies itself.
pub fn known_dec(d: &Expr) -> bool {
    crate::resolve::DECORATORS.contains(&dec_name(d))
        && !matches!(&match &d.k {
            EK::Call(f, ..) => &f.k,
            k => k,
        }, EK::Name(_, r) if matches!(r.get(), Res::Func(_) | Res::Global(_) | Res::Local(_) | Res::Free(_)))
}
fn v_fn(v: &V) -> &Rc<FnV> {
    match v {
        V::Fn(f) => f,
        _ => unreachable!(),
    }
}
/// A docstring with its common indentation removed is what `inspect` shows; `__doc__` keeps the text as written.
fn clean_doc(d: &str) -> String {
    let mut l = d.lines();
    let first = l.next().unwrap_or("");
    let rest: Vec<&str> = l.collect();
    let pad = rest.iter().filter(|x| !x.trim().is_empty()).map(|x| x.len() - x.trim_start().len()).min().unwrap_or(0);
    let mut o = first.to_string();
    for x in rest {
        o.push('\n');
        o.push_str(x.get(pad..).unwrap_or(""));
    }
    if d.ends_with('\n') && !o.ends_with('\n') {
        o.push('\n');
    }
    o
}
