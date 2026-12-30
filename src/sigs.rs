//! Mistakes that show without knowing any types: wrong number of arguments, unknown keywords, names nothing has.
//!
//! The type checker stays quiet about values it cannot follow. A call such as `rows.sort(kye=f)` is wrong for
//! every object that has a `sort`, so it is worth reporting even when nobody knows what `rows` is.
use crate::ast::*;
use crate::classes::{Classes, MKind};
use crate::resolve::{closest, walk};
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

/// name, fewest and most positional arguments, keywords. `*` accepts any keyword.
const FUNCS: &str = "\
abs 1 1|all 1 1|any 1 1|ascii 1 1|bin 1 1|bool 0 1|bytearray 0 3 source encoding errors|bytes 0 3 source encoding errors|callable 1 1|chr 1 1|\
complex 0 2 real imag|delattr 2 2|dict 0 1 *|dir 0 1|divmod 2 2|enumerate 1 2 iterable start|filter 2 2|float 0 1|format 1 2|frozenset 0 1|\
getattr 2 3|globals 0 0|hasattr 2 2|hash 1 1|hex 1 1|id 1 1|input 0 1|int 0 2 base|isinstance 2 2|issubclass 2 2|iter 1 2|len 1 1|list 0 1|\
locals 0 0|map 2 99 strict|max 1 99 key default|min 1 99 key default|next 1 2|oct 1 1|open 1 8 file mode buffering encoding errors newline closefd opener|\
ord 1 1|pow 2 3 base exp mod|print 0 99 sep end file flush|range 1 3|repr 1 1|reversed 1 1|round 1 2 number ndigits|set 0 1|setattr 3 3|slice 1 3|\
sorted 1 1 key reverse|str 0 3 object encoding errors|sum 1 2 start|super 0 2|tuple 0 1|vars 0 1|zip 0 99 strict|\
math.sqrt 1 1|math.floor 1 1|math.ceil 1 1|math.trunc 1 1|math.sin 1 1|math.cos 1 1|math.tan 1 1|math.asin 1 1|math.acos 1 1|math.atan 1 1|math.atan2 2 2|\
math.sinh 1 1|math.cosh 1 1|math.tanh 1 1|math.exp 1 1|math.log 1 2|math.log2 1 1|math.log10 1 1|math.pow 2 2|math.fabs 1 1|math.fmod 2 2|math.copysign 2 2|\
math.isnan 1 1|math.isinf 1 1|math.isfinite 1 1|math.fsum 1 1|math.modf 1 1|math.frexp 1 1|math.ldexp 2 2|math.cbrt 1 1|math.gamma 1 1|math.lgamma 1 1|\
math.erf 1 1|math.erfc 1 1|math.expm1 1 1|math.log1p 1 1|math.exp2 1 1|math.sumprod 2 2|math.nextafter 2 2 steps|math.ulp 1 1|\
functools.reduce 2 3 initial|functools.cache 1 1|functools.lru_cache 0 2 maxsize typed|functools.cmp_to_key 1 1 mycmp|functools.total_ordering 1 1|\
functools.wraps 1 3 wrapped assigned updated|functools.partial 1 99 *|functools.cached_property 1 1|\
dataclasses.dataclass 0 1 init repr eq order unsafe_hash frozen match_args kw_only slots weakref_slot|\
dataclasses.field 0 0 default default_factory init repr hash compare metadata kw_only doc|\
dataclass 0 1 init repr eq order unsafe_hash frozen match_args kw_only slots weakref_slot|field 0 0 default default_factory init repr hash compare metadata kw_only doc|\
collections.deque 0 2 iterable maxlen|collections.defaultdict 0 2 *|collections.Counter 0 1 *|collections.OrderedDict 0 1 *|\
collections.namedtuple 2 2 typename field_names rename defaults module|\
json.dumps 1 1 obj skipkeys ensure_ascii check_circular allow_nan cls indent separators default sort_keys *|\
json.loads 1 1 s cls object_hook parse_float parse_int parse_constant object_pairs_hook *|\
json.dump 2 2 obj fp skipkeys ensure_ascii check_circular allow_nan cls indent separators default sort_keys *|\
json.load 1 1 fp cls object_hook parse_float parse_int parse_constant object_pairs_hook *|\
random.random 0 0|random.getrandbits 1 1 k|random.seed 0 2 a version|copy.copy 1 1 x|copy.deepcopy 1 2 x memo|\
re.compile 1 2 pattern flags|re.match 2 3 pattern string flags|re.search 2 3 pattern string flags|re.fullmatch 2 3 pattern string flags|\
re.findall 2 3 pattern string flags|re.finditer 2 3 pattern string flags|re.split 2 4 pattern string maxsplit flags|\
re.sub 3 5 pattern repl string count flags|re.subn 3 5 pattern repl string count flags|re.escape 1 1 pattern|\
time.time 0 0|time.perf_counter 0 0|time.monotonic 0 0|time.process_time 0 0|time.time_ns 0 0|time.perf_counter_ns 0 0|time.sleep 1 1|sys.exit 0 1|\
operator.itemgetter 1 99|operator.attrgetter 1 99|operator.methodcaller 1 99 *|operator.add 2 2|operator.sub 2 2|operator.mul 2 2|operator.truediv 2 2|\
operator.floordiv 2 2|operator.mod 2 2|operator.neg 1 1|os.path.join 1 99|os.path.exists 1 1 path|os.path.basename 1 1 p|os.path.dirname 1 1 p|\
os.path.splitext 1 1 p|os.path.isfile 1 1 path|os.path.isdir 1 1 s|os.getcwd 0 0|os.listdir 0 1 path";

/// The same for methods of built-in types, one line per type.
const METHODS: &[&str] = &[
    // str
    "join 1 1|split 0 2 sep maxsplit|rsplit 0 2 sep maxsplit|splitlines 0 1 keepends|strip 0 1|lstrip 0 1|rstrip 0 1|lower 0 0|casefold 0 0|upper 0 0|capitalize 0 0|\
     title 0 0|swapcase 0 0|replace 2 3 count|startswith 1 3|endswith 1 3|find 1 3|rfind 1 3|index 1 3|rindex 1 3|count 1 3|ljust 1 2|rjust 1 2|center 1 2|zfill 1 1|\
     expandtabs 0 1 tabsize|partition 1 1|rpartition 1 1|removeprefix 1 1|removesuffix 1 1|format 0 99 *|format_map 1 1|encode 0 2 encoding errors|translate 1 1|\
     maketrans 1 3|isalpha 0 0|isdigit 0 0|isalnum 0 0|isspace 0 0|isupper 0 0|islower 0 0|istitle 0 0|isdecimal 0 0|isnumeric 0 0|isidentifier 0 0|isprintable 0 0|isascii 0 0",
    // bytes, bytearray
    "join 1 1|split 0 2 sep maxsplit|rsplit 0 2 sep maxsplit|splitlines 0 1 keepends|strip 0 1|lstrip 0 1|rstrip 0 1|lower 0 0|upper 0 0|capitalize 0 0|title 0 0|swapcase 0 0|\
     replace 2 3 count|startswith 1 3|endswith 1 3|find 1 3|rfind 1 3|index 1 3|rindex 1 3|count 1 3|ljust 1 2|rjust 1 2|center 1 2|zfill 1 1|expandtabs 0 1 tabsize|partition 1 1|\
     rpartition 1 1|removeprefix 1 1|removesuffix 1 1|decode 0 2 encoding errors|hex 0 2 sep bytes_per_sep|fromhex 1 1|translate 1 2 delete|isalpha 0 0|isdigit 0 0|isalnum 0 0|\
     isspace 0 0|isupper 0 0|islower 0 0|istitle 0 0|isascii 0 0|append 1 1|extend 1 1|insert 2 2|pop 0 1|remove 1 1|reverse 0 0|clear 0 0|copy 0 0",
    // list
    "append 1 1|extend 1 1|insert 2 2|remove 1 1|pop 0 1|clear 0 0|index 1 3|count 1 1|sort 0 0 key reverse|reverse 0 0|copy 0 0",
    // deque
    "append 1 1|appendleft 1 1|extend 1 1|extendleft 1 1|insert 2 2|remove 1 1|pop 0 0|popleft 0 0|clear 0 0|index 1 3|count 1 1|reverse 0 0|copy 0 0|rotate 0 1|maxlen 9 0",
    // tuple, range
    "index 1 3|count 1 1",
    // dict and its relatives
    "get 1 2|keys 0 0|values 0 0|items 0 0|pop 1 2 default|popitem 0 1 last|setdefault 1 2 default|update 0 1 *|clear 0 0|copy 0 0|fromkeys 1 2 iterable value|move_to_end 1 2 key last|\
     elements 0 0|most_common 0 1 n|subtract 0 1 *|total 0 0",
    // set
    "union 0 99|intersection 0 99|difference 0 99|symmetric_difference 1 1|issubset 1 1|issuperset 1 1|isdisjoint 1 1|copy 0 0|add 1 1|remove 1 1|discard 1 1|pop 0 0|clear 0 0|\
     update 0 99|intersection_update 0 99|difference_update 0 99|symmetric_difference_update 1 1",
    // file
    "read 0 1|readline 0 1|readlines 0 1|write 1 1|writelines 1 1|close 0 0|flush 0 0|seek 1 2|tell 0 0|truncate 0 1|readable 0 0|writable 0 0|seekable 0 0|isatty 0 0|fileno 0 0",
    // int, float, complex
    "bit_length 0 0|bit_count 0 0|conjugate 0 0|to_bytes 0 2 length byteorder signed|from_bytes 1 2 bytes byteorder signed|as_integer_ratio 0 0|is_integer 0 0|hex 0 0|fromhex 1 1",
    // compiled pattern, match
    "match 1 3 string pos endpos|fullmatch 1 3 string pos endpos|search 1 3 string pos endpos|findall 1 3 string pos endpos|finditer 1 3 string pos endpos|split 1 2 string maxsplit|\
     sub 2 3 repl string count|subn 2 3 repl string count|group 0 99|groups 0 1 default|groupdict 0 1 default|start 0 1|end 0 1|span 0 1|expand 1 1 template",
    // generator, decorated function, exception
    "send 1 1|throw 1 3|close 0 0|cache_info 0 0|cache_clear 0 0|cache_parameters 0 0|add_note 1 1|with_traceback 1 1",
];
/// Attributes of built-in objects that are not methods with a fixed shape.
const ATTRS: &str = "args name obj value values errno strerror filename filename2 code reason object msg lineno offset text exceptions doc pos colno closed mode encoding errors newlines buffer \
    real imag numerator denominator maxlen default_factory pattern flags groups groupindex string re endpos lastindex lastgroup regs func keywords register dispatch registry fget fset fdel setter \
    getter deleter start stop step indices mapping _asdict _replace _fields _make _field_defaults _value_ _name_ _missing_ _generate_next_value_ mro cast tobytes tolist nbytes itemsize shape \
    gi_frame gi_running gi_code f_locals random getrandbits seed getstate setstate total_seconds toreadonly release contiguous readonly tb_lineno tb_frame tb_next stdout stderr hits misses maxsize \
    currsize major minor micro releaselevel serial fromkeys union format sort write";

type Sig<'a> = (usize, usize, Vec<&'a str>);
fn parse(s: &str) -> HashMap<&str, Sig<'_>> {
    s.split('|')
        .map(|x| {
            let mut w = x.split_whitespace();
            let n = w.next().unwrap();
            let mut num = || w.next().unwrap().parse().unwrap();
            let (a, b) = (num(), num());
            (n, (a, b, w.collect()))
        })
        .collect()
}

struct Look<'a> {
    m: &'a Module,
    cs: &'a Classes,
    funcs: HashMap<&'a str, Sig<'a>>,
    methods: Vec<HashMap<&'a str, Sig<'a>>>,
    /// Every attribute name the program could know about; empty when it makes some up as it goes.
    known: HashSet<Rc<str>>,
    caught: u32,
    out: Vec<Diag>,
}

fn words(s: &str, out: &mut HashSet<Rc<str>>) {
    if s.len() < 400 {
        for w in s.split(|c: char| !c.is_alphanumeric() && c != '_' && c != '-') {
            let w = w.trim_start_matches('-').replace('-', "_");
            if !w.is_empty() {
                out.insert(w.into());
            }
        }
    }
}

pub fn check(m: &Module, cs: &Classes, seen: &[Diag]) -> Vec<Diag> {
    let mut l = Look { m, cs, funcs: parse(FUNCS), methods: METHODS.iter().map(|s| parse(s)).collect(), known: HashSet::new(), caught: 0, out: vec![] };
    l.gather();
    let user = |s: Span| s.s < m.user_len;
    l.block(&m.main.body);
    for c in m.classes.iter().filter(|c| user(c.span)) {
        for d in &c.decorators {
            l.expr(d);
        }
        for f in c.fields.iter().filter_map(|f| f.default.as_ref()) {
            l.expr(f);
        }
        for f in &c.methods {
            l.func(f);
            // Printing an object whose `__str__` forgets to return is an error.
            let want = match &*f.name {
                "__str__" | "__repr__" => "str",
                "__len__" | "__hash__" => "int",
                "__bool__" => "bool",
                _ => continue,
            };
            let (mut gives, mut real) = (f.has_yield.get(), false);
            crate::effects::each_stmt(&f.body, &mut |s| match &s.k {
                SK::Return(Some(e)) if !matches!(e.k, EK::None) => gives = true,
                SK::Raise(_) => gives = true,
                SK::Expr(e) if matches!(e.k, EK::Str(_) | EK::Ellipsis) => {}
                SK::Pass => {}
                _ => real = true,
            });
            if real && !gives {
                l.out.push(Diag::err("E401", f.span, format!("`{}` must return {want}, but it never returns anything", f.name)));
            }
        }
    }
    l.out.retain(|d| user(d.span) && !seen.iter().any(|x| x.sev == Sev::Error && x.span.s < d.span.e && d.span.s < x.span.e));
    l.out
}

impl<'a> Look<'a> {
    fn gather(&mut self) {
        let mut k: HashSet<Rc<str>> = ATTRS.split_whitespace().map(|x| x.into()).collect();
        for t in &self.methods {
            k.extend(t.keys().map(|x| Rc::from(*x)));
        }
        let mut open = false;
        for c in &self.cs.v {
            k.extend(c.fields.iter().cloned());
            k.extend(c.methods.keys().cloned());
            k.extend(c.setters.keys().cloned());
            k.extend(c.statics.iter().map(|s| s.0.clone()));
            k.extend(c.init_fields.iter().map(|s| s.name.clone()));
            open |= c.decl.as_ref().is_some_and(|d| d.span.s < self.m.user_len) && ["__getattr__", "__getattribute__", "__dict__"].iter().any(|n| c.methods.contains_key(*n));
        }
        let m = self.m;
        let user = |s: Span| s.s < m.user_len;
        let mut see = |e: &Expr| match &e.k {
            EK::Str(s) => words(s, &mut k),
            EK::Call(f, a, kw) => {
                k.extend(kw.iter().map(|x| x.0.clone()));
                match m.builtin(f) {
                    Some("setattr") => open |= !matches!(a.get(1).map(|x| &x.k), Some(EK::Str(_))),
                    Some("type") => open |= a.len() > 1,
                    Some("exec" | "vars" | "eval" | "globals" | "__import__") => open = true,
                    _ => {}
                }
                if let (EK::Name(n, _) | EK::Attr(_, n), true) = (&f.k, kw.iter().any(|x| x.0.is_empty() || &*x.0 == "**")) {
                    open |= matches!(&**n, "SimpleNamespace" | "Namespace");
                }
            }
            EK::Attr(_, n) if &**n == "__dict__" => open = true,
            _ => {}
        };
        let mut fs: Vec<Rc<Func>> = vec![m.main.clone()];
        for c in m.classes.iter().filter(|c| user(c.span)) {
            fs.extend(c.methods.iter().cloned());
            for f in &c.fields {
                f.default.iter().for_each(|e| walk(e, &mut see));
            }
        }
        let mut i = 0;
        let mut sets: Vec<Rc<str>> = vec![];
        while i < fs.len() {
            let f = fs[i].clone();
            crate::resolve::each_closure(&f.body, &mut |g| fs.push(g.clone()));
            crate::effects::each_stmt(&f.body, &mut |s| {
                crate::resolve::walk_exprs(s, &mut see);
                let mut set = |t: &Expr| walk(t, &mut |x| if let EK::Attr(_, n) = &x.k { sets.push(n.clone()) });
                match &s.k {
                    SK::Assign(ts, _) => ts.iter().for_each(&mut set),
                    SK::Ann(t, ..) | SK::For(t, ..) => set(t),
                    SK::With(v, _) => v.iter().filter_map(|x| x.1.as_ref()).for_each(&mut set),
                    _ => {}
                }
            });
            i += 1;
        }
        k.extend(sets);
        for (a, b) in &m.imports {
            k.insert(a.clone());
            k.extend(b.split('.').map(|x| x.into()));
        }
        self.known = if open { HashSet::new() } else { k };
    }

    fn block(&mut self, b: &[Stmt]) {
        for s in b {
            crate::resolve::walk_exprs(s, &mut |e| self.one(e));
            match &s.k {
                SK::If(_, a, b) | SK::While(_, a, b) | SK::For(_, _, a, b) => {
                    self.block(a);
                    self.block(b)
                }
                SK::With(v, a) => {
                    let quiet = v.iter().any(|(e, _)| matches!(&e.k, EK::Call(f, ..) if matches!(&f.k, EK::Name(n, _) | EK::Attr(_, n) if matches!(&**n, "suppress" | "raises" | "assertRaises" | "assertRaisesRegex"))));
                    self.caught += quiet as u32;
                    self.block(a);
                    self.caught -= quiet as u32
                }
                SK::Match(_, cs) => cs.iter().for_each(|c| self.block(&c.body)),
                SK::Try(a, hs, b, c) => {
                    let quiet = expects(self.m, hs);
                    self.caught += quiet as u32;
                    self.block(a);
                    self.caught -= quiet as u32;
                    hs.iter().for_each(|h| self.block(&h.body));
                    self.block(b);
                    self.block(c)
                }
                SK::Def(f, _) => self.func(f),
                _ => {}
            }
        }
    }
    fn func(&mut self, f: &Rc<Func>) {
        f.decorators.iter().for_each(|d| self.expr(d));
        f.params.iter().filter_map(|p| p.default.as_ref()).for_each(|d| self.expr(d));
        self.block(&f.body)
    }
    fn expr(&mut self, e: &Expr) {
        walk(e, &mut |e| self.one(e))
    }
    fn one(&mut self, e: &Expr) {
        match &e.k {
            EK::Lambda(f) => self.func(f),
            EK::Call(f, a, kw) if self.caught == 0 => self.call(e, f, a, kw),
            EK::Attr(_, n) if self.caught == 0 && !self.known.is_empty() && !self.known.contains(n) && !n.starts_with("__") && matches!(self.m.res(e), None | Some(Res::Unresolved)) => {
                let mut d = Diag::err("E407", e.span, format!("nothing in this program has an attribute `{n}`"));
                if let Some(x) = closest(n, self.known.iter().map(|x| &**x)) {
                    let at = Span { s: e.span.e - n.len() as u32, e: e.span.e };
                    d = d.hint(format!("did you mean `{x}`?")).edit(at, x);
                }
                self.out.push(d);
            }
            _ => {}
        }
    }

    fn call(&mut self, e: &Expr, f: &Expr, a: &[Expr], kw: &[(Rc<str>, Expr)]) {
        // A spread could stand for anything.
        if a.iter().any(|x| matches!(x.k, EK::Star(_))) || kw.iter().any(|k| k.0.is_empty() || &*k.0 == "**") {
            return;
        }
        let (n, names): (usize, Vec<&str>) = (a.len(), kw.iter().map(|k| &*k.0).collect());
        match self.m.res(f) {
            Some(Res::Builtin(i)) => {
                let b = self.m.builtins[i as usize].clone();
                if let Some(why) = self.funcs.get(&*b).and_then(|s| fault(s, &b, n, &names)) {
                    self.out.push(Diag::err(why.0, e.span, why.1));
                }
                return;
            }
            Some(Res::Func(i)) => {
                let g = self.m.funcs[i as usize].clone();
                return self.report(e, bind(&g, 0, n, &names));
            }
            Some(Res::Class(c)) => {
                let k = &self.cs.v[c as usize];
                if k.is_enum || k.mixin.is_some() && self.cs.method(c, "__init__").is_none() || k.decl.as_ref().is_some_and(|d| !d.kw.is_empty() && d.span.s < self.m.user_len) {
                    return;
                }
                let made = self.cs.method(c, "__new__").or_else(|| self.cs.method(c, "__init__"));
                if self.cs.method(c, "__new__").is_some() && self.cs.method(c, "__init__").is_some() {
                    return;
                }
                if let Some((g, ..)) = made {
                    let short = k.name.clone();
                    return self.report(e, bind(&g, 1, n, &names).map(|x| (x.0, x.1.replace("`__init__`", &format!("`{short}`")).replace("`__new__`", &format!("`{short}`")))));
                }
                return;
            }
            Some(Res::Unresolved) | None => {
                // `@dataclass(...)` is part of the language, not a call that was looked up.
                if let EK::Name(b, _) | EK::Attr(_, b) = &f.k {
                    if matches!(&**b, "dataclass" | "field" | "lru_cache") && (matches!(f.k, EK::Name(..)) || matches!(&f.k, EK::Attr(o, _) if matches!(&o.k, EK::Name(m, _) if matches!(&**m, "dataclasses" | "functools")))) {
                        let k = if &**b == "lru_cache" { "functools.lru_cache" } else { b };
                        let w = self.funcs.get(k).and_then(|s| fault(s, b, n, &names));
                        return self.report(e, w);
                    }
                }
            }
            Some(_) => return,
        }
        let EK::Attr(o, name) = &f.k else { return };
        let on_class = matches!(self.m.res(o), Some(Res::Class(_))) || self.m.builtin(o).is_some();
        if on_class {
            return;
        }
        // Wrong for everything that has a method of this name?
        let mut first = None;
        let mut any = false;
        for t in &self.methods {
            if let Some(s) = t.get(&**name) {
                any = true;
                match fault(s, name, n, &names) {
                    Some(w) => first = first.or(Some(w)),
                    None => return,
                }
            }
        }
        for c in &self.cs.v {
            if c.fields.contains(name) || c.statics.iter().any(|s| s.0 == *name) || c.methods.contains_key("__getattr__") && c.decl.as_ref().is_some_and(|d| d.span.s < self.m.user_len) {
                return;
            }
            let Some((g, k)) = c.methods.get(name) else { continue };
            any = true;
            let skip = match k {
                MKind::Normal | MKind::Class => 1,
                MKind::Static => 0,
                _ => return,
            };
            if g.wrapped.get() || g.decorators.iter().any(|d| !matches!(&d.k, EK::Name(n, _) | EK::Attr(_, n) if matches!(&**n, "staticmethod" | "classmethod" | "abstractmethod" | "override" | "final"))) {
                return;
            }
            match bind(g, skip, n, &names) {
                Some(w) => first = Some(w),
                None => return,
            }
        }
        if any {
            self.report(e, first);
        }
    }
    fn report(&mut self, e: &Expr, w: Option<(&'static str, String)>) {
        if let Some((c, m)) = w {
            self.out.push(Diag::err(c, e.span, m));
        }
    }
}

/// Handlers that show a type error is part of the plan.
pub fn expects(m: &Module, hs: &[Handler]) -> bool {
    hs.iter().flat_map(|h| &h.types).any(|t| matches!(m.builtin(t), Some("TypeError" | "AttributeError")))
}

fn count(n: usize) -> String {
    if n == 1 { "1 argument".into() } else { format!("{n} arguments") }
}
fn fault(s: &Sig, name: &str, n: usize, kw: &[&str]) -> Option<(&'static str, String)> {
    let (lo, hi, ks) = s;
    if hi < lo {
        return None;
    }
    if n > *hi {
        let want = if *hi == 0 { "no arguments".into() } else if lo == hi { count(*hi) } else { format!("at most {}", count(*hi)) };
        return Some(("E431", format!("`{name}` takes {want}, got {n}")));
    }
    if let (Some(k), false) = (kw.iter().find(|k| !ks.contains(k)), ks.contains(&"*")) {
        return Some(("E432", format!("`{name}` has no parameter `{k}`")));
    }
    if n < *lo && kw.is_empty() {
        return Some(("E431", format!("`{name}` needs {}, got {n}", if lo == hi { count(*lo) } else { format!("at least {}", count(*lo)) })));
    }
    None
}
/// Why these arguments do not fit a function written in the language.
fn bind(f: &Func, skip: usize, n: usize, kw: &[&str]) -> Option<(&'static str, String)> {
    let ps = f.params.get(skip..)?;
    let nm = &f.name.split_once("__").filter(|x| !x.0.is_empty() && !x.1.is_empty()).map_or(&*f.name, |x| x.1);
    let nm = if f.name.starts_with("__") { &*f.name } else { nm };
    let pos: Vec<&Param> = ps.iter().take_while(|p| !p.star && !p.kwonly && !p.dstar).collect();
    if n > pos.len() && !ps.iter().any(|p| p.star) {
        return Some(("E431", format!("`{nm}` takes {}, got {n}", count(pos.len()))));
    }
    for k in kw {
        match ps.iter().position(|p| &*p.name == *k && !p.star && !p.dstar) {
            Some(i) if i < n && i < pos.len() => return Some(("E432", format!("`{nm}` gets `{k}` twice"))),
            Some(_) => {}
            None if ps.iter().any(|p| p.dstar) => {}
            None => return Some(("E432", format!("`{nm}` has no parameter `{k}`"))),
        }
    }
    let miss: Vec<String> = ps
        .iter()
        .enumerate()
        .filter(|(i, p)| !p.star && !p.dstar && p.default.is_none() && *i >= n && !kw.contains(&&*p.name))
        .map(|(_, p)| format!("`{}`", p.name))
        .collect();
    (!miss.is_empty()).then(|| ("E431", format!("`{nm}` is missing {}", miss.join(", "))))
}
