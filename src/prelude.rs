//! The standard library's table of contents. Items written in Tengwar itself live in `lib/*.tw`;
//! the rest are implemented by each engine.

/// module, items the engines implement, source of the rest
pub const MODULES: &[(&str, &str, &str)] = &[
    ("builtins", "", ""),
    (
        "math",
        "sqrt floor ceil trunc sin cos tan asin acos atan atan2 sinh cosh tanh exp log log2 log10 pow fabs fmod hypot \
         copysign isnan isinf isfinite pi e tau inf nan expm1 log1p gamma lgamma erf erfc cbrt exp2 asinh acosh atanh modf frexp \
         ldexp fsum remainder nextafter ulp sumprod fma _norm",
        include_str!("lib/math.tw"),
    ),
    ("collections", "defaultdict Counter deque OrderedDict namedtuple", include_str!("lib/collections.tw")),
    ("heapq", "", include_str!("lib/heapq.tw")),
    ("bisect", "", include_str!("lib/bisect.tw")),
    ("itertools", "tee", include_str!("lib/itertools.tw")),
    (
        "functools",
        "reduce cache lru_cache cmp_to_key total_ordering partial wraps update_wrapper cached_property _wrap _same",
        include_str!("lib/functools.tw"),
    ),
    ("random", "random getrandbits seed SystemRandom _new _seed _random _bits _copy", include_str!("lib/random.tw")),
    ("statistics", "", include_str!("lib/statistics.tw")),
    (
        "string",
        "ascii_lowercase ascii_uppercase ascii_letters digits punctuation hexdigits octdigits whitespace printable capwords",
        include_str!("lib/string.tw"),
    ),
    (
        "sys",
        "argv stdin.read stdin.readline stdin.readlines stdin stdout.write stdout.flush exit setrecursionlimit maxsize stdout stderr \
         getsizeof getrecursionlimit exc_info version version_info platform byteorder float_info executable implementation modules path \
         maxunicode intern getrefcount _redirect",
        include_str!("lib/sys.tw"),
    ),
    (
        "time",
        "time perf_counter monotonic sleep time_ns perf_counter_ns monotonic_ns process_time process_time_ns thread_time _offset",
        include_str!("lib/time.tw"),
    ),
    ("json", "loads dumps load dump", include_str!("lib/json.tw")),
    ("copy", "copy deepcopy", ""),
    (
        "os",
        "path.exists path.join path.basename path.dirname path.split path.splitext path.isabs path.normpath path.abspath path.isfile \
         path.isdir path.getsize path.getmtime path.expanduser path.realpath path.relpath path.commonprefix path.commonpath getenv listdir \
         getcwd remove unlink mkdir makedirs rmdir rename replace urandom sep linesep name getpid cpu_count environ",
        include_str!("lib/os.tw"),
    ),
    (
        "operator",
        "add sub mul truediv floordiv mod pow and_ or_ xor lshift rshift matmul concat iadd imul eq ne lt le gt ge is_ is_not itemgetter \
         attrgetter methodcaller contains getitem setitem delitem neg pos inv invert not_ truth abs index countOf indexOf _call",
        "",
    ),
    ("re", "compile match fullmatch search findall finditer sub subn split escape purge error I M S X A U IGNORECASE MULTILINE DOTALL VERBOSE \
      ASCII UNICODE NOFLAG Pattern Match", include_str!("lib/re.tw")),
    ("datetime", "", include_str!("lib/datetime.tw")),
    ("fractions", "", include_str!("lib/fractions.tw")),
    (
        "decimal",
        "ROUND_HALF_UP ROUND_HALF_EVEN ROUND_HALF_DOWN ROUND_UP ROUND_DOWN ROUND_CEILING ROUND_FLOOR ROUND_05UP",
        include_str!("lib/decimal.tw"),
    ),
    ("hashlib", "_digest", include_str!("lib/hashlib.tw")),
    ("hmac", "", include_str!("lib/hmac.tw")),
    ("zlib", "crc32 adler32", ""),
    (
        "base64",
        "b64encode b64decode urlsafe_b64encode urlsafe_b64decode standard_b64encode standard_b64decode encodebytes b16encode b16decode \
         b32encode b32decode b85encode b85decode",
        "",
    ),
    ("binascii", "hexlify unhexlify", include_str!("lib/binascii.tw")),
    ("secrets", "_bytes", include_str!("lib/secrets.tw")),
    ("uuid", "", include_str!("lib/uuid.tw")),
    ("io", "StringIO BytesIO", ""),
    ("csv", "", include_str!("lib/csv.tw")),
    ("textwrap", "", include_str!("lib/textwrap.tw")),
    ("contextlib", "", include_str!("lib/contextlib.tw")),
    ("calendar", "", include_str!("lib/calendar.tw")),
    ("html", "", include_str!("lib/html.tw")),
    ("pprint", "", include_str!("lib/pprint.tw")),
    ("struct", "", include_str!("lib/struct.tw")),
    ("urllib.parse", "", include_str!("lib/urlparse.tw")),
    ("queue", "", include_str!("lib/queue.tw")),
    ("types", "", include_str!("lib/types.tw")),
    ("numbers", "Number Complex Real Rational Integral", ""),
    ("graphlib", "", include_str!("lib/graphlib.tw")),
    ("fnmatch", "", include_str!("lib/fnmatch.tw")),
    ("logging", "", include_str!("lib/logging.tw")),
    ("argparse", "", include_str!("lib/argparse.tw")),
    ("pathlib", "", include_str!("lib/pathlib.tw")),
    ("shlex", "", include_str!("lib/shlex.tw")),
    ("colorsys", "", include_str!("lib/colorsys.tw")),
    ("warnings", "", include_str!("lib/warnings.tw")),
    ("platform", "", include_str!("lib/platform.tw")),
    ("dataclasses", "fields asdict astuple replace is_dataclass make_dataclass", ""),
    ("traceback", "format_exc print_exc", ""),
    ("gc", "collect", ""),
    ("inspect", "", include_str!("lib/inspect.tw")),
];
/// Modules whose own names are ordinary words of the language.
pub const LIKE_TYPING: &[&str] = &["typing", "__future__", "dataclasses", "abc", "enum", "collections.abc", "typing_extensions"];

pub const BUILTINS: &[&str] = &[
    "print", "len", "range", "int", "float", "str", "bool", "list", "dict", "set", "tuple", "frozenset", "sorted",
    "reversed", "enumerate", "zip", "map", "filter", "sum", "min", "max", "abs", "round", "divmod", "pow", "any", "all",
    "ord", "chr", "isinstance", "type", "hash", "repr", "input", "bin", "hex", "oct", "iter", "next", "open", "format",
    "exit", "quit", "super", "id", "callable", "__name__", "NotImplemented", "object",
    "Exception", "BaseException", "ValueError", "KeyError", "IndexError", "LookupError", "ZeroDivisionError", "ArithmeticError",
    "OverflowError", "TypeError", "AttributeError", "RuntimeError", "RecursionError", "NotImplementedError",
    "AssertionError", "StopIteration", "OSError", "IOError", "FileNotFoundError", "PermissionError", "EOFError",
    "MemoryError", "UnicodeDecodeError", "TimeoutError", "KeyboardInterrupt", "NameError",
    "SystemExit", "GeneratorExit", "StopAsyncIteration", "FloatingPointError", "BufferError", "ImportError", "ModuleNotFoundError",
    "UnboundLocalError", "ReferenceError", "SyntaxError", "SystemError", "UnicodeError", "UnicodeEncodeError", "FileExistsError",
    "IsADirectoryError", "NotADirectoryError", "InterruptedError", "ProcessLookupError", "ConnectionError", "BrokenPipeError",
    "ConnectionAbortedError", "ConnectionRefusedError", "ConnectionResetError", "Warning", "UserWarning", "DeprecationWarning",
    "RuntimeWarning", "bytes", "bytearray", "ascii", "issubclass", "hasattr", "getattr", "setattr", "delattr", "vars", "dir", "slice",
    "staticmethod", "classmethod", "property", "__raise_from__", "Ellipsis", "globals", "locals",
];

/// Names legal only inside annotations and class headers.
pub const TYPE_NAMES: &[&str] = &[
    "List", "Dict", "Set", "FrozenSet", "Tuple", "Optional", "Union", "Any", "Callable", "Iterable", "Iterator", "Sequence",
    "MutableSequence", "Mapping", "MutableMapping", "Deque", "DefaultDict", "Generator", "Collection", "Hashable", "Literal",
    "Final", "ClassVar", "NoReturn", "Self", "TypeVar", "Generic", "Protocol", "NamedTuple", "ABC", "abstractmethod", "Enum",
    "IntEnum", "StrEnum", "auto", "dataclass", "field", "Type", "Text", "Number", "annotations", "override", "cast", "TypeAlias",
    "TypedDict", "unique",
];

/// name, base, and the exception classes both engines know.
pub const EXCEPTIONS: &[(&str, &str)] = &[
    ("BaseException", ""),
    ("Exception", "BaseException"),
    ("KeyboardInterrupt", "BaseException"),
    ("ArithmeticError", "Exception"),
    ("ZeroDivisionError", "ArithmeticError"),
    ("OverflowError", "ArithmeticError"),
    ("LookupError", "Exception"),
    ("IndexError", "LookupError"),
    ("KeyError", "LookupError"),
    ("ValueError", "Exception"),
    ("UnicodeDecodeError", "UnicodeError"),
    ("TypeError", "Exception"),
    ("AttributeError", "Exception"),
    ("NameError", "Exception"),
    ("AssertionError", "Exception"),
    ("RuntimeError", "Exception"),
    ("RecursionError", "RuntimeError"),
    ("NotImplementedError", "RuntimeError"),
    ("StopIteration", "Exception"),
    ("EOFError", "Exception"),
    ("MemoryError", "Exception"),
    ("OSError", "Exception"),
    ("FileNotFoundError", "OSError"),
    ("PermissionError", "OSError"),
    ("TimeoutError", "OSError"),
    ("SystemExit", "BaseException"),
    ("GeneratorExit", "BaseException"),
    ("StopAsyncIteration", "Exception"),
    ("FloatingPointError", "ArithmeticError"),
    ("BufferError", "Exception"),
    ("ImportError", "Exception"),
    ("ModuleNotFoundError", "ImportError"),
    ("UnboundLocalError", "NameError"),
    ("ReferenceError", "Exception"),
    ("SyntaxError", "Exception"),
    ("SystemError", "Exception"),
    ("UnicodeError", "ValueError"),
    ("UnicodeEncodeError", "UnicodeError"),
    ("FileExistsError", "OSError"),
    ("IsADirectoryError", "OSError"),
    ("NotADirectoryError", "OSError"),
    ("InterruptedError", "OSError"),
    ("ProcessLookupError", "OSError"),
    ("ConnectionError", "OSError"),
    ("BrokenPipeError", "ConnectionError"),
    ("ConnectionAbortedError", "ConnectionError"),
    ("ConnectionRefusedError", "ConnectionError"),
    ("ConnectionResetError", "ConnectionError"),
    ("Warning", "Exception"),
    ("UserWarning", "Warning"),
    ("DeprecationWarning", "Warning"),
    ("RuntimeWarning", "Warning"),
    ("FrozenInstanceError", "AttributeError"),
];
pub fn exc_base(n: &str) -> Option<&'static str> {
    let n = if n == "IOError" { "OSError" } else { n };
    EXCEPTIONS.iter().find(|e| e.0 == n).map(|e| e.1)
}
pub fn exc_is(mut n: &str, base: &str) -> bool {
    let base = if base == "IOError" { "OSError" } else { base };
    loop {
        if n == base {
            return true;
        }
        match exc_base(n) {
            Some(b) if !b.is_empty() => n = b,
            _ => return false,
        }
    }
}

pub fn known_module(m: &str) -> bool {
    matches!(m, "os.path" | "urllib") || MODULES.iter().any(|x| x.0 == m)
}

/// One top-level `def` or `class` of a library module.
pub struct Chunk {
    /// Its name inside the module, such as `_down`.
    pub name: &'static str,
    /// The name programs know it by, or "" when only the library uses it.
    pub public: &'static str,
    pub text: &'static str,
    /// Names that pull it in as well.
    with: Vec<&'static str>,
    /// Library items it refers to, as (module, name).
    refs: Vec<(&'static str, &'static str)>,
}
fn words(t: &str) -> impl Iterator<Item = &str> {
    t.split(|c: char| !(c.is_alphanumeric() || c == '_')).filter(|w| !w.is_empty())
}
/// How a module's name is written in front of its items.
pub fn short(m: &str) -> &str {
    m.strip_prefix("urllib.").map_or(m, |_| "urlparse")
}
fn cut(m: &'static str, src: &'static str) -> Vec<Chunk> {
    let mut out: Vec<Chunk> = vec![];
    let mut start = 0;
    let mut at = 0;
    let mut head: Option<&'static str> = None;
    let mut with = vec![];
    let mut push = |a: usize, b: usize, head: &mut Option<&'static str>, with: &mut Vec<&'static str>| {
        if let Some(n) = head.take() {
            let text = &src[a..b];
            // `math__gcd` and `math.gcd` both name an item of the library.
            let refs = text
                .split(|c: char| !(c.is_alphanumeric() || c == '_' || c == '.'))
                .filter_map(|w| {
                    let (x, y) = w.split_once('.').filter(|w| !w.0.contains("__")).or_else(|| w.split_once("__"))?;
                    let y = y.split('.').next()?;
                    (!y.is_empty()).then_some(())?;
                    MODULES.iter().find(|k| short(k.0) == x).map(|k| (k.0, y))
                })
                .collect();
            let public = n.strip_prefix("_lazy_").or(n.strip_prefix("_const_")).unwrap_or(if n.starts_with('_') { "" } else { n });
            out.push(Chunk { name: n, public, text, with: std::mem::take(with), refs });
        }
    };
    let pre = short(m);
    for l in src.split_inclusive('\n') {
        let top = l.starts_with("def ") || l.starts_with("class ");
        if (top || l.starts_with('@') || l.starts_with('#')) && head.is_some() {
            push(start, at, &mut head, &mut with);
            start = at;
        }
        if let Some(w) = l.strip_prefix("# with: ") {
            with = w.split_whitespace().collect();
        }
        if top {
            let n = l[l.find(' ').unwrap() + 1..].split(['(', ':']).next().unwrap();
            head = n.strip_prefix(pre).and_then(|n| n.strip_prefix("__"));
        }
        at += l.len();
    }
    push(start, src.len(), &mut head, &mut with);
    out
}
struct Shelf {
    chunks: Vec<Chunk>,
    names: Vec<&'static str>,
    all: std::collections::HashSet<&'static str>,
}
fn shelf(m: &str) -> Option<std::rc::Rc<Shelf>> {
    type Shelves = std::collections::HashMap<&'static str, std::rc::Rc<Shelf>>;
    thread_local! { static SHELVES: std::cell::RefCell<Shelves> = Default::default(); }
    let (m, native, src) = MODULES.iter().find(|x| x.0 == m)?;
    Some(SHELVES.with(|s| {
        s.borrow_mut()
            .entry(*m)
            .or_insert_with(|| {
                let chunks = cut(m, src);
                let mut names: Vec<&'static str> = native.split_whitespace().filter(|n| !n.starts_with('_')).collect();
                chunks.iter().filter(|c| !c.public.is_empty() && !names.contains(&c.public)).map(|c| c.public).collect::<Vec<_>>().iter().for_each(|n| {
                    if !names.contains(n) {
                        names.push(n)
                    }
                });
                let all = native.split_whitespace().chain(names.iter().copied()).chain(chunks.iter().map(|c| c.name)).collect();
                std::rc::Rc::new(Shelf { chunks, names, all })
            })
            .clone()
    }))
}
/// The library code a program needs, by module: what it mentions, and what that uses in turn.
pub fn needed(src: &str, imported: &[std::rc::Rc<str>]) -> Vec<(&'static str, String)> {
    let said: std::collections::HashSet<&str> = words(src).collect();
    let mut picked: Vec<(&'static str, usize)> = vec![];
    let mut seen = std::collections::HashSet::new();
    let mut take = |m: &'static str, f: &dyn Fn(&Chunk) -> bool, picked: &mut Vec<(&'static str, usize)>| {
        let Some(s) = shelf(m) else { return };
        for (i, c) in s.chunks.iter().enumerate() {
            if f(c) && seen.insert((m, i)) {
                picked.push((m, i));
            }
        }
    };
    let mut i = 0;
    for m in imported {
        let m = if &**m == "os.path" { "os" } else { &**m };
        let Some((m, ..)) = MODULES.iter().find(|x| x.0 == m) else { continue };
        take(m, &|c| said.contains(c.public) || c.public.ends_with("Error") || c.with.iter().any(|w| said.contains(w)), &mut picked);
    }
    loop {
        while i < picked.len() {
            let (m, k) = picked[i];
            i += 1;
            let s = shelf(m).unwrap();
            for (m, n) in &s.chunks[k].refs {
                take(m, &|c| c.name == *n || c.public == *n, &mut picked);
            }
        }
        for (m, _) in picked.clone() {
            take(m, &|c| c.name == "_init", &mut picked);
        }
        if i == picked.len() {
            break;
        }
    }
    // In the order the library has them, so that a class comes after its base.
    let mut out: Vec<(&'static str, String)> = vec![];
    for (m, ..) in MODULES {
        let mut v: Vec<usize> = picked.iter().filter(|p| p.0 == *m).map(|p| p.1).collect();
        if !v.is_empty() {
            v.sort();
            let s = shelf(m).unwrap();
            out.push((m, v.iter().map(|i| s.chunks[*i].text).collect()));
        }
    }
    out
}
/// Everything a module offers.
pub fn names(m: &str) -> Vec<String> {
    shelf(m).map_or(vec![], |s| s.names.iter().map(|x| x.to_string()).collect())
}
/// Older spellings of library names.
pub fn alias(full: &str) -> &str {
    match full {
        "re.error" => "re.PatternError",
        "random.SystemRandom" => "random.Random",
        "time.clock_gettime" => "time.time",
        _ => full,
    }
}
/// Is this canonical name implemented (natively or in library source)?
pub fn known(full: &str) -> bool {
    if BUILTINS.contains(&full) {
        return true;
    }
    match full.split_once('.') {
        Some(("urllib", n)) => n.strip_prefix("parse.").is_some_and(|n| shelf("urllib.parse").is_some_and(|s| s.all.contains(n))),
        Some((m, n)) => shelf(m).is_some_and(|s| s.all.contains(n)),
        None => false,
    }
}
/// The module a bare name probably came from, e.g. `defaultdict`.
pub fn home(n: &str) -> Option<&'static str> {
    match n {
        "dataclass" | "field" => return Some("dataclasses"),
        "Enum" | "auto" => return Some("enum"),
        "ABC" | "abstractmethod" => return Some("abc"),
        _ if TYPE_NAMES.contains(&n) => return Some("typing"),
        _ => {}
    }
    ["math", "collections", "heapq", "itertools", "functools", "bisect", "copy", "random", "json", "datetime", "decimal", "fractions", "pathlib", "contextlib"]
        .into_iter()
        .find(|m| names(m).iter().any(|x| x == n))
}
