//! The standard library's table of contents. Items written in Tengwar itself live in `lib/*.tw`;
//! the rest are implemented by each engine.

/// module, items the engines implement, source of the rest
pub const MODULES: &[(&str, &str, &str)] = &[
    ("builtins", "", ""),
    (
        "math",
        "sqrt floor ceil trunc sin cos tan asin acos atan atan2 sinh cosh tanh exp log log2 log10 pow fabs fmod hypot \
         copysign isnan isinf isfinite pi e tau inf nan",
        include_str!("lib/math.tw"),
    ),
    ("collections", "defaultdict Counter deque OrderedDict", ""),
    ("heapq", "", include_str!("lib/heapq.tw")),
    ("bisect", "", include_str!("lib/bisect.tw")),
    ("itertools", "", include_str!("lib/itertools.tw")),
    ("functools", "reduce cache lru_cache cmp_to_key total_ordering", include_str!("lib/functools.tw")),
    ("random", "random getrandbits seed", include_str!("lib/random.tw")),
    ("statistics", "", include_str!("lib/statistics.tw")),
    ("string", "ascii_lowercase ascii_uppercase ascii_letters digits punctuation hexdigits whitespace", ""),
    ("sys", "argv stdin.read stdin.readline stdin.readlines stdin stdout.write stdout.flush exit setrecursionlimit maxsize", ""),
    ("time", "time perf_counter monotonic sleep", ""),
    ("json", "loads dumps", ""),
    ("copy", "copy deepcopy", ""),
    ("os", "path.exists getenv", ""),
    ("operator", "add sub mul itemgetter", ""),
];

pub const BUILTINS: &[&str] = &[
    "print", "len", "range", "int", "float", "str", "bool", "list", "dict", "set", "tuple", "frozenset", "sorted",
    "reversed", "enumerate", "zip", "map", "filter", "sum", "min", "max", "abs", "round", "divmod", "pow", "any", "all",
    "ord", "chr", "isinstance", "type", "hash", "repr", "input", "bin", "hex", "oct", "iter", "next", "open", "format",
    "exit", "quit", "super", "id", "callable", "__name__", "NotImplemented", "object",
    "Exception", "BaseException", "ValueError", "KeyError", "IndexError", "LookupError", "ZeroDivisionError", "ArithmeticError",
    "OverflowError", "TypeError", "AttributeError", "RuntimeError", "RecursionError", "NotImplementedError",
    "AssertionError", "StopIteration", "OSError", "IOError", "FileNotFoundError", "PermissionError", "EOFError",
    "MemoryError", "UnicodeDecodeError", "TimeoutError", "KeyboardInterrupt", "NameError",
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
    ("UnicodeDecodeError", "ValueError"),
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
    m == "os.path" || MODULES.iter().any(|x| x.0 == m)
}
pub fn source(m: &str) -> &'static str {
    MODULES.iter().find(|x| x.0 == m).map_or("", |x| x.2)
}
pub fn deps(m: &str) -> &'static [&'static str] {
    match m {
        "random" | "statistics" => &["math"],
        _ => &[],
    }
}
/// Everything a module offers.
pub fn names(m: &str) -> Vec<String> {
    let Some((_, native, src)) = MODULES.iter().find(|x| x.0 == m) else { return vec![] };
    let mut v: Vec<String> = native.split_whitespace().map(String::from).collect();
    let pre = format!("def {m}__");
    for l in src.lines() {
        if let Some(r) = l.strip_prefix(&*pre) {
            let n = r.split('(').next().unwrap();
            if !n.starts_with('_') {
                v.push(n.to_string())
            }
        }
    }
    v
}
/// Is this canonical name implemented (natively or in library source)?
pub fn known(full: &str) -> bool {
    if BUILTINS.contains(&full) {
        return true;
    }
    match full.split_once('.') {
        Some((m, n)) => names(m).iter().any(|x| x == n),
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
    ["math", "collections", "heapq", "itertools", "functools", "bisect", "copy", "random", "json"]
        .into_iter()
        .find(|m| names(m).iter().any(|x| x == n))
}
