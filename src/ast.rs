//! Syntax tree. Tengwar's surface syntax is a subset of Python 3, so every
//! model that can write Python can already write Tengwar.
use std::cell::Cell;
use std::rc::Rc;

/// Byte range in the source.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct Span {
    pub s: u32,
    pub e: u32,
}
impl Span {
    pub fn to(self, o: Span) -> Span {
        Span { s: self.s, e: o.e.max(self.e) }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Op {
    Add,
    Sub,
    Mul,
    Div,
    FloorDiv,
    Mod,
    Pow,
    BitAnd,
    BitOr,
    BitXor,
    Shl,
    Shr,
    MatMul,
}
impl Op {
    pub fn sym(self) -> &'static str {
        match self {
            Op::Add => "+",
            Op::Sub => "-",
            Op::Mul => "*",
            Op::Div => "/",
            Op::FloorDiv => "//",
            Op::Mod => "%",
            Op::Pow => "**",
            Op::BitAnd => "&",
            Op::BitOr => "|",
            Op::BitXor => "^",
            Op::Shl => "<<",
            Op::Shr => ">>",
            Op::MatMul => "@",
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CmpOp {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    In,
    NotIn,
    Is,
    IsNot,
}
impl CmpOp {
    pub fn sym(self) -> &'static str {
        match self {
            CmpOp::Eq => "==",
            CmpOp::Ne => "!=",
            CmpOp::Lt => "<",
            CmpOp::Le => "<=",
            CmpOp::Gt => ">",
            CmpOp::Ge => ">=",
            CmpOp::In => "in",
            CmpOp::NotIn => "not in",
            CmpOp::Is => "is",
            CmpOp::IsNot => "is not",
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UnOp {
    Neg,
    Pos,
    Not,
    Inv,
}

/// Where a name lives, filled in by `resolve`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Res {
    Unresolved,
    /// Slot in the current function; `Scope::boxed` says whether it holds a shared cell.
    Local(u32),
    /// Captured from an enclosing function; `Scope::free_boxed` says whether it is a cell.
    Free(u32),
    Global(u32),
    /// Top-level function that is never rebound.
    Func(u32),
    Class(u32),
    /// Another name from the body of this class.
    Member(u32),
    /// Index into `Module::builtins`.
    Builtin(u32),
    /// Root of a dotted library path; index into `Module::lib`.
    Lib(u32),
}

#[derive(Clone, Debug)]
pub struct Expr {
    pub k: EK,
    pub span: Span,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CompKind {
    List,
    Set,
    Dict,
    Gen,
}

#[derive(Clone, Debug)]
pub struct CompFor {
    pub target: Expr,
    pub iter: Expr,
    pub ifs: Vec<Expr>,
}

#[derive(Clone, Debug)]
pub enum FPart {
    Lit(Rc<str>),
    /// value, conversion ('r', 's' or 0), format spec, text for `{x=}`
    Val(Box<Expr>, char, Option<Vec<FPart>>, Option<Rc<str>>),
}

#[derive(Clone, Debug)]
pub enum EK {
    Int(i64),
    BigInt(Rc<str>),
    Float(f64),
    Str(Rc<str>),
    Bytes(Rc<[u8]>),
    FStr(Vec<FPart>),
    Bool(bool),
    None,
    Ellipsis,
    Name(Rc<str>, Cell<Res>),
    Bin(Op, Box<Expr>, Box<Expr>),
    Un(UnOp, Box<Expr>),
    And(Vec<Expr>),
    Or(Vec<Expr>),
    Cmp(Box<Expr>, Vec<(CmpOp, Expr)>),
    Call(Box<Expr>, Vec<Expr>, Vec<(Rc<str>, Expr)>),
    Attr(Box<Expr>, Rc<str>),
    Index(Box<Expr>, Box<Expr>),
    Slice(Box<Expr>, Option<Box<Expr>>, Option<Box<Expr>>, Option<Box<Expr>>),
    List(Vec<Expr>),
    Tuple(Vec<Expr>),
    Set(Vec<Expr>),
    /// `None` key means `**mapping`
    Dict(Vec<(Option<Expr>, Expr)>),
    Comp(CompKind, Box<Expr>, Option<Box<Expr>>, Vec<CompFor>),
    Lambda(Rc<Func>),
    IfExp(Box<Expr>, Box<Expr>, Box<Expr>),
    Walrus(Box<Expr>, Box<Expr>),
    Star(Box<Expr>),
    Yield(Option<Box<Expr>>),
    YieldFrom(Box<Expr>),
}

#[derive(Clone, Debug)]
pub struct Param {
    pub name: Rc<str>,
    pub ann: Option<Expr>,
    pub default: Option<Expr>,
    pub span: Span,
    pub star: bool,
    /// `**name`
    pub dstar: bool,
    pub kwonly: bool,
    pub res: Cell<Res>,
}

#[derive(Debug)]
pub struct Func {
    pub id: u32,
    pub name: Rc<str>,
    pub params: Vec<Param>,
    pub ret: Option<Expr>,
    pub body: Vec<Stmt>,
    pub decorators: Vec<Expr>,
    pub span: Span,
    pub doc: Option<(Rc<str>, Span)>,
    pub is_lambda: bool,
    pub has_yield: Cell<bool>,
    /// `outer.<locals>.inner`, for functions inside functions.
    pub qual: std::cell::RefCell<Option<Rc<str>>>,
    /// A decorator of the program's own replaces this function.
    pub wrapped: Cell<bool>,
    /// Filled in by `resolve`.
    pub scope: std::cell::RefCell<Scope>,
    /// Set at the first call: 1 when calls need care, otherwise two more than the number of slots.
    pub plain: Cell<u32>,
}

#[derive(Debug, Default, Clone)]
pub struct Scope {
    /// Name of every slot.
    pub locals: Vec<Rc<str>>,
    /// Slots that need a heap cell, because a closure shares a variable that changes.
    pub boxed: Vec<bool>,
    pub free_boxed: Vec<bool>,
    /// Cells to capture when the closure is made, as seen from the enclosing function.
    pub captures: Vec<Res>,
    pub free_names: Vec<Rc<str>>,
}

#[derive(Debug)]
pub struct Class {
    pub id: u32,
    pub name: Rc<str>,
    /// `P = namedtuple("Point", ...)` prints as `Point`.
    pub shown: Option<Rc<str>>,
    pub bases: Vec<Expr>,
    pub fields: Vec<FieldDecl>,
    pub methods: Vec<Rc<Func>>,
    /// `__radd__ = __add__`: another name for a method.
    pub also: Vec<(Rc<str>, Rc<str>)>,
    /// Classes defined inside this one.
    pub inner: Vec<Rc<Class>>,
    /// `Outer.Inner` or `make.<locals>.Thing`
    pub qual: std::cell::RefCell<Rc<str>>,
    /// The variable that holds a class defined inside a function or block.
    pub slot: Cell<Res>,
    pub wrapped: Cell<bool>,
    /// `metaclass=...` and other class keywords.
    pub kw: Vec<(Rc<str>, Expr)>,
    pub decorators: Vec<Expr>,
    pub span: Span,
    pub doc: Option<(Rc<str>, Span)>,
}
impl Class {
    pub fn is_dataclass(&self) -> bool {
        self.decorators.iter().any(|d| {
            let n = match &d.k {
                EK::Call(f, _, _) => &f.k,
                k => k,
            };
            match n {
                EK::Name(n, _) => &**n == "dataclass",
                EK::Attr(_, n) => &**n == "dataclass",
                _ => false,
            }
        })
    }
    pub fn dataclass_flag(&self, flag: &str) -> bool {
        self.decorators.iter().any(|d| match &d.k {
            EK::Call(_, _, kw) => kw.iter().any(|(k, v)| &**k == flag && matches!(v.k, EK::Bool(true))),
            _ => false,
        })
    }
}

#[derive(Debug, Clone)]
pub struct FieldDecl {
    pub name: Rc<str>,
    pub ann: Option<Expr>,
    pub default: Option<Expr>,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct Stmt {
    pub k: SK,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct Handler {
    pub types: Vec<Expr>,
    pub name: Option<Expr>,
    pub body: Vec<Stmt>,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub enum Pat {
    Wild,
    Bind(Expr),
    Lit(Expr),
    /// Dotted constant such as `Color.RED`
    Value(Expr),
    Seq(Vec<Pat>, Option<usize>),
    Star(Option<Expr>),
    Class(Expr, Vec<Pat>, Vec<(Rc<str>, Pat)>),
    Map(Vec<(Expr, Pat)>),
    Or(Vec<Pat>),
    As(Box<Pat>, Expr),
}

#[derive(Clone, Debug)]
pub struct Case {
    pub pat: Pat,
    pub guard: Option<Expr>,
    pub body: Vec<Stmt>,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub enum SK {
    Expr(Expr),
    Assign(Vec<Expr>, Expr),
    Aug(Expr, Op, Expr),
    Ann(Expr, Expr, Option<Expr>),
    If(Expr, Vec<Stmt>, Vec<Stmt>),
    While(Expr, Vec<Stmt>, Vec<Stmt>),
    For(Expr, Expr, Vec<Stmt>, Vec<Stmt>),
    Def(Rc<Func>, Expr),
    Class(Rc<Class>),
    Return(Option<Expr>),
    Raise(Option<Expr>),
    Try(Vec<Stmt>, Vec<Handler>, Vec<Stmt>, Vec<Stmt>),
    With(Vec<(Expr, Option<Expr>)>, Vec<Stmt>),
    Assert(Expr, Option<Expr>),
    Match(Expr, Vec<Case>),
    Pass,
    Break,
    Continue,
    Global(Vec<Rc<str>>),
    Nonlocal(Vec<Rc<str>>),
    /// module, alias
    Import(Vec<(Rc<str>, Rc<str>)>),
    /// module, [(name, alias)]
    From(Rc<str>, Vec<(Rc<str>, Rc<str>)>),
    Del(Vec<Expr>),
    TypeAlias(Rc<str>, Expr),
}

#[derive(Debug)]
pub struct Module {
    pub body: Vec<Stmt>,
    /// Top-level code as a function.
    pub main: Rc<Func>,
    pub funcs: Vec<Rc<Func>>,
    pub classes: Vec<Rc<Class>>,
    pub aliases: std::collections::HashMap<Rc<str>, Expr>,
    /// Canonical dotted names of every library item the program touches.
    pub builtins: Vec<Rc<str>>,
    /// Dotted library paths: canonical name, number of dots, what it refers to.
    pub lib: Vec<(Rc<str>, usize, Res)>,
    /// Globals that some function reads or writes (the rest can live in registers).
    pub shared: Vec<bool>,
    pub globals: Vec<Rc<str>>,
    /// alias -> module
    pub imports: std::collections::HashMap<Rc<str>, Rc<str>>,
    /// alias -> (module, name)
    pub from_imports: std::collections::HashMap<Rc<str>, (Rc<str>, Rc<str>)>,
    /// Spans at or past this offset belong to library code, not the user's file.
    pub user_len: u32,
    /// The program looks at what caused an exception.
    pub asks_cause: bool,
}

impl Module {
    /// What a (possibly dotted) name refers to.
    pub fn res(&self, e: &Expr) -> Option<Res> {
        let mut dots = 0;
        let mut x = e;
        loop {
            match &x.k {
                EK::Attr(b, _) => {
                    dots += 1;
                    x = b;
                }
                EK::Name(_, r) => {
                    return match r.get() {
                        Res::Lib(i) => {
                            let (_, d, r) = &self.lib[i as usize];
                            (*d == dots).then_some(*r)
                        }
                        r if dots == 0 => Some(r),
                        _ => None,
                    }
                }
                _ => return None,
            }
        }
    }
    pub fn builtin(&self, e: &Expr) -> Option<&str> {
        match self.res(e)? {
            Res::Builtin(i) => Some(&self.builtins[i as usize]),
            _ => None,
        }
    }
}

/// The same `Rc` for the same name, so that comparing two names is mostly comparing two pointers.
pub fn intern(n: &str) -> Rc<str> {
    thread_local! { static ALL: std::cell::RefCell<std::collections::HashSet<Rc<str>>> = Default::default(); }
    ALL.with(|a| {
        let mut a = a.borrow_mut();
        if let Some(x) = a.get(n) {
            return x.clone();
        }
        let x: Rc<str> = n.into();
        a.insert(x.clone());
        x
    })
}
pub fn name(n: &str, span: Span) -> Expr {
    Expr { k: EK::Name(intern(n), Cell::new(Res::Unresolved)), span }
}

// ---------------------------------------------------------------- diagnostics

#[derive(Clone, Debug)]
pub struct Edit {
    pub span: Span,
    pub text: String,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Sev {
    Error,
    Warning,
}

#[derive(Clone, Debug)]
pub struct Diag {
    pub code: &'static str,
    pub sev: Sev,
    pub msg: String,
    pub span: Span,
    pub hint: Option<String>,
    /// Edits that resolve the problem without changing intent.
    pub fix: Vec<Edit>,
}
impl Diag {
    pub fn err(code: &'static str, span: Span, msg: impl Into<String>) -> Diag {
        Diag { code, sev: Sev::Error, msg: msg.into(), span, hint: None, fix: vec![] }
    }
    pub fn warn(code: &'static str, span: Span, msg: impl Into<String>) -> Diag {
        Diag { sev: Sev::Warning, ..Diag::err(code, span, msg) }
    }
    pub fn hint(mut self, h: impl Into<String>) -> Diag {
        self.hint = Some(h.into());
        self
    }
    pub fn edit(mut self, span: Span, text: impl Into<String>) -> Diag {
        self.fix.push(Edit { span, text: text.into() });
        self
    }
}

/// 1-based line and column.
pub fn line_col(src: &str, off: u32) -> (usize, usize) {
    let off = (off as usize).min(src.len());
    let b = &src.as_bytes()[..off];
    let line = b.iter().filter(|c| **c == b'\n').count() + 1;
    let start = b.iter().rposition(|c| *c == b'\n').map_or(0, |i| i + 1);
    (line, String::from_utf8_lossy(&b[start..]).chars().count() + 1)
}
