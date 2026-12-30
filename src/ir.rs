//! The small typed language between the checker and the machine-code generator.
//! Every value is one 64-bit slot: an integer/bool (`I`), a float (`F`) or a heap pointer (`P`).
use std::rc::Rc;

#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
pub enum Rep {
    I,
    F,
    P,
    /// No value.
    V,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Cc {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum IOp {
    Add,
    Sub,
    Mul,
    /// Arithmetic that cannot overflow.
    AddW,
    SubW,
    MulW,
    Div,
    Mod,
    And,
    Or,
    Xor,
    Shl,
    Shr,
}
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum FOp {
    Add,
    Sub,
    Mul,
    Div,
}

#[derive(Clone, Debug)]
pub enum E {
    I(i64),
    F(f64),
    S(Rc<str>),
    Null,
    L(u32),
    G(u32),
    /// Field load: base, byte offset, representation.
    Load(Box<E>, i32, Rep),
    Rt(&'static str, Vec<E>),
    Call(u32, Vec<E>),
    /// Closure, arguments, result.
    CallPtr(Box<E>, Vec<E>, Rep),
    BinI(IOp, Box<E>, Box<E>),
    /// `(a * b) % m` or `(a * b) & m`, exact even when the product overflows.
    MulThen(IOp, Box<E>, Box<E>, Box<E>),
    BinF(FOp, Box<E>, Box<E>),
    CmpI(Cc, Box<E>, Box<E>),
    CmpF(Cc, Box<E>, Box<E>),
    Not(Box<E>),
    NegI(Box<E>),
    NegF(Box<E>),
    AbsF(Box<E>),
    Sqrt(Box<E>),
    I2F(Box<E>),
    /// Same, but hands over to the exact engine when the int does not fit a float.
    I2N(Box<E>),
    /// Float result that may stand for an int: hand over past 2^53.
    ChkN(Box<E>),
    /// Truncate a float known to be in range.
    F2I(Box<E>),
    /// `int / int`
    DivII(Box<E>, Box<E>),
    /// Join strings.
    Cat(Vec<E>),
    /// Type id from an object's header.
    TypeId(Box<E>),
    /// Address of a function instance.
    FnAddr(u32),
    /// Reinterpret a float as slot bits, and back.
    Bits(Box<E>),
    FromBits(Box<E>, Rep),
    If(Box<E>, Box<E>, Box<E>),
    Block(Vec<St>, Box<E>),
    /// list, index, element representation, index known non-negative
    ListGet(Box<E>, Box<E>, Rep, bool),
    /// No bounds check at all.
    ListGetU(Box<E>, Box<E>, Rep),
    ListLen(Box<E>),
    /// Code point of `s[i]`.
    StrCode(Box<E>, Box<E>),
    /// Function instance with captured slots.
    Closure(u32, Vec<E>),
    /// Heap object: type id, slots.
    Obj(u32, Vec<E>),
}

#[derive(Clone, Debug)]
pub enum St {
    Do(E),
    Let(u32, E),
    SetG(u32, E),
    Store(E, i32, E),
    ListSet(E, E, E, bool),
    /// list, value
    Push(E, E),
    If(E, Vec<St>, Vec<St>),
    /// id, condition, body, step
    Loop(u32, Option<E>, Vec<St>, Vec<St>),
    Break(u32),
    Continue(u32),
    Ret(Option<E>),
    /// body, local receiving the exception object, handler
    Try(Vec<St>, u32, Vec<St>),
    /// Statements that run outside the innermost `n` handlers.
    Outside(u32, Vec<St>),
    /// Hand the whole program to the reference engine.
    Deopt,
}

pub struct FnIr {
    pub name: String,
    pub params: Vec<u32>,
    /// Local holding the closure object, when the function is one.
    pub env: Option<u32>,
    pub locals: Vec<Rep>,
    pub ret: Rep,
    pub body: Vec<St>,
}

/// Runtime type descriptors.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum RtTy {
    Nil,
    Int,
    Float,
    Num,
    Bool,
    Str,
    NoneT,
    /// Boxed value that carries its own type.
    Dyn,
    Fn,
    File,
    /// element, flavour
    List(u32, LK),
    Tuple(Vec<u32>),
    Dict(u32, u32),
    Set(u32, bool),
    Class(u32),
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum LK {
    List,
    Deque,
    /// `tuple[T, ...]`
    Tuple,
    /// Consumed as it is read.
    Iter,
}
pub const T_INT: u32 = 1;
pub const T_FLOAT: u32 = 2;
pub const T_BOOL: u32 = 3;
pub const T_STR: u32 = 4;
pub const T_NONE: u32 = 5;
pub const T_DYN: u32 = 6;
pub const T_FN: u32 = 7;
pub const T_FILE: u32 = 8;
pub const T_LIST_DYN: u32 = 9;
pub const T_DICT_DYN: u32 = 10;
pub const T_NUM: u32 = 11;
/// Class `c` has type id `T_CLASS0 + c`.
pub const T_CLASS0: u32 = 14;
/// Arguments of an exception, and a list of text.
pub const T_ARGS: u32 = 12;
pub const T_STRS: u32 = 13;
pub fn base_types() -> Vec<RtTy> {
    use RtTy::*;
    vec![Nil, Int, Float, Bool, Str, NoneT, Dyn, Fn, File, List(T_DYN, LK::List), Dict(T_STR, T_DYN), Num, List(T_DYN, LK::Tuple), List(T_STR, LK::List)]
}

#[derive(Clone, Default, Debug)]
pub struct ClassRt {
    pub name: String,
    pub parent: Option<u32>,
    /// name, type, and whether it is shown (1) and compared (2)
    pub fields: Vec<(String, u32, u8)>,
    pub dataclass: bool,
    pub ordered: bool,
    pub hashable: bool,
    pub is_enum: bool,
    pub is_exc: bool,
    /// Compiled `__eq__`, `__hash__`, `__lt__`, `__str__`, `__repr__`.
    pub eq: Option<u32>,
    pub hash: Option<u32>,
    pub lt: Option<u32>,
    pub str: Option<u32>,
    pub repr: Option<u32>,
}

pub struct Program {
    pub fns: Vec<FnIr>,
    pub main: u32,
    pub types: Vec<RtTy>,
    pub classes: Vec<ClassRt>,
    pub globals: usize,
}

/// Replace checker instance numbers by function numbers.
pub fn renumber(b: &mut [St], map: &[u32]) {
    each_e(b, &mut |e| match e {
        E::Call(i, _) | E::Closure(i, _) | E::FnAddr(i) => *i = map[*i as usize],
        _ => {}
    });
}
/// Visit every expression, outermost first.
pub fn each_e(b: &mut [St], f: &mut dyn FnMut(&mut E)) {
    for s in b {
        match s {
            St::Do(e) | St::Let(_, e) | St::SetG(_, e) | St::Ret(Some(e)) => walk_e(e, f),
            St::Store(a, _, b) | St::Push(a, b) => {
                walk_e(a, f);
                walk_e(b, f)
            }
            St::ListSet(a, b, c, _) => {
                walk_e(a, f);
                walk_e(b, f);
                walk_e(c, f)
            }
            St::If(c, a, b) => {
                walk_e(c, f);
                each_e(a, f);
                each_e(b, f)
            }
            St::Loop(_, c, a, b) => {
                c.iter_mut().for_each(|c| walk_e(c, f));
                each_e(a, f);
                each_e(b, f)
            }
            St::Try(a, _, b) => {
                each_e(a, f);
                each_e(b, f)
            }
            St::Outside(_, a) => each_e(a, f),
            St::Ret(None) | St::Break(_) | St::Continue(_) | St::Deopt => {}
        }
    }
}
pub fn walk_e(e: &mut E, f: &mut dyn FnMut(&mut E)) {
    f(e);
    match e {
        E::Load(a, ..)
        | E::Not(a)
        | E::NegI(a)
        | E::NegF(a)
        | E::AbsF(a)
        | E::Sqrt(a)
        | E::I2F(a)
        | E::I2N(a)
        | E::ChkN(a)
        | E::F2I(a)
        | E::TypeId(a)
        | E::Bits(a)
        | E::FromBits(a, _)
        | E::ListLen(a) => walk_e(a, f),
        E::BinI(_, a, b)
        | E::BinF(_, a, b)
        | E::CmpI(_, a, b)
        | E::CmpF(_, a, b)
        | E::DivII(a, b)
        | E::ListGet(a, b, ..)
        | E::ListGetU(a, b, _)
        | E::StrCode(a, b) => {
            walk_e(a, f);
            walk_e(b, f)
        }
        E::If(a, b, c) | E::MulThen(_, a, b, c) => {
            walk_e(a, f);
            walk_e(b, f);
            walk_e(c, f)
        }
        E::Rt(_, v) | E::Call(_, v) | E::Closure(_, v) | E::Obj(_, v) | E::Cat(v) => v.iter_mut().for_each(|e| walk_e(e, f)),
        E::CallPtr(a, v, _) => {
            walk_e(a, f);
            v.iter_mut().for_each(|e| walk_e(e, f))
        }
        E::Block(s, a) => {
            each_e(s, f);
            walk_e(a, f)
        }
        E::I(_) | E::F(_) | E::S(_) | E::Null | E::L(_) | E::G(_) | E::FnAddr(_) => {}
    }
}
