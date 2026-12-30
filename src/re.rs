//! Regular expressions with Python's syntax and meaning: a compiler to a small instruction set and a
//! backtracking matcher that keeps its own stack, so no pattern can overflow the machine's.
use std::collections::HashMap;
use std::rc::Rc;

pub const I: u32 = 2;
pub const M: u32 = 8;
pub const S: u32 = 16;
pub const U: u32 = 32;
pub const X: u32 = 64;
pub const A: u32 = 256;

#[derive(Debug, Clone)]
enum Item {
    One(char),
    Range(char, char),
    /// `\d`, `\w`, `\s`, and whether it is the capital one
    Kind(char, bool),
}
#[derive(Debug, Clone)]
struct Set {
    items: Vec<Item>,
    neg: bool,
    fold: bool,
    ascii: bool,
    /// Answers for characters below 128.
    low: [bool; 128],
}
#[derive(Debug, Clone)]
enum Node {
    Empty,
    Char(char, bool),
    Any(bool),
    Set(Rc<Set>),
    Seq(Vec<Node>),
    Alt(Vec<Node>),
    Group(Option<usize>, Box<Node>),
    Rep(Box<Node>, u32, u32, Greed),
    Ref(usize, bool),
    At(Pos),
    Look { behind: bool, neg: bool, n: Box<Node>, width: usize },
    Atomic(Box<Node>),
    Cond(usize, Box<Node>, Box<Node>),
}
#[derive(Debug, Clone, Copy, PartialEq)]
enum Greed {
    Max,
    Min,
    Own,
}
#[derive(Debug, Clone, Copy)]
enum Pos {
    Start,
    LineStart,
    End,
    LineEnd,
    Last,
    Word(bool),
    NotWord(bool),
}
#[derive(Debug)]
enum Op {
    Char(char),
    Fold(char),
    Any(bool),
    Set(Rc<Set>),
    Split(usize, usize),
    Jmp(usize),
    Save(usize),
    Mark(usize),
    /// Leave the loop when the body matched nothing.
    Moved(usize),
    /// A repeated single character: which, least, most, greedy.
    Run(One, u32, u32, Greed),
    Ref(usize, bool),
    At(Pos),
    Look { neg: bool, back: usize, end: usize },
    Atomic(usize),
    Cond(usize, usize),
    Done,
}
#[derive(Debug, Clone)]
enum One {
    Char(char),
    Fold(char),
    Any(bool),
    Set(Rc<Set>),
}
pub struct Prog {
    pub pattern: String,
    pub flags: u32,
    pub groups: usize,
    pub names: Vec<(String, usize)>,
    /// The pattern was `bytes`.
    pub bytes: bool,
    code: Vec<Op>,
    marks: usize,
    /// A character every match starts with.
    first: Option<char>,
    ascii: bool,
}
pub struct Fail {
    pub msg: String,
    pub pos: usize,
}
/// Text to search: bytes when it is all ASCII.
#[derive(Clone, Copy)]
pub enum Text<'a> {
    B(&'a [u8]),
    C(&'a [char]),
}
impl Text<'_> {
    fn at(&self, i: usize) -> char {
        match self {
            Text::B(b) => b[i] as char,
            Text::C(c) => c[i],
        }
    }
    pub fn len(&self) -> usize {
        match self {
            Text::B(b) => b.len(),
            Text::C(c) => c.len(),
        }
    }
}
/// Start and end of each group, and the group that closed last.
pub type Spans = (Vec<Option<(usize, usize)>>, Option<usize>);

fn lower(c: char) -> char {
    let mut l = c.to_lowercase();
    match (l.next(), l.next()) {
        (Some(x), None) => x,
        _ => c,
    }
}
fn is_word(c: char, ascii: bool) -> bool {
    c == '_' || if ascii { c.is_ascii_alphanumeric() } else { c.is_alphanumeric() }
}
fn is_kind(c: char, k: char, ascii: bool) -> bool {
    match k {
        'd' if ascii || c.is_ascii() => c.is_ascii_digit(),
        'd' => c.is_numeric() && c.to_digit(10).is_none() && crate::num::str_test(&c.to_string(), "isdecimal"),
        's' => matches!(c, ' ' | '\t' | '\n' | '\r' | '\x0b' | '\x0c') || !ascii && crate::num::is_space(c),
        _ => is_word(c, ascii),
    }
}
impl Set {
    fn new(items: Vec<Item>, neg: bool, fold: bool, ascii: bool) -> Rc<Set> {
        let mut s = Set { items, neg, fold, ascii, low: [false; 128] };
        for i in 0..128u8 {
            s.low[i as usize] = s.slow(i as char);
        }
        Rc::new(s)
    }
    fn raw(&self, c: char) -> bool {
        self.items.iter().any(|i| match i {
            Item::One(x) => *x == c,
            Item::Range(a, b) => (*a..=*b).contains(&c),
            Item::Kind(k, not) => is_kind(c, *k, self.ascii) != *not,
        })
    }
    fn slow(&self, c: char) -> bool {
        let hit = self.raw(c) || self.fold && (self.raw(lower(c)) || c.to_uppercase().next().is_some_and(|u| self.raw(u)));
        hit != self.neg
    }
    fn has(&self, c: char) -> bool {
        if (c as u32) < 128 {
            self.low[c as usize]
        } else {
            self.slow(c)
        }
    }
}
impl One {
    fn has(&self, c: char) -> bool {
        match self {
            One::Char(x) => *x == c,
            One::Fold(x) => *x == c || lower(c) == *x,
            One::Any(nl) => *nl || c != '\n',
            One::Set(s) => s.has(c),
        }
    }
}

struct P {
    c: Vec<char>,
    i: usize,
    flags: u32,
    groups: usize,
    names: Vec<(String, usize)>,
    open: Vec<usize>,
    /// Groups inside a look-behind may not be referred to yet.
    depth: usize,
}
type Q<T> = Result<T, Fail>;

impl P {
    fn fail<T>(&self, msg: impl Into<String>, pos: usize) -> Q<T> {
        Err(Fail { msg: msg.into(), pos })
    }
    fn peek(&self) -> Option<char> {
        self.c.get(self.i).copied()
    }
    fn eat(&mut self, x: char) -> bool {
        let y = self.peek() == Some(x);
        self.i += y as usize;
        y
    }
    fn is(&self, f: u32) -> bool {
        self.flags & f != 0
    }
    fn alt(&mut self) -> Q<Node> {
        let mut v = vec![self.seq()?];
        while self.eat('|') {
            v.push(self.seq()?);
        }
        Ok(if v.len() == 1 { v.pop().unwrap() } else { Node::Alt(v) })
    }
    fn seq(&mut self) -> Q<Node> {
        let mut v = vec![];
        while let Some(c) = self.peek() {
            if c == '|' || c == ')' {
                break;
            }
            if self.is(X) {
                if c.is_whitespace() {
                    self.i += 1;
                    continue;
                }
                if c == '#' {
                    while self.peek().is_some_and(|c| c != '\n') {
                        self.i += 1;
                    }
                    continue;
                }
            }
            let at = self.i;
            let n = self.atom()?;
            let n = self.repeat(n, at)?;
            v.push(n);
        }
        Ok(match v.len() {
            0 => Node::Empty,
            1 => v.pop().unwrap(),
            _ => Node::Seq(v),
        })
    }
    fn repeat(&mut self, mut n: Node, at: usize) -> Q<Node> {
        let mut done = false;
        loop {
            if self.is(X) {
                while self.peek().is_some_and(|c| c.is_whitespace()) {
                    self.i += 1;
                }
            }
            let st = self.i;
            let (a, b) = match self.peek() {
                Some('*') => (0, u32::MAX),
                Some('+') => (1, u32::MAX),
                Some('?') => (0, 1),
                Some('{') => match self.braces() {
                    Some(r) => r,
                    None => return Ok(n),
                },
                _ => return Ok(n),
            };
            if self.c[st] != '{' {
                self.i += 1;
            }
            if a > b {
                return self.fail("min repeat greater than max repeat", st);
            }
            if done {
                return self.fail("multiple repeat", st);
            }
            if matches!(n, Node::Empty | Node::At(_)) && !matches!(n, Node::At(Pos::Word(_) | Pos::NotWord(_))) {
                return self.fail("nothing to repeat", at);
            }
            let g = if self.eat('?') {
                Greed::Min
            } else if self.eat('+') {
                Greed::Own
            } else {
                Greed::Max
            };
            n = Node::Rep(Box::new(n), a, b, g);
            done = true;
        }
    }
    /// `{m,n}`; anything else in braces is ordinary text.
    fn braces(&mut self) -> Option<(u32, u32)> {
        let end = self.c[self.i..].iter().position(|c| *c == '}')? + self.i;
        let t: String = self.c[self.i + 1..end].iter().collect();
        let num = |t: &str, d: u32| if t.is_empty() { Some(d) } else { t.bytes().all(|b| b.is_ascii_digit()).then(|| t.parse().unwrap_or(u32::MAX)) };
        let r = match t.split_once(',') {
            Some((a, b)) => (num(a, 0)?, num(b, u32::MAX)?),
            None if t.is_empty() => return None,
            None => (num(&t, 0)?, num(&t, 0)?),
        };
        self.i = end + 1;
        Some(r)
    }
    fn lit(&self, c: char) -> Node {
        if self.is(I) && (lower(c) != c || c.to_uppercase().next() != Some(c)) {
            Node::Char(lower(c), true)
        } else {
            Node::Char(c, false)
        }
    }
    fn atom(&mut self) -> Q<Node> {
        let at = self.i;
        let c = self.c[self.i];
        self.i += 1;
        Ok(match c {
            '.' => Node::Any(self.is(S)),
            '^' => Node::At(if self.is(M) { Pos::LineStart } else { Pos::Start }),
            '$' => Node::At(if self.is(M) { Pos::LineEnd } else { Pos::End }),
            '*' | '+' | '?' => return self.fail("nothing to repeat", at),
            '[' => self.set(at)?,
            '(' => self.group(at)?,
            '\\' => self.escape(at)?,
            c => self.lit(c),
        })
    }
    fn kind(&self, k: char) -> Node {
        let up = k.is_ascii_uppercase();
        Node::Set(Set::new(vec![Item::Kind(k.to_ascii_lowercase(), up)], false, false, self.is(A)))
    }
    fn escape(&mut self, at: usize) -> Q<Node> {
        let Some(c) = self.peek() else { return self.fail("bad escape (end of pattern)", at) };
        match c {
            'd' | 'D' | 'w' | 'W' | 's' | 'S' => {
                self.i += 1;
                Ok(self.kind(c))
            }
            'b' => {
                self.i += 1;
                Ok(Node::At(Pos::Word(self.is(A))))
            }
            'B' => {
                self.i += 1;
                Ok(Node::At(Pos::NotWord(self.is(A))))
            }
            'A' => {
                self.i += 1;
                Ok(Node::At(Pos::Start))
            }
            'Z' | 'z' => {
                self.i += 1;
                Ok(Node::At(Pos::Last))
            }
            '1'..='9' => {
                let mut n = 0;
                let mut k = 0;
                while let Some(d) = self.peek().and_then(|c| c.to_digit(10)).filter(|_| k < 2) {
                    n = n * 10 + d as usize;
                    self.i += 1;
                    k += 1;
                }
                if n > self.groups {
                    return self.fail(format!("invalid group reference {n}"), at + 1);
                }
                if self.open.contains(&n) {
                    return self.fail("cannot refer to an open group", at);
                }
                Ok(Node::Ref(n, self.is(I)))
            }
            _ => {
                let c = self.esc_char(at)?;
                Ok(self.lit(c))
            }
        }
    }
    /// An escape that stands for one character.
    fn esc_char(&mut self, at: usize) -> Q<char> {
        let Some(c) = self.peek() else { return self.fail("bad escape (end of pattern)", at) };
        self.i += 1;
        let hex = |me: &mut Self, n: usize| {
            let t: String = me.c[me.i..(me.i + n).min(me.c.len())].iter().collect();
            match u32::from_str_radix(&t, 16).ok().filter(|_| t.len() == n).and_then(char::from_u32) {
                Some(c) => {
                    me.i += n;
                    Ok(c)
                }
                None => me.fail(format!("incomplete escape \\{c}{t}"), at),
            }
        };
        Ok(match c {
            'n' => '\n',
            't' => '\t',
            'r' => '\r',
            'f' => '\x0c',
            'v' => '\x0b',
            'a' => '\x07',
            '0' => {
                let mut n = 0;
                let mut k = 0;
                while let Some(d) = self.peek().and_then(|c| c.to_digit(8)).filter(|_| k < 2) {
                    n = n * 8 + d;
                    self.i += 1;
                    k += 1;
                }
                char::from_u32(n).unwrap_or('\0')
            }
            'x' => hex(self, 2)?,
            'u' => hex(self, 4)?,
            'U' => hex(self, 8)?,
            c if c.is_ascii_alphanumeric() => return self.fail(format!("bad escape \\{c}"), at),
            c => c,
        })
    }
    fn set(&mut self, at: usize) -> Q<Node> {
        let neg = self.eat('^');
        let mut items = vec![];
        let mut first = true;
        loop {
            let st = self.i;
            let Some(c) = self.peek() else { return self.fail("unterminated character set", at) };
            self.i += 1;
            if c == ']' && !first {
                break;
            }
            first = false;
            let lo = self.set_item(c, st)?;
            if self.peek() == Some('-') && self.c.get(self.i + 1).is_some_and(|c| *c != ']') {
                self.i += 1;
                let st2 = self.i;
                let c = self.c[self.i];
                self.i += 1;
                let hi = self.set_item(c, st2)?;
                match (lo, hi) {
                    (Item::One(a), Item::One(b)) if a <= b => items.push(Item::Range(a, b)),
                    _ => {
                        let t: String = self.c[st..self.i].iter().collect();
                        return self.fail(format!("bad character range {t}"), st);
                    }
                }
            } else {
                items.push(lo);
            }
        }
        Ok(Node::Set(Set::new(items, neg, self.is(I), self.is(A))))
    }
    fn set_item(&mut self, c: char, at: usize) -> Q<Item> {
        if c != '\\' {
            return Ok(Item::One(c));
        }
        match self.peek() {
            Some(k @ ('d' | 'D' | 'w' | 'W' | 's' | 'S')) => {
                self.i += 1;
                Ok(Item::Kind(k.to_ascii_lowercase(), k.is_ascii_uppercase()))
            }
            Some('b') => {
                self.i += 1;
                Ok(Item::One('\x08'))
            }
            _ => Ok(Item::One(self.esc_char(at)?)),
        }
    }
    fn name(&mut self, end: char) -> Q<String> {
        let st = self.i;
        while self.peek().is_some_and(|c| c != end) {
            self.i += 1;
        }
        let t: String = self.c[st..self.i].iter().collect();
        if self.peek().is_none() {
            return self.fail(format!("missing {end}, unterminated name"), st);
        }
        self.i += 1;
        if t.is_empty() {
            return self.fail("missing group name", st);
        }
        Ok(t)
    }
    fn group(&mut self, at: usize) -> Q<Node> {
        let keep = self.flags;
        let mut cap = None;
        if self.eat('?') {
            let c = self.peek();
            self.i += 1;
            match c {
                Some(':') => {}
                Some('P') if self.eat('<') => {
                    let st = self.i;
                    let n = self.name('>')?;
                    if !n.chars().all(|c| is_word(c, false)) || n.starts_with(|c: char| c.is_ascii_digit()) {
                        return self.fail(format!("bad character in group name '{n}'"), st);
                    }
                    if self.names.iter().any(|x| x.0 == n) {
                        let old = self.names.iter().find(|x| x.0 == n).unwrap().1;
                        return self.fail(format!("redefinition of group name '{n}' as group {}; was group {old}", self.groups + 1), st);
                    }
                    self.groups += 1;
                    self.names.push((n, self.groups));
                    cap = Some(self.groups);
                }
                Some('P') if self.eat('=') => {
                    let st = self.i;
                    let n = self.name(')')?;
                    return match self.names.iter().find(|x| x.0 == n) {
                        Some(x) => Ok(Node::Ref(x.1, self.is(I))),
                        None => self.fail(format!("unknown group name '{n}'"), st),
                    };
                }
                Some('#') => {
                    while self.peek().is_some_and(|c| c != ')') {
                        self.i += 1;
                    }
                    if !self.eat(')') {
                        return self.fail("missing ), unterminated comment", at);
                    }
                    return Ok(Node::Empty);
                }
                Some(c @ ('=' | '!')) => return self.look(false, c == '!', at),
                Some('<') if matches!(self.peek(), Some('=' | '!')) => {
                    let neg = self.peek() == Some('!');
                    self.i += 1;
                    return self.look(true, neg, at);
                }
                Some('>') => {
                    let n = self.alt()?;
                    self.close(at)?;
                    return Ok(Node::Atomic(Box::new(n)));
                }
                Some('(') => {
                    let n = self.name(')')?;
                    let g = match n.parse::<usize>() {
                        Ok(g) => g,
                        _ => match self.names.iter().find(|x| x.0 == n) {
                            Some(x) => x.1,
                            None => return self.fail(format!("unknown group name '{n}'"), at + 3),
                        },
                    };
                    let a = self.seq()?;
                    let b = if self.eat('|') { self.seq()? } else { Node::Empty };
                    self.close(at)?;
                    return Ok(Node::Cond(g, Box::new(a), Box::new(b)));
                }
                Some(c) if "aiLmsux-".contains(c) => {
                    self.i -= 1;
                    let mut on = true;
                    let (mut add, mut del) = (0, 0);
                    loop {
                        let c = self.peek();
                        self.i += 1;
                        let f = match c {
                            Some('i') => I,
                            Some('m') => M,
                            Some('s') => S,
                            Some('x') => X,
                            Some('a') => A,
                            Some('u') => U,
                            Some('L') => 0,
                            Some('-') => {
                                on = false;
                                continue;
                            }
                            Some(':') => {
                                self.flags = (self.flags | add) & !del;
                                break;
                            }
                            Some(')') => {
                                if at != 0 {
                                    return self.fail("global flags not at the start of the expression", at);
                                }
                                self.flags |= add;
                                return Ok(Node::Empty);
                            }
                            _ => return self.fail("unknown flag", self.i - 1),
                        };
                        if on {
                            add |= f
                        } else {
                            del |= f
                        }
                    }
                }
                Some(c) => return self.fail(format!("unknown extension ?{}{c}", if self.c[self.i - 1] == 'P' { "P" } else { "" }), at + 1),
                None => return self.fail("unexpected end of pattern", at + 2),
            }
        } else {
            self.groups += 1;
            cap = Some(self.groups);
        }
        if let Some(g) = cap {
            self.open.push(g);
        }
        let n = self.alt()?;
        self.close(at)?;
        if cap.is_some() {
            self.open.pop();
        }
        self.flags = keep;
        Ok(Node::Group(cap, Box::new(n)))
    }
    fn close(&mut self, at: usize) -> Q<()> {
        if self.eat(')') {
            Ok(())
        } else {
            self.fail("missing ), unterminated subpattern", at)
        }
    }
    fn look(&mut self, behind: bool, neg: bool, at: usize) -> Q<Node> {
        self.depth += 1;
        let n = self.alt()?;
        self.depth -= 1;
        self.close(at)?;
        let mut w = 0;
        if behind {
            let Some((a, b)) = width(&n).filter(|w| w.0 == w.1) else { return self.fail("look-behind requires fixed-width pattern", at) };
            debug_assert_eq!(a, b);
            w = a;
        }
        Ok(Node::Look { behind, neg, n: Box::new(n), width: w })
    }
}
/// Least and most characters a node can match.
fn width(n: &Node) -> Option<(usize, usize)> {
    Some(match n {
        Node::Empty | Node::At(_) | Node::Look { .. } => (0, 0),
        Node::Char(..) | Node::Any(_) | Node::Set(_) => (1, 1),
        Node::Seq(v) => {
            let mut w = (0, 0);
            for x in v {
                let (a, b) = width(x)?;
                w = (w.0 + a, w.1 + b);
            }
            w
        }
        Node::Alt(v) => {
            let mut w = width(&v[0])?;
            for x in &v[1..] {
                let (a, b) = width(x)?;
                w = (w.0.min(a), w.1.max(b));
            }
            w
        }
        Node::Group(_, n) | Node::Atomic(n) => width(n)?,
        Node::Rep(n, a, b, _) => {
            let (x, y) = width(n)?;
            if *b == u32::MAX {
                return None;
            }
            (x * *a as usize, y * *b as usize)
        }
        Node::Ref(..) => return None,
        Node::Cond(_, a, b) => {
            let (a, b) = (width(a)?, width(b)?);
            (a.0.min(b.0), a.1.max(b.1))
        }
    })
}

struct C {
    code: Vec<Op>,
    marks: usize,
}
impl C {
    fn one(n: &Node) -> Option<One> {
        Some(match n {
            Node::Char(c, false) => One::Char(*c),
            Node::Char(c, true) => One::Fold(*c),
            Node::Any(nl) => One::Any(*nl),
            Node::Set(s) => One::Set(s.clone()),
            Node::Group(None, n) => return C::one(n),
            _ => return None,
        })
    }
    fn emit(&mut self, n: &Node) -> bool {
        if self.code.len() > 200_000 {
            return false;
        }
        match n {
            Node::Empty => {}
            Node::Char(c, false) => self.code.push(Op::Char(*c)),
            Node::Char(c, true) => self.code.push(Op::Fold(*c)),
            Node::Any(nl) => self.code.push(Op::Any(*nl)),
            Node::Set(s) => self.code.push(Op::Set(s.clone())),
            Node::Seq(v) => return v.iter().all(|x| self.emit(x)),
            Node::Alt(v) => {
                let mut ends = vec![];
                for (i, x) in v.iter().enumerate() {
                    if i + 1 == v.len() {
                        if !self.emit(x) {
                            return false;
                        }
                        break;
                    }
                    let at = self.code.len();
                    self.code.push(Op::Split(at + 1, 0));
                    if !self.emit(x) {
                        return false;
                    }
                    ends.push(self.code.len());
                    self.code.push(Op::Jmp(0));
                    self.code[at] = Op::Split(at + 1, self.code.len());
                }
                let end = self.code.len();
                ends.into_iter().for_each(|e| self.code[e] = Op::Jmp(end));
            }
            Node::Group(g, n) => {
                if let Some(g) = g {
                    self.code.push(Op::Save(2 * g));
                }
                if !self.emit(n) {
                    return false;
                }
                if let Some(g) = g {
                    self.code.push(Op::Save(2 * g + 1));
                }
            }
            Node::Rep(n, a, b, g) => {
                if let Some(o) = C::one(n) {
                    self.code.push(Op::Run(o, *a, *b, *g));
                    return true;
                }
                if *g == Greed::Own {
                    return self.emit(&Node::Atomic(Box::new(Node::Rep(n.clone(), *a, *b, Greed::Max))));
                }
                for _ in 0..*a {
                    if !self.emit(n) {
                        return false;
                    }
                }
                let split = |a: usize, b: usize| if *g == Greed::Min { Op::Split(b, a) } else { Op::Split(a, b) };
                if *b == u32::MAX {
                    let m = self.marks;
                    self.marks += 1;
                    let at = self.code.len();
                    self.code.push(Op::Jmp(0));
                    self.code.push(Op::Mark(m));
                    if !self.emit(n) {
                        return false;
                    }
                    self.code.push(Op::Moved(m));
                    self.code.push(Op::Jmp(at));
                    self.code[at] = split(at + 1, self.code.len());
                } else {
                    let mut at = vec![];
                    for _ in *a..*b {
                        at.push(self.code.len());
                        self.code.push(Op::Jmp(0));
                        if !self.emit(n) {
                            return false;
                        }
                    }
                    let end = self.code.len();
                    at.into_iter().for_each(|i| self.code[i] = split(i + 1, end));
                }
            }
            Node::Ref(g, f) => self.code.push(Op::Ref(*g, *f)),
            Node::At(p) => self.code.push(Op::At(*p)),
            Node::Look { behind, neg, n, width } => {
                let at = self.code.len();
                self.code.push(Op::Done);
                if !self.emit(n) {
                    return false;
                }
                self.code.push(Op::Done);
                self.code[at] = Op::Look { neg: *neg, back: if *behind { *width } else { 0 }, end: self.code.len() };
            }
            Node::Atomic(n) => {
                let at = self.code.len();
                self.code.push(Op::Done);
                if !self.emit(n) {
                    return false;
                }
                self.code.push(Op::Done);
                self.code[at] = Op::Atomic(self.code.len());
            }
            Node::Cond(g, a, b) => {
                let at = self.code.len();
                self.code.push(Op::Done);
                if !self.emit(a) {
                    return false;
                }
                let j = self.code.len();
                self.code.push(Op::Jmp(0));
                self.code[at] = Op::Cond(*g, self.code.len());
                if !self.emit(b) {
                    return false;
                }
                self.code[j] = Op::Jmp(self.code.len());
            }
        }
        true
    }
}
fn first_char(n: &Node) -> Option<char> {
    match n {
        Node::Char(c, false) => Some(*c),
        Node::Seq(v) => first_char(&v[0]),
        Node::Group(_, n) | Node::Atomic(n) => first_char(n),
        Node::Rep(n, a, ..) if *a > 0 => first_char(n),
        _ => None,
    }
}

pub fn compile(pat: &str, flags: u32, bytes: bool) -> Q<Prog> {
    let mut p = P { c: pat.chars().collect(), i: 0, flags: flags | if bytes { A } else { 0 }, groups: 0, names: vec![], open: vec![], depth: 0 };
    let n = p.alt()?;
    if p.i < p.c.len() {
        return p.fail("unbalanced parenthesis", p.i);
    }
    let mut c = C { code: vec![], marks: 0 };
    if !c.emit(&n) {
        return p.fail("regular expression is too large", 0);
    }
    c.code.push(Op::Done);
    let flags = p.flags | if bytes || p.flags & A != 0 { 0 } else { U };
    Ok(Prog {
        pattern: pat.into(),
        flags: if bytes { flags & !A } else { flags },
        groups: p.groups,
        names: p.names,
        bytes,
        first: first_char(&n),
        ascii: p.flags & A != 0,
        code: c.code,
        marks: c.marks,
    })
}

#[derive(Clone, Copy, PartialEq)]
pub enum Mode {
    Search,
    /// Like `Search`, but a match right at the start must not be empty.
    Next,
    Match,
    Full,
}
enum Back {
    Branch(usize, usize),
    Slot(usize, usize),
    Last(usize),
    /// Give back one more character of a greedy run: where to go on, least and current position.
    Less(usize, usize, usize),
    /// Take one more character of a lazy run.
    More(usize, usize, usize),
}
const NONE: usize = usize::MAX;
struct Run<'a> {
    p: &'a Prog,
    t: Text<'a>,
    end: usize,
    /// A match may not end here.
    bar: usize,
    slots: Vec<usize>,
    last: usize,
    st: Vec<Back>,
    steps: u64,
    /// Where the search may look back to.
    left: &'a mut dyn FnMut(u64) -> bool,
}

/// `None`: the step limit was reached.
pub fn exec(p: &Prog, t: Text, from: usize, end: usize, mode: Mode, left: &mut dyn FnMut(u64) -> bool) -> Option<Option<Spans>> {
    let end = end.min(t.len());
    let mut r = Run { p, t, end, bar: NONE, slots: vec![NONE; 2 * (p.groups + 1) + p.marks], last: 0, st: vec![], steps: 0, left };
    let mut i = from;
    while i <= end {
        r.bar = if mode == Mode::Next && i == from { i } else { NONE };
        if matches!(mode, Mode::Search | Mode::Next) {
            if let Some(c) = p.first {
                while i < end && t.at(i) != c {
                    i += 1;
                }
                if i >= end {
                    break;
                }
            }
        }
        r.slots.fill(NONE);
        r.last = 0;
        r.st.clear();
        match r.go(0, i, mode == Mode::Full, 0)? {
            Some(e) => {
                let mut v = vec![Some((i, e))];
                for g in 1..=p.groups {
                    let (a, b) = (r.slots[2 * g], r.slots[2 * g + 1]);
                    v.push((a != NONE && b != NONE).then_some((a, b)));
                }
                return Some(Some((v, (r.last > 0).then_some(r.last))));
            }
            None if matches!(mode, Mode::Match | Mode::Full) => break,
            None => i += 1,
        }
    }
    Some(None)
}
impl Run<'_> {
    fn set(&mut self, k: usize, v: usize) {
        self.st.push(Back::Slot(k, self.slots[k]));
        self.slots[k] = v;
    }
    fn word(&self, i: usize, ascii: bool) -> bool {
        let a = i > 0 && is_word(self.t.at(i - 1), ascii);
        let b = i < self.end && is_word(self.t.at(i), ascii);
        a != b
    }
    /// Run from `pc` until `Done`. Outer `None` is out of steps; inner is no match.
    fn go(&mut self, mut pc: usize, mut i: usize, full: bool, depth: usize) -> Option<Option<usize>> {
        let floor = self.st.len();
        if depth > 200 {
            return Some(None);
        }
        loop {
            self.steps += 1;
            if self.steps & 1023 == 0 && !(self.left)(1024) {
                return None;
            }
            let ok = match &self.p.code[pc] {
                Op::Char(c) => i < self.end && self.t.at(i) == *c && {
                    i += 1;
                    pc += 1;
                    true
                },
                Op::Fold(c) => i < self.end && lower(self.t.at(i)) == *c && {
                    i += 1;
                    pc += 1;
                    true
                },
                Op::Any(nl) => i < self.end && (*nl || self.t.at(i) != '\n') && {
                    i += 1;
                    pc += 1;
                    true
                },
                Op::Set(s) => i < self.end && s.has(self.t.at(i)) && {
                    i += 1;
                    pc += 1;
                    true
                },
                Op::Split(a, b) => {
                    self.st.push(Back::Branch(*b, i));
                    pc = *a;
                    true
                }
                Op::Jmp(a) => {
                    pc = *a;
                    true
                }
                Op::Save(k) => {
                    let k = *k;
                    self.set(k, i);
                    if k & 1 == 1 {
                        self.st.push(Back::Last(self.last));
                        self.last = k / 2;
                    }
                    pc += 1;
                    true
                }
                Op::Mark(m) => {
                    let k = 2 * (self.p.groups + 1) + *m;
                    self.set(k, i);
                    pc += 1;
                    true
                }
                Op::Moved(m) => {
                    if self.slots[2 * (self.p.groups + 1) + *m] == i {
                        pc += 2;
                    } else {
                        pc += 1;
                    }
                    true
                }
                Op::Run(o, a, b, g) => {
                    let most = (self.end - i).min(*b as usize);
                    let least = *a as usize;
                    let mut n = 0;
                    let want = if *g == Greed::Min { least.min(most) } else { most };
                    while n < want && o.has(self.t.at(i + n)) {
                        n += 1;
                    }
                    self.steps += n as u64 / 8;
                    n >= least && {
                        match g {
                            Greed::Max if n > least => self.st.push(Back::Less(pc + 1, i + least, i + n)),
                            Greed::Min if n < most => self.st.push(Back::More(pc, i + n, i + most)),
                            _ => {}
                        }
                        i += n;
                        pc += 1;
                        true
                    }
                }
                Op::Ref(g, fold) => {
                    let (a, b) = (self.slots[2 * g], self.slots[2 * g + 1]);
                    a != NONE && b != NONE && i + (b - a) <= self.end && {
                        let same = (0..b - a).all(|k| {
                            let (x, y) = (self.t.at(a + k), self.t.at(i + k));
                            x == y || *fold && lower(x) == lower(y)
                        });
                        i += b - a;
                        pc += 1;
                        same
                    }
                }
                Op::At(p) => {
                    let ok = match p {
                        Pos::Start => i == 0,
                        Pos::LineStart => i == 0 || self.t.at(i - 1) == '\n',
                        Pos::End => i == self.end || i + 1 == self.end && self.t.at(i) == '\n',
                        Pos::LineEnd => i == self.end || self.t.at(i) == '\n',
                        Pos::Last => i == self.end,
                        Pos::Word(a) => self.word(i, *a),
                        Pos::NotWord(a) => !self.word(i, *a),
                    };
                    pc += 1;
                    ok
                }
                Op::Look { neg, back, end } => {
                    let (neg, end) = (*neg, *end);
                    let hit = if *back > i {
                        None
                    } else {
                        let at = i - back;
                        let keep = self.st.len();
                        let r = self.go(pc + 1, at, false, depth + 1)?;
                        // Forget the choices made inside, but keep what restores the groups.
                        let mut k = keep;
                        while k < self.st.len() {
                            if matches!(self.st[k], Back::Slot(..) | Back::Last(_)) {
                                k += 1;
                            } else {
                                self.st.remove(k);
                            }
                        }
                        r
                    };
                    pc = end;
                    hit.is_some() != neg
                }
                Op::Atomic(end) => {
                    let end = *end;
                    let keep = self.st.len();
                    match self.go(pc + 1, i, false, depth + 1)? {
                        Some(e) => {
                            let mut k = keep;
                            while k < self.st.len() {
                                if matches!(self.st[k], Back::Slot(..) | Back::Last(_)) {
                                    k += 1;
                                } else {
                                    self.st.remove(k);
                                }
                            }
                            i = e;
                            pc = end;
                            true
                        }
                        None => false,
                    }
                }
                Op::Cond(g, no) => {
                    pc = if self.slots[2 * g + 1] != NONE { pc + 1 } else { *no };
                    true
                }
                Op::Done => {
                    if (!full || i == self.end) && (depth > 0 || i != self.bar) {
                        return Some(Some(i));
                    }
                    false
                }
            };
            if ok {
                continue;
            }
            // Go back to the last choice.
            loop {
                if self.st.len() == floor {
                    return Some(None);
                }
                match self.st.pop().unwrap() {
                    Back::Slot(k, v) => self.slots[k] = v,
                    Back::Last(v) => self.last = v,
                    Back::Branch(p, at) => {
                        (pc, i) = (p, at);
                        break;
                    }
                    Back::Less(p, least, at) => {
                        let at = at - 1;
                        if at > least {
                            self.st.push(Back::Less(p, least, at));
                        }
                        (pc, i) = (p, at);
                        break;
                    }
                    Back::More(p, at, most) => {
                        let Op::Run(o, ..) = &self.p.code[p] else { unreachable!() };
                        if !o.has(self.t.at(at)) {
                            continue;
                        }
                        if at + 1 < most {
                            self.st.push(Back::More(p, at + 1, most));
                        }
                        (pc, i) = (p + 1, at + 1);
                        break;
                    }
                }
            }
        }
    }
}

/// The parts of a replacement such as `\1-\g<name>`.
pub enum Part {
    Text(String),
    Group(usize),
}
pub fn template(t: &str, p: &Prog) -> Q<Vec<Part>> {
    let c: Vec<char> = t.chars().collect();
    let mut out = vec![];
    let mut text = String::new();
    let mut i = 0;
    let fail = |m: String, pos: usize| Err(Fail { msg: m, pos });
    while i < c.len() {
        if c[i] != '\\' || i + 1 == c.len() {
            text.push(c[i]);
            i += 1;
            continue;
        }
        let at = i;
        i += 1;
        let mut group = |g: usize, out: &mut Vec<Part>| {
            if !text.is_empty() {
                out.push(Part::Text(std::mem::take(&mut text)));
            }
            out.push(Part::Group(g));
        };
        match c[i] {
            'g' if c.get(i + 1) == Some(&'<') => {
                let Some(e) = c[i..].iter().position(|c| *c == '>') else { return fail("missing >, unterminated name".into(), at + 3) };
                let n: String = c[i + 2..i + e].iter().collect();
                let g = match n.parse::<usize>() {
                    Ok(g) if g <= p.groups => g,
                    Ok(g) => return fail(format!("invalid group reference {g}"), at + 3),
                    _ => match p.names.iter().find(|x| x.0 == n) {
                        Some(x) => x.1,
                        None => return fail(format!("\0{n}"), at + 3),
                    },
                };
                group(g, &mut out);
                i += e + 1;
            }
            '1'..='9' => {
                let mut g = c[i].to_digit(10).unwrap() as usize;
                i += 1;
                if let Some(d) = c.get(i).and_then(|c| c.to_digit(10)) {
                    g = g * 10 + d as usize;
                    i += 1;
                }
                if g > p.groups {
                    return fail(format!("invalid group reference {g}"), at + 1);
                }
                group(g, &mut out);
            }
            x => {
                let c = match x {
                    'n' => '\n',
                    't' => '\t',
                    'r' => '\r',
                    'f' => '\x0c',
                    'v' => '\x0b',
                    'a' => '\x07',
                    '0' => '\0',
                    '\\' => '\\',
                    x if x.is_ascii_alphabetic() => return fail(format!("bad escape \\{x}"), at),
                    x => {
                        text.push('\\');
                        x
                    }
                };
                text.push(c);
                i += 1;
            }
        }
    }
    if !text.is_empty() {
        out.push(Part::Text(text));
    }
    Ok(out)
}
pub fn escape(t: &str) -> String {
    let mut o = String::new();
    for c in t.chars() {
        if "()[]{}?*+-|^$\\.&~# \t\n\r\x0b\x0c".contains(c) {
            o.push('\\');
        }
        o.push(c);
    }
    o
}
pub type Cache = HashMap<(String, u32, bool), Rc<Prog>>;
