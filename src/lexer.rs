//! Tokenizer. Slips that have exactly one sensible reading (`&&`, `null`, tabs)
//! are read the obvious way and reported with a ready-made edit.
use crate::ast::*;
use std::rc::Rc;

#[derive(Clone, Debug, PartialEq)]
pub enum Tok {
    Name(Rc<str>),
    Int(i64),
    BigInt(Rc<str>),
    Float(f64),
    Str(Rc<str>),
    Bytes(Rc<[u8]>),
    /// Raw pieces of an f-string: literal text, or the source range of a replacement field.
    FStr(Vec<FTok>),
    Op(&'static str),
    Newline,
    Indent,
    Dedent,
    Eof,
}

#[derive(Clone, Debug, PartialEq)]
pub enum FTok {
    Lit(String),
    Field { start: u32, end: u32, conv: char, spec: Option<Vec<FTok>>, debug: Option<String> },
}

pub struct Token {
    pub t: Tok,
    pub span: Span,
}

const OPS3: [&str; 5] = ["**=", "//=", "<<=", ">>=", "..."];
const OPS2: [&str; 21] = [
    "**", "//", "<<", ">>", "<=", ">=", "==", "!=", "->", "+=", "-=", "*=", "/=", "%=", "&=", "|=", "^=", ":=", "&&",
    "||", "@=",
];
const OPS1: [&str; 25] = [
    "+", "-", "*", "/", "%", "&", "|", "^", "~", "<", ">", "(", ")", "[", "]", "{", "}", ",", ":", ".", ";", "@", "=",
    "!", "?",
];

pub fn lex(src: &str, diags: &mut Vec<Diag>) -> Vec<Token> {
    Lexer { b: src.as_bytes(), src, i: 0, out: vec![], diags, indents: vec![0], depth: 0 }.run()
}

struct Lexer<'a> {
    b: &'a [u8],
    src: &'a str,
    i: usize,
    out: Vec<Token>,
    diags: &'a mut Vec<Diag>,
    indents: Vec<usize>,
    depth: usize,
}

fn sp(s: usize, e: usize) -> Span {
    Span { s: s as u32, e: e as u32 }
}

impl<'a> Lexer<'a> {
    fn push(&mut self, t: Tok, s: usize) {
        self.out.push(Token { t, span: sp(s, self.i) });
    }
    /// A word with the spaces it needs in place of a two-character operator.
    fn spaced(&self, s: usize, w: &str) -> String {
        let blank = |c: Option<&u8>| c.is_none_or(|c| c.is_ascii_whitespace());
        let l = if s == 0 || blank(self.b.get(s - 1)) { "" } else { " " };
        let r = if blank(self.b.get(s + 2)) { "" } else { " " };
        format!("{l}{w}{r}")
    }
    fn at(&self, i: usize) -> u8 {
        *self.b.get(i).unwrap_or(&0)
    }

    fn run(mut self) -> Vec<Token> {
        let mut bol = true;
        loop {
            if bol && self.depth == 0 {
                bol = false;
                let ls = self.i;
                let mut w = 0;
                while matches!(self.at(self.i), b' ' | b'\t') {
                    w += if self.at(self.i) == b'\t' { 8 - w % 8 } else { 1 };
                    self.i += 1;
                }
                if matches!(self.at(self.i), b'\n' | b'\r' | b'#') || self.i >= self.b.len() {
                    // blank or comment-only line
                } else if w > *self.indents.last().unwrap() {
                    self.indents.push(w);
                    self.push(Tok::Indent, ls);
                } else {
                    while w < *self.indents.last().unwrap() {
                        self.indents.pop();
                        self.push(Tok::Dedent, self.i);
                    }
                    if w != *self.indents.last().unwrap() {
                        let want = *self.indents.last().unwrap();
                        self.diags.push(
                            Diag::err("E001", sp(ls, self.i), "indentation does not match any outer level")
                                .edit(sp(ls, self.i), " ".repeat(want)),
                        );
                    }
                }
            }
            let c = self.at(self.i);
            let s = self.i;
            if self.i >= self.b.len() {
                break;
            }
            match c {
                b' ' | b'\t' | b'\r' | 0x0c => self.i += 1,
                b'\n' => {
                    self.i += 1;
                    if self.depth == 0 {
                        if !matches!(
                            self.out.last().map(|t| &t.t),
                            None | Some(Tok::Newline) | Some(Tok::Indent) | Some(Tok::Dedent)
                        ) {
                            self.push(Tok::Newline, s);
                        }
                        bol = true;
                    }
                }
                b'#' => {
                    while self.i < self.b.len() && self.b[self.i] != b'\n' {
                        self.i += 1
                    }
                }
                b'\\' if self.at(self.i + 1) == b'\n' => self.i += 2,
                b'0'..=b'9' => self.number(),
                b'.' if self.at(self.i + 1).is_ascii_digit() => self.number(),
                b'"' | b'\'' => self.string(false, false),
                _ if c == b'_' || c.is_ascii_alphabetic() || c >= 0x80 => self.ident(),
                _ => self.op(),
            }
        }
        let e = self.i;
        if !matches!(self.out.last().map(|t| &t.t), None | Some(Tok::Newline) | Some(Tok::Dedent)) {
            self.push(Tok::Newline, e);
        }
        while self.indents.len() > 1 {
            self.indents.pop();
            self.push(Tok::Dedent, e);
        }
        self.push(Tok::Eof, e);
        self.out
    }

    fn ident(&mut self) {
        let s = self.i;
        let rest = &self.src[s..];
        let n = rest.char_indices().find(|(_, c)| !(c.is_alphanumeric() || *c == '_')).map_or(rest.len(), |(i, _)| i);
        if n == 0 {
            let c = rest.chars().next().unwrap();
            self.i += c.len_utf8();
            let plain = match c {
                '\u{2018}' | '\u{2019}' => Some("'"),
                '\u{201c}' | '\u{201d}' => Some("\""),
                '\u{2264}' => Some("<="),
                '\u{2265}' => Some(">="),
                '\u{2260}' => Some("!="),
                '\u{00a0}' => Some(" "),
                _ => None,
            };
            let mut d = Diag::err("E002", sp(s, self.i), format!("unexpected character {c:?}"));
            if let Some(p) = plain {
                d = d.edit(sp(s, self.i), p);
            }
            self.diags.push(d);
            return;
        }
        let word = &rest[..n];
        let q = self.at(s + n);
        if (q == b'"' || q == b'\'') && word.len() <= 2 {
            let l = word.to_ascii_lowercase();
            if matches!(&*l, "r" | "f" | "rf" | "fr" | "u" | "b" | "br" | "rb") {
                self.i += n;
                if l.contains('b') {
                    let at = self.out.len();
                    self.string_at(s, l.contains('r'), false);
                    if let Some(Token { t: t @ Tok::Str(_), .. }) = self.out.get_mut(at) {
                        let Tok::Str(x) = &t else { unreachable!() };
                        *t = Tok::Bytes(x.chars().map(|c| c as u32 as u8).collect());
                    }
                    return;
                }
                return self.string_at(s, l.contains('r'), l.contains('f'));
            }
        }
        self.i += n;
        let alias = match word {
            "null" | "nil" => Some("None"),
            "true" => Some("True"),
            "false" => Some("False"),
            _ => None,
        };
        // Only rewrite when the program never assigns the name itself.
        if let Some(a) = alias {
            if !self.src.contains(&format!("{word} =")) {
                self.diags
                    .push(Diag::err("E010", sp(s, self.i), format!("`{word}` is spelled `{a}`")).edit(sp(s, self.i), a));
                return self.push(Tok::Name(a.into()), s);
            }
        }
        self.push(Tok::Name(crate::ast::intern(word)), s);
    }

    fn number(&mut self) {
        let s = self.i;
        let radix = match (self.at(s), self.at(s + 1) | 32) {
            (b'0', b'x') => 16,
            (b'0', b'b') => 2,
            (b'0', b'o') => 8,
            _ => 10,
        };
        if radix != 10 {
            self.i += 2;
            while self.at(self.i).is_ascii_alphanumeric() || self.at(self.i) == b'_' {
                self.i += 1
            }
            let t = self.src[s + 2..self.i].replace('_', "");
            match i64::from_str_radix(&t, radix) {
                Ok(v) => self.push(Tok::Int(v), s),
                Err(_) => match num_bigint::BigInt::parse_bytes(t.as_bytes(), radix) {
                    Some(b) => self.push(Tok::BigInt(b.to_string().into()), s),
                    None => {
                        self.diags.push(Diag::err("E004", sp(s, self.i), "malformed number"));
                        self.push(Tok::Int(0), s)
                    }
                },
            }
            return;
        }
        let mut float = false;
        while self.at(self.i).is_ascii_digit() || self.at(self.i) == b'_' {
            self.i += 1
        }
        if self.at(self.i) == b'.' && !(self.at(self.i + 1) == b'.') {
            float = true;
            self.i += 1;
            while self.at(self.i).is_ascii_digit() || self.at(self.i) == b'_' {
                self.i += 1
            }
        }
        if self.at(self.i) | 32 == b'e' {
            let mut j = self.i + 1;
            if matches!(self.at(j), b'+' | b'-') {
                j += 1
            }
            if self.at(j).is_ascii_digit() {
                float = true;
                while self.at(j).is_ascii_digit() || self.at(j) == b'_' {
                    j += 1
                }
                self.i = j;
            }
        }
        let t = self.src[s..self.i].replace('_', "");
        if float {
            self.push(Tok::Float(t.parse().unwrap_or(0.0)), s)
        } else if let Ok(v) = t.parse::<i64>() {
            self.push(Tok::Int(v), s)
        } else {
            self.push(Tok::BigInt(t.into()), s)
        }
    }

    fn string(&mut self, raw: bool, f: bool) {
        self.string_at(self.i, raw, f)
    }

    fn string_at(&mut self, s: usize, raw: bool, f: bool) {
        let q = self.b[self.i];
        let triple = self.at(self.i + 1) == q && self.at(self.i + 2) == q;
        self.i += if triple { 3 } else { 1 };
        if f {
            let parts = self.fbody(q, triple, raw, false);
            self.close(q, triple, s);
            self.push(Tok::FStr(parts), s);
        } else {
            let mut o = String::new();
            while self.i < self.b.len() && !self.at_close(q, triple) {
                self.schar(&mut o, raw);
            }
            self.close(q, triple, s);
            self.push(Tok::Str(o.into()), s);
        }
    }
    fn at_close(&self, q: u8, triple: bool) -> bool {
        if triple {
            self.at(self.i) == q && self.at(self.i + 1) == q && self.at(self.i + 2) == q
        } else {
            self.at(self.i) == q || self.at(self.i) == b'\n'
        }
    }
    fn close(&mut self, q: u8, triple: bool, s: usize) {
        if self.at(self.i) == q {
            self.i += if triple { 3 } else { 1 };
        } else {
            let qs = (q as char).to_string().repeat(if triple { 3 } else { 1 });
            self.diags.push(
                Diag::err("E005", sp(s, self.i), format!("string is missing its closing {qs}")).edit(sp(self.i, self.i), qs),
            );
        }
    }
    fn schar(&mut self, o: &mut String, raw: bool) {
        let c = self.src[self.i..].chars().next().unwrap();
        self.i += c.len_utf8();
        if c != '\\' {
            o.push(c);
            return;
        }
        if raw {
            o.push('\\');
            if let Some(n) = self.src[self.i..].chars().next() {
                o.push(n);
                self.i += n.len_utf8();
            }
            return;
        }
        let Some(n) = self.src[self.i..].chars().next() else { return };
        self.i += n.len_utf8();
        let hex = |l: &mut Self, k: usize| {
            let t = l.src.get(l.i..l.i + k).unwrap_or("");
            let v = u32::from_str_radix(t, 16).ok().and_then(char::from_u32);
            l.i += k.min(l.b.len() - l.i);
            v.unwrap_or('\u{fffd}')
        };
        match n {
            'n' => o.push('\n'),
            't' => o.push('\t'),
            'r' => o.push('\r'),
            '0' => o.push('\0'),
            'a' => o.push('\x07'),
            'b' => o.push('\x08'),
            'f' => o.push('\x0c'),
            'v' => o.push('\x0b'),
            '\n' => {}
            'x' => {
                let c = hex(self, 2);
                o.push(c)
            }
            'u' => {
                let c = hex(self, 4);
                o.push(c)
            }
            'U' => {
                let c = hex(self, 8);
                o.push(c)
            }
            '\\' | '\'' | '"' => o.push(n),
            _ => {
                o.push('\\');
                o.push(n)
            }
        }
    }

    /// Body of an f-string, or of a format spec when `in_spec`.
    fn fbody(&mut self, q: u8, triple: bool, raw: bool, in_spec: bool) -> Vec<FTok> {
        let mut parts = vec![];
        let mut lit = String::new();
        while self.i < self.b.len() {
            if self.at_close(q, triple) || (in_spec && self.at(self.i) == b'}') {
                break;
            }
            let c = self.at(self.i);
            if c == b'{' && self.at(self.i + 1) == b'{' && !in_spec {
                lit.push('{');
                self.i += 2;
            } else if c == b'}' {
                if self.at(self.i + 1) == b'}' {
                    self.i += 1;
                } else {
                    self.diags.push(
                        Diag::err("E006", sp(self.i, self.i + 1), "single `}` in f-string")
                            .edit(sp(self.i, self.i + 1), "}}"),
                    );
                }
                lit.push('}');
                self.i += 1;
            } else if c == b'{' {
                if !lit.is_empty() {
                    parts.push(FTok::Lit(std::mem::take(&mut lit)));
                }
                self.i += 1;
                let start = self.i;
                let mut depth = 0;
                while self.i < self.b.len() {
                    match self.at(self.i) {
                        b'(' | b'[' | b'{' => depth += 1,
                        b')' | b']' => depth -= 1,
                        b'}' if depth == 0 => break,
                        b'}' => depth -= 1,
                        b':' if depth == 0 => break,
                        b'!' if depth == 0 && self.at(self.i + 1) != b'=' => break,
                        c @ (b'"' | b'\'') => {
                            if c == q && !triple && !self.src[self.i + 1..].split('\n').next().unwrap().contains(c as char)
                            {
                                break;
                            }
                            self.i += 1;
                            while self.i < self.b.len() && self.at(self.i) != c && self.at(self.i) != b'\n' {
                                if self.at(self.i) == b'\\' {
                                    self.i += 1
                                }
                                self.i += 1
                            }
                        }
                        b'\n' if !triple => break,
                        _ => {}
                    }
                    self.i += 1;
                }
                let mut end = self.i;
                let mut debug = None;
                let txt = self.src[start..end].trim_end();
                if txt.ends_with('=') && !txt.ends_with("==") && !txt.ends_with("!=") && !txt.ends_with("<=") && !txt.ends_with(">=")
                {
                    debug = Some(self.src[start..end].to_string());
                    end = start + txt.len() - 1;
                }
                let mut conv = '\0';
                if self.at(self.i) == b'!' {
                    conv = self.at(self.i + 1) as char;
                    self.i += 2;
                }
                let mut spec = None;
                if self.at(self.i) == b':' {
                    self.i += 1;
                    spec = Some(self.fbody(q, triple, raw, true));
                }
                if self.at(self.i) == b'}' {
                    self.i += 1;
                } else {
                    self.diags.push(
                        Diag::err("E007", sp(start - 1, self.i), "`{` in f-string is never closed")
                            .edit(sp(self.i, self.i), "}"),
                    );
                }
                parts.push(FTok::Field { start: start as u32, end: end as u32, conv, spec, debug });
            } else {
                self.schar(&mut lit, raw);
            }
        }
        if !lit.is_empty() {
            parts.push(FTok::Lit(lit));
        }
        parts
    }

    fn op(&mut self) {
        let s = self.i;
        let r = &self.src[s..];
        let find = |set: &'static [&'static str]| set.iter().find(|o| r.starts_with(**o)).copied();
        let mut o = match find(&OPS3).or_else(|| find(&OPS2)).or_else(|| find(&OPS1)) {
            Some(o) => o,
            None => {
                self.i += 1;
                self.diags
                    .push(Diag::err("E002", sp(s, self.i), format!("unexpected character {:?}", self.at(s) as char)));
                return;
            }
        };
        self.i += o.len();
        let fix = |l: &mut Self, from: &str, to: &str| {
            l.diags.push(
                Diag::err("E011", sp(s, l.i), format!("`{from}` is spelled `{}`", to.trim())).edit(sp(s, l.i), to),
            )
        };
        if r.starts_with("===") || r.starts_with("!==") {
            self.i = s + 3;
            o = if r.starts_with('=') { "==" } else { "!=" };
            fix(self, &r[..3], o);
        }
        match o {
            "(" | "[" | "{" => self.depth += 1,
            ")" | "]" | "}" => self.depth = self.depth.saturating_sub(1),
            "&&" => {
                let w = self.spaced(s, "and");
                fix(self, "&&", &w);
                return self.push(Tok::Name("and".into()), s);
            }
            "||" => {
                let w = self.spaced(s, "or");
                fix(self, "||", &w);
                return self.push(Tok::Name("or".into()), s);
            }
            "!" => {
                fix(self, "!", "not ");
                return self.push(Tok::Name("not".into()), s);
            }
            _ => {}
        }
        self.push(Tok::Op(o), s);
    }
}
