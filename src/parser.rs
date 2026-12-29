//! Recursive-descent parser. Keeps going after an error so one run reports every problem.
use crate::ast::*;
use crate::lexer::*;
use std::cell::{Cell, RefCell};
use std::rc::Rc;

pub struct Parser<'a> {
    src: &'a str,
    t: Vec<Token>,
    p: usize,
    pub diags: Vec<Diag>,
    base: u32,
    next_id: &'a Cell<u32>,
    yields: Vec<bool>,
}

type R<T> = Result<T, ()>;

const KEYWORDS: [&str; 33] = [
    "False", "None", "True", "and", "as", "assert", "async", "await", "break", "class", "continue", "def", "del", "elif",
    "else", "except", "finally", "for", "from", "global", "if", "import", "in", "is", "lambda", "nonlocal", "not", "or",
    "pass", "raise", "return", "try", "while",
];

pub fn parse(src: &str, base: u32, next_id: &Cell<u32>) -> (Vec<Stmt>, Vec<Diag>) {
    let mut diags = vec![];
    let mut t = lex(src, &mut diags);
    for k in &mut t {
        k.span.s += base;
        k.span.e += base;
    }
    for d in &mut diags {
        d.span.s += base;
        d.span.e += base;
        for e in &mut d.fix {
            e.span.s += base;
            e.span.e += base;
        }
    }
    let mut p = Parser { src, t, p: 0, diags, base, next_id, yields: vec![false] };
    let mut out = vec![];
    while !p.is(&Tok::Eof) {
        if p.is(&Tok::Indent) {
            let s = p.span();
            p.diags.push(Diag::err("E001", s, "unexpected indent").edit(s, ""));
            p.p += 1;
            continue;
        }
        if matches!(p.cur(), Tok::Newline | Tok::Dedent) {
            p.p += 1;
            continue;
        }
        p.stmt_into(&mut out);
    }
    (out, p.diags)
}

impl<'a> Parser<'a> {
    fn cur(&self) -> &Tok {
        &self.t[self.p].t
    }
    fn peek(&self, n: usize) -> &Tok {
        &self.t[(self.p + n).min(self.t.len() - 1)].t
    }
    fn span(&self) -> Span {
        self.t[self.p].span
    }
    fn prev(&self) -> Span {
        self.t[self.p.saturating_sub(1)].span
    }
    fn is(&self, t: &Tok) -> bool {
        self.cur() == t
    }
    fn op(&self, o: &str) -> bool {
        matches!(self.cur(), Tok::Op(x) if *x == o)
    }
    fn kw(&self, k: &str) -> bool {
        matches!(self.cur(), Tok::Name(x) if &**x == k)
    }
    fn eat(&mut self, o: &str) -> bool {
        let r = self.op(o);
        self.p += r as usize;
        r
    }
    fn eat_kw(&mut self, k: &str) -> bool {
        let r = self.kw(k);
        self.p += r as usize;
        r
    }
    fn describe(&self) -> String {
        match self.cur() {
            Tok::Name(n) => format!("`{n}`"),
            Tok::Op(o) => format!("`{o}`"),
            Tok::Newline => "end of line".into(),
            Tok::Indent => "indent".into(),
            Tok::Dedent => "end of block".into(),
            Tok::Eof => "end of file".into(),
            Tok::Str(_) | Tok::FStr(_) => "string".into(),
            _ => "number".into(),
        }
    }
    fn fail<T>(&mut self, d: Diag) -> R<T> {
        self.diags.push(d);
        Err(())
    }
    fn unexpected<T>(&mut self, want: &str) -> R<T> {
        let d = Diag::err("E100", self.span(), format!("expected {want}, found {}", self.describe()));
        self.fail(d)
    }
    /// Consume `o`; if it is missing but obvious, insert it and carry on.
    fn expect(&mut self, o: &'static str) -> R<()> {
        if self.eat(o) {
            return Ok(());
        }
        let at = Span { s: self.prev().e, e: self.prev().e };
        if matches!(self.cur(), Tok::Newline | Tok::Eof | Tok::Indent) || o == ":" {
            self.diags.push(Diag::err("E101", at, format!("missing `{o}`")).edit(at, o));
            return Ok(());
        }
        self.unexpected(&format!("`{o}`"))
    }
    fn e(&self, k: EK, s: Span) -> Expr {
        Expr { k, span: s.to(self.prev()) }
    }
    fn ident(&mut self) -> R<(Rc<str>, Span)> {
        if let Tok::Name(n) = self.cur().clone() {
            let s = self.span();
            if KEYWORDS.contains(&&*n) {
                let d = Diag::err("E102", s, format!("`{n}` is a keyword and cannot be a name")).edit(s, format!("{n}_"));
                return self.fail(d);
            }
            self.p += 1;
            return Ok((n, s));
        }
        self.unexpected("a name")
    }
    fn id(&self) -> u32 {
        let i = self.next_id.get();
        self.next_id.set(i + 1);
        i
    }

    // ------------------------------------------------------------ statements

    fn sync(&mut self) {
        let mut depth = 0i32;
        while !self.is(&Tok::Eof) {
            match self.cur() {
                Tok::Newline => {
                    self.p += 1;
                    if depth == 0 && !self.is(&Tok::Indent) {
                        return;
                    }
                }
                Tok::Indent => {
                    depth += 1;
                    self.p += 1
                }
                Tok::Dedent => {
                    if depth == 0 {
                        return;
                    }
                    depth -= 1;
                    self.p += 1;
                    if depth == 0 {
                        return;
                    }
                }
                _ => self.p += 1,
            }
        }
    }

    fn stmt_into(&mut self, out: &mut Vec<Stmt>) {
        let start = self.p;
        if self.stmt(out).is_err() {
            if self.p == start {
                self.p += 1;
            }
            self.sync();
        }
    }

    fn block(&mut self) -> R<Vec<Stmt>> {
        self.expect(":")?;
        let mut out = vec![];
        if !self.is(&Tok::Newline) {
            self.simple_line(&mut out)?;
            return Ok(out);
        }
        self.p += 1;
        if !self.is(&Tok::Indent) {
            let at = Span { s: self.prev().s, e: self.prev().s };
            let d = Diag::err("E103", at, "expected an indented block");
            self.diags.push(d.hint("indent the body, or write `pass`"));
            return Ok(out);
        }
        self.p += 1;
        while !matches!(self.cur(), Tok::Dedent | Tok::Eof) {
            if self.is(&Tok::Newline) {
                self.p += 1;
                continue;
            }
            if self.is(&Tok::Indent) {
                let s = self.span();
                self.diags.push(Diag::err("E001", s, "unexpected indent"));
                self.p += 1;
                self.sync();
                continue;
            }
            self.stmt_into(&mut out);
        }
        if self.is(&Tok::Dedent) {
            self.p += 1;
        }
        Ok(out)
    }

    fn simple_line(&mut self, out: &mut Vec<Stmt>) -> R<()> {
        loop {
            let s = self.simple()?;
            out.push(s);
            if self.eat(";") {
                if matches!(self.cur(), Tok::Newline | Tok::Eof) {
                    break;
                }
                continue;
            }
            break;
        }
        if self.is(&Tok::Newline) {
            self.p += 1;
            return Ok(());
        }
        if matches!(self.cur(), Tok::Eof | Tok::Dedent) {
            return Ok(());
        }
        if self.op("{") {
            let s = self.span();
            let d = Diag::err("E104", s, "blocks use `:` and indentation, not braces");
            return self.fail(d);
        }
        self.unexpected("end of line")
    }

    fn stmt(&mut self, out: &mut Vec<Stmt>) -> R<()> {
        let s = self.span();
        let mk = |p: &Self, k: SK| Stmt { k, span: s.to(p.prev()) };
        let word = match self.cur() {
            Tok::Name(n) => n.clone(),
            Tok::Op("@") => {
                let mut decs = vec![];
                while self.eat("@") {
                    decs.push(self.expr()?);
                    if self.is(&Tok::Newline) {
                        self.p += 1;
                    }
                }
                if self.kw("class") {
                    let c = self.class(decs)?;
                    out.push(mk(self, SK::Class(c)));
                } else {
                    let f = self.def(decs)?;
                    out.push(mk(self, SK::Def(f.clone(), name(&f.name, f.span))));
                }
                return Ok(());
            }
            _ => return self.simple_line(out),
        };
        match &*word {
            "if" => {
                self.p += 1;
                let r = self.if_rest(s)?;
                out.push(r);
            }
            "elif" | "else" | "except" | "finally" => {
                let d = Diag::err("E105", s, format!("`{word}` has no matching block above it"));
                return self.fail(d);
            }
            "while" => {
                self.p += 1;
                let c = self.expr()?;
                let b = self.block()?;
                let e = if self.eat_kw("else") { self.block()? } else { vec![] };
                out.push(mk(self, SK::While(c, b, e)));
            }
            "for" => {
                self.p += 1;
                let t = self.targets()?;
                if !self.eat_kw("in") {
                    return self.unexpected("`in`");
                }
                let i = self.expr_list()?;
                let b = self.block()?;
                let e = if self.eat_kw("else") { self.block()? } else { vec![] };
                out.push(mk(self, SK::For(t, i, b, e)));
            }
            "def" => {
                let f = self.def(vec![])?;
                out.push(mk(self, SK::Def(f.clone(), name(&f.name, f.span))));
            }
            "function" | "fn" | "func" if matches!(self.peek(1), Tok::Name(_)) && matches!(self.peek(2), Tok::Op("(")) => {
                self.diags.push(Diag::err("E012", s, format!("`{word}` is spelled `def`")).edit(s, "def"));
                let f = self.def(vec![])?;
                out.push(mk(self, SK::Def(f.clone(), name(&f.name, f.span))));
            }
            "let" | "const" | "var" if matches!(self.peek(1), Tok::Name(_)) && matches!(self.peek(2), Tok::Op("=" | ":")) => {
                let sp = Span { s: s.s, e: self.t[self.p + 1].span.s };
                self.diags.push(Diag::err("E013", sp, format!("variables need no `{word}`")).edit(sp, ""));
                self.p += 1;
                return self.simple_line(out);
            }
            "class" => {
                let c = self.class(vec![])?;
                out.push(mk(self, SK::Class(c)));
            }
            "try" => {
                self.p += 1;
                let b = self.block()?;
                let mut hs = vec![];
                while self.kw("except") {
                    let hs0 = self.span();
                    self.p += 1;
                    let mut types = vec![];
                    let mut nm = None;
                    if !self.op(":") {
                        let e = self.expr_list()?;
                        types = match e.k {
                            EK::Tuple(v) => v,
                            _ => vec![e],
                        };
                        if self.eat_kw("as") {
                            let (n, sp) = self.ident()?;
                            nm = Some(name(&n, sp));
                        }
                    }
                    let body = self.block()?;
                    hs.push(Handler { types, name: nm, body, span: hs0 });
                }
                let e = if self.eat_kw("else") { self.block()? } else { vec![] };
                let f = if self.eat_kw("finally") { self.block()? } else { vec![] };
                if hs.is_empty() && f.is_empty() {
                    self.diags.push(Diag::err("E106", s, "`try` needs an `except` or `finally`"));
                }
                out.push(mk(self, SK::Try(b, hs, e, f)));
            }
            "with" => {
                self.p += 1;
                let mut items = vec![];
                loop {
                    let e = self.expr()?;
                    let t = if self.eat_kw("as") { Some(self.targets()?) } else { None };
                    items.push((e, t));
                    if !self.eat(",") {
                        break;
                    }
                }
                let b = self.block()?;
                out.push(mk(self, SK::With(items, b)));
            }
            "async" | "await" => {
                let d = Diag::err("E107", s, "async code is not supported").hint("write it as ordinary blocking code");
                return self.fail(d);
            }
            "match" if self.match_ahead() => {
                self.p += 1;
                let subj = self.expr_list()?;
                self.expect(":")?;
                if self.is(&Tok::Newline) {
                    self.p += 1
                }
                if !self.is(&Tok::Indent) {
                    return self.unexpected("an indented block of `case`s");
                }
                self.p += 1;
                let mut cases = vec![];
                while self.kw("case") {
                    let cs = self.span();
                    self.p += 1;
                    let first = self.pattern()?;
                    let pat = if self.op(",") {
                        let mut v = vec![first];
                        while self.eat(",") {
                            if self.op(":") || self.kw("if") {
                                break;
                            }
                            v.push(self.pattern()?);
                        }
                        Self::seq(v)
                    } else {
                        first
                    };
                    let guard = if self.eat_kw("if") { Some(self.expr()?) } else { None };
                    let body = self.block()?;
                    cases.push(Case { pat, guard, body, span: cs });
                    while self.is(&Tok::Newline) {
                        self.p += 1
                    }
                }
                if !self.is(&Tok::Dedent) && !self.is(&Tok::Eof) {
                    return self.unexpected("`case`");
                }
                if self.is(&Tok::Dedent) {
                    self.p += 1;
                }
                out.push(mk(self, SK::Match(subj, cases)));
            }
            _ => return self.simple_line(out),
        }
        Ok(())
    }

    fn if_rest(&mut self, s: Span) -> R<Stmt> {
        let c = self.expr()?;
        if self.op("=") {
            let sp = self.span();
            self.diags.push(Diag::err("E108", sp, "`=` assigns; a comparison is `==`").edit(sp, "=="));
            self.p += 1;
            self.expr()?;
        }
        let b = self.block()?;
        let es = self.span();
        let e = if self.eat_kw("elif") {
            vec![self.if_rest(es)?]
        } else if self.kw("else") && matches!(self.peek(1), Tok::Name(n) if &**n == "if") {
            let sp = es.to(self.t[self.p + 1].span);
            self.diags.push(Diag::err("E014", sp, "`else if` is spelled `elif`").edit(sp, "elif"));
            self.p += 2;
            vec![self.if_rest(es)?]
        } else if self.eat_kw("else") {
            self.block()?
        } else {
            vec![]
        };
        Ok(Stmt { k: SK::If(c, b, e), span: s.to(self.prev()) })
    }

    fn match_ahead(&self) -> bool {
        // `match` is only a keyword when the line ends with `:` and a `case` follows.
        let mut i = 1;
        let mut d = 0;
        loop {
            match self.peek(i) {
                Tok::Op("(" | "[" | "{") => d += 1,
                Tok::Op(")" | "]" | "}") => d -= 1,
                Tok::Op(":") if d == 0 => {
                    return i > 1
                        && matches!(self.peek(i + 1), Tok::Newline)
                        && matches!(self.peek(i + 3), Tok::Name(n) if &**n == "case")
                }
                Tok::Newline | Tok::Eof => return false,
                _ => {}
            }
            i += 1;
        }
    }

    fn seq(v: Vec<Pat>) -> Pat {
        let star = v.iter().position(|p| matches!(p, Pat::Star(_)));
        Pat::Seq(v, star)
    }

    fn pattern(&mut self) -> R<Pat> {
        let mut alts = vec![self.pat_atom()?];
        while self.eat("|") {
            alts.push(self.pat_atom()?);
        }
        let mut p = if alts.len() == 1 { alts.pop().unwrap() } else { Pat::Or(alts) };
        if self.eat_kw("as") {
            let (n, s) = self.ident()?;
            p = Pat::As(Box::new(p), name(&n, s));
        }
        Ok(p)
    }

    fn pat_atom(&mut self) -> R<Pat> {
        let s = self.span();
        match self.cur().clone() {
            Tok::Name(n) if matches!(&*n, "None" | "True" | "False") => Ok(Pat::Lit(self.atom()?)),
            Tok::Name(n) => {
                self.p += 1;
                if self.op(".") || self.op("(") {
                    let mut e = name(&n, s);
                    while self.eat(".") {
                        let (a, _) = self.ident()?;
                        e = self.e(EK::Attr(Box::new(e), a), s);
                    }
                    if !self.eat("(") {
                        return Ok(Pat::Value(e));
                    }
                    let (mut pos, mut kw) = (vec![], vec![]);
                    while !self.op(")") {
                        if matches!(self.peek(1), Tok::Op("=")) {
                            let (k, _) = self.ident()?;
                            self.p += 1;
                            kw.push((k, self.pattern()?));
                        } else {
                            pos.push(self.pattern()?);
                        }
                        if !self.eat(",") {
                            break;
                        }
                    }
                    self.expect(")")?;
                    return Ok(Pat::Class(e, pos, kw));
                }
                Ok(if &*n == "_" { Pat::Wild } else { Pat::Bind(name(&n, s)) })
            }
            Tok::Op("*") => {
                self.p += 1;
                let (n, sp) = self.ident()?;
                Ok(Pat::Star(if &*n == "_" { None } else { Some(name(&n, sp)) }))
            }
            Tok::Op(o @ ("(" | "[")) => {
                self.p += 1;
                let close = if o == "(" { ")" } else { "]" };
                let mut v = vec![];
                let mut comma = false;
                while !self.op(close) {
                    v.push(self.pattern()?);
                    if !self.eat(",") {
                        break;
                    }
                    comma = true;
                }
                self.expect(close)?;
                if o == "(" && v.len() == 1 && !comma {
                    return Ok(v.pop().unwrap());
                }
                Ok(Self::seq(v))
            }
            Tok::Op("{") => {
                self.p += 1;
                let mut v = vec![];
                while !self.op("}") {
                    let k = self.atom()?;
                    self.expect(":")?;
                    v.push((k, self.pattern()?));
                    if !self.eat(",") {
                        break;
                    }
                }
                self.expect("}")?;
                Ok(Pat::Map(v))
            }
            _ => Ok(Pat::Lit(self.unary()?)),
        }
    }

    fn doc(body: &[Stmt]) -> Option<(Rc<str>, Span)> {
        match body.first() {
            Some(Stmt { k: SK::Expr(Expr { k: EK::Str(s), span }), .. }) => Some((s.clone(), *span)),
            _ => None,
        }
    }

    fn def(&mut self, decorators: Vec<Expr>) -> R<Rc<Func>> {
        self.p += 1;
        let (nm, sp) = self.ident()?;
        self.expect("(")?;
        let params = self.params(")", true)?;
        self.expect(")")?;
        let ret = if self.eat("->") { Some(self.expr()?) } else { None };
        self.yields.push(false);
        let body = self.block();
        let y = self.yields.pop().unwrap();
        let body = body?;
        Ok(Rc::new(Func {
            id: self.id(),
            name: nm,
            params,
            ret,
            doc: Self::doc(&body),
            body,
            decorators,
            span: sp,
            is_lambda: false,
            has_yield: Cell::new(y),
            scope: RefCell::default(),
        }))
    }

    fn params(&mut self, end: &str, anns: bool) -> R<Vec<Param>> {
        let mut v: Vec<Param> = vec![];
        let mut kwonly = false;
        while !self.op(end) {
            if self.eat("/") {
                if !self.eat(",") {
                    break;
                }
                continue;
            }
            if self.op("**") {
                let d = Diag::err("E109", self.span(), "`**kwargs` is not supported")
                    .hint("take a dict parameter, or name each argument");
                return self.fail(d);
            }
            let star = self.eat("*");
            if star && self.op(",") {
                self.p += 1;
                kwonly = true;
                continue;
            }
            let (n, s) = self.ident()?;
            let ann = if anns && self.eat(":") { Some(self.expr()?) } else { None };
            let default = if self.eat("=") { Some(self.expr()?) } else { None };
            v.push(Param { name: n, ann, default, span: s, star, kwonly, res: Cell::new(Res::Unresolved) });
            if star {
                kwonly = true;
            }
            if !self.eat(",") {
                break;
            }
        }
        Ok(v)
    }

    fn class(&mut self, decorators: Vec<Expr>) -> R<Rc<Class>> {
        self.p += 1;
        let (nm, sp) = self.ident()?;
        let mut bases = vec![];
        if self.op("[") {
            let d = Diag::err("E110", self.span(), "generic classes are not supported yet")
                .hint("drop the type parameters; field types are inferred");
            return self.fail(d);
        }
        if self.eat("(") {
            while !self.op(")") {
                if matches!(self.peek(1), Tok::Op("=")) {
                    self.p += 2;
                    self.expr()?;
                } else {
                    bases.push(self.expr()?);
                }
                if !self.eat(",") {
                    break;
                }
            }
            self.expect(")")?;
        }
        let body = self.block()?;
        let (mut fields, mut methods) = (vec![], vec![]);
        let doc = Self::doc(&body);
        for (i, st) in body.into_iter().enumerate() {
            match st.k {
                SK::Ann(Expr { k: EK::Name(n, _), span }, a, d) => {
                    fields.push(FieldDecl { name: n, ann: Some(a), default: d, span })
                }
                SK::Assign(t, v) if t.len() == 1 && matches!(t[0].k, EK::Name(..)) => {
                    if let EK::Name(n, _) = &t[0].k {
                        fields.push(FieldDecl { name: n.clone(), ann: None, default: Some(v), span: t[0].span })
                    }
                }
                SK::Def(f, _) => methods.push(f),
                SK::Pass | SK::Expr(Expr { k: EK::Ellipsis, .. }) => {}
                SK::Expr(Expr { k: EK::Str(_), .. }) if i == 0 => {}
                _ => self.diags.push(Diag::err("E111", st.span, "only fields and methods can appear in a class body")),
            }
        }
        Ok(Rc::new(Class { id: self.id(), name: nm, bases, fields, methods, decorators, span: sp, doc }))
    }

    fn dotted(&mut self) -> R<Rc<str>> {
        let (n, _) = self.ident()?;
        let mut s = n.to_string();
        while self.eat(".") {
            s.push('.');
            s.push_str(&self.ident()?.0);
        }
        Ok(s.into())
    }

    fn simple(&mut self) -> R<Stmt> {
        let s = self.span();
        let mk = |p: &Self, k: SK| Ok(Stmt { k, span: s.to(p.prev()) });
        if let Tok::Name(n) = self.cur().clone() {
            match &*n {
                "pass" => {
                    self.p += 1;
                    return mk(self, SK::Pass);
                }
                "break" => {
                    self.p += 1;
                    return mk(self, SK::Break);
                }
                "continue" => {
                    self.p += 1;
                    return mk(self, SK::Continue);
                }
                "return" => {
                    self.p += 1;
                    let v = if matches!(self.cur(), Tok::Newline | Tok::Eof | Tok::Dedent) || self.op(";") {
                        None
                    } else {
                        Some(self.expr_list()?)
                    };
                    return mk(self, SK::Return(v));
                }
                "raise" => {
                    self.p += 1;
                    let v = if matches!(self.cur(), Tok::Newline | Tok::Eof) { None } else { Some(self.expr()?) };
                    if self.eat_kw("from") {
                        self.expr()?;
                    }
                    return mk(self, SK::Raise(v));
                }
                "assert" => {
                    self.p += 1;
                    let c = self.expr()?;
                    let m = if self.eat(",") { Some(self.expr()?) } else { None };
                    return mk(self, SK::Assert(c, m));
                }
                "global" | "nonlocal" => {
                    self.p += 1;
                    let mut v = vec![self.ident()?.0];
                    while self.eat(",") {
                        v.push(self.ident()?.0)
                    }
                    return mk(self, if &*n == "global" { SK::Global(v) } else { SK::Nonlocal(v) });
                }
                "del" => {
                    self.p += 1;
                    let e = self.expr_list()?;
                    let v = match e.k {
                        EK::Tuple(v) => v,
                        _ => vec![e],
                    };
                    return mk(self, SK::Del(v));
                }
                "import" => {
                    self.p += 1;
                    let mut v = vec![];
                    loop {
                        let m = self.dotted()?;
                        let a = if self.eat_kw("as") { self.ident()?.0 } else { m.clone() };
                        v.push((m, a));
                        if !self.eat(",") {
                            break;
                        }
                    }
                    return mk(self, SK::Import(v));
                }
                "from" => {
                    self.p += 1;
                    let m = self.dotted()?;
                    if !self.eat_kw("import") {
                        return self.unexpected("`import`");
                    }
                    if self.eat("*") {
                        return mk(self, SK::From(m, vec![("*".into(), "*".into())]));
                    }
                    let paren = self.eat("(");
                    let mut v = vec![];
                    while !self.op(")") {
                        let (n, _) = self.ident()?;
                        let a = if self.eat_kw("as") { self.ident()?.0 } else { n.clone() };
                        v.push((n, a));
                        if !self.eat(",") {
                            break;
                        }
                    }
                    if paren {
                        self.expect(")")?;
                    }
                    return mk(self, SK::From(m, v));
                }
                "type" if matches!(self.peek(1), Tok::Name(_)) && matches!(self.peek(2), Tok::Op("=")) => {
                    self.p += 1;
                    let (n, _) = self.ident()?;
                    self.p += 1;
                    let e = self.expr()?;
                    return mk(self, SK::TypeAlias(n, e));
                }
                _ => {}
            }
        }
        let e = self.expr_list()?;
        if self.eat(":") {
            let a = self.expr()?;
            let v = if self.eat("=") { Some(self.expr_list()?) } else { None };
            return mk(self, SK::Ann(e, a, v));
        }
        if self.op("=") {
            let mut ts = vec![e];
            let mut v = None;
            while self.eat("=") {
                if let Some(p) = v.take() {
                    ts.push(p);
                }
                v = Some(self.expr_list()?);
            }
            for t in &ts {
                self.check_target(t);
            }
            return mk(self, SK::Assign(ts, v.unwrap()));
        }
        // `i++`
        if let (Tok::Op(a @ ("+" | "-")), Tok::Op(b)) = (self.cur().clone(), self.peek(1).clone()) {
            if a == b && matches!(self.peek(2), Tok::Newline | Tok::Eof | Tok::Dedent) {
                let sp = self.span().to(self.t[self.p + 1].span);
                self.diags.push(Diag::err("E015", sp, format!("`{a}{b}` does not exist")).edit(sp, format!(" {a}= 1")));
                self.p += 2;
                let one = Expr { k: EK::Int(1), span: sp };
                return mk(self, SK::Aug(e, if a == "+" { Op::Add } else { Op::Sub }, one));
            }
        }
        if let Tok::Op(o) = *self.cur() {
            let op = match o {
                "+=" => Op::Add,
                "-=" => Op::Sub,
                "*=" => Op::Mul,
                "/=" => Op::Div,
                "//=" => Op::FloorDiv,
                "%=" => Op::Mod,
                "**=" => Op::Pow,
                "&=" => Op::BitAnd,
                "|=" => Op::BitOr,
                "^=" => Op::BitXor,
                "<<=" => Op::Shl,
                ">>=" => Op::Shr,
                _ => return mk(self, SK::Expr(e)),
            };
            self.p += 1;
            let v = self.expr_list()?;
            return mk(self, SK::Aug(e, op, v));
        }
        mk(self, SK::Expr(e))
    }

    fn check_target(&mut self, t: &Expr) {
        match &t.k {
            EK::Name(..) | EK::Attr(..) | EK::Index(..) | EK::Slice(..) => {}
            EK::Tuple(v) | EK::List(v) => {
                for x in v {
                    match &x.k {
                        EK::Star(i) => self.check_target(i),
                        _ => self.check_target(x),
                    }
                }
            }
            _ => self.diags.push(Diag::err("E112", t.span, "cannot assign to this expression")),
        }
    }

    // ----------------------------------------------------------- expressions

    fn targets(&mut self) -> R<Expr> {
        let s = self.span();
        let mut v = vec![];
        let mut comma = false;
        loop {
            let e = if self.op("*") {
                self.p += 1;
                let i = self.postfix()?;
                self.e(EK::Star(Box::new(i)), s)
            } else {
                self.postfix()?
            };
            v.push(e);
            if !self.eat(",") {
                break;
            }
            comma = true;
            if self.kw("in") || self.op("=") {
                break;
            }
        }
        if v.len() == 1 && !comma {
            return Ok(v.pop().unwrap());
        }
        Ok(self.e(EK::Tuple(v), s))
    }

    fn expr_list(&mut self) -> R<Expr> {
        let s = self.span();
        let first = self.star_expr()?;
        if !self.op(",") {
            return Ok(first);
        }
        let mut v = vec![first];
        while self.eat(",") {
            if matches!(self.cur(), Tok::Newline | Tok::Eof | Tok::Op("=" | ")" | ":" | "]" | "}")) {
                break;
            }
            v.push(self.star_expr()?);
        }
        Ok(self.e(EK::Tuple(v), s))
    }

    fn star_expr(&mut self) -> R<Expr> {
        let s = self.span();
        if self.eat("*") {
            let e = self.or_bits()?;
            return Ok(self.e(EK::Star(Box::new(e)), s));
        }
        self.expr()
    }

    pub fn expr(&mut self) -> R<Expr> {
        let s = self.span();
        if self.kw("lambda") {
            self.p += 1;
            let params = self.params(":", false)?;
            self.expect(":")?;
            let b = self.expr()?;
            let sp = s.to(self.prev());
            let f = Func {
                id: self.id(),
                name: "<lambda>".into(),
                params,
                ret: None,
                body: vec![Stmt { span: b.span, k: SK::Return(Some(b)) }],
                decorators: vec![],
                span: sp,
                doc: None,
                is_lambda: true,
                has_yield: Cell::new(false),
                scope: RefCell::default(),
            };
            return Ok(Expr { k: EK::Lambda(Rc::new(f)), span: sp });
        }
        if self.kw("yield") {
            *self.yields.last_mut().unwrap() = true;
            let d = Diag::err("E113", s, "generators (`yield`) are not supported")
                .hint("build a list and return it: `out.append(x)` instead of `yield x`, then `return out`");
            return self.fail(d);
        }
        if self.kw("await") {
            let d = Diag::err("E107", s, "async code is not supported").hint("call the function directly");
            return self.fail(d);
        }
        let a = self.or()?;
        if self.kw("if") {
            self.p += 1;
            let c = self.or()?;
            if !self.eat_kw("else") {
                return self.unexpected("`else`");
            }
            let b = self.expr()?;
            return Ok(self.e(EK::IfExp(Box::new(c), Box::new(a), Box::new(b)), s));
        }
        if self.op("?") {
            let sp = self.span();
            let d = Diag::err("E016", sp, "there is no `c ? a : b`").hint("write `a if c else b`");
            return self.fail(d);
        }
        if self.op(":=") {
            self.p += 1;
            let v = self.expr()?;
            return Ok(self.e(EK::Walrus(Box::new(a), Box::new(v)), s));
        }
        Ok(a)
    }

    fn or(&mut self) -> R<Expr> {
        let s = self.span();
        let a = self.and()?;
        if !self.kw("or") {
            return Ok(a);
        }
        let mut v = vec![a];
        while self.eat_kw("or") {
            v.push(self.and()?);
        }
        Ok(self.e(EK::Or(v), s))
    }
    fn and(&mut self) -> R<Expr> {
        let s = self.span();
        let a = self.not()?;
        if !self.kw("and") {
            return Ok(a);
        }
        let mut v = vec![a];
        while self.eat_kw("and") {
            v.push(self.not()?);
        }
        Ok(self.e(EK::And(v), s))
    }
    fn not(&mut self) -> R<Expr> {
        let s = self.span();
        if self.eat_kw("not") {
            let e = self.not()?;
            return Ok(self.e(EK::Un(UnOp::Not, Box::new(e)), s));
        }
        self.cmp()
    }
    fn cmp(&mut self) -> R<Expr> {
        let s = self.span();
        let a = self.or_bits()?;
        let mut v = vec![];
        loop {
            let o = match self.cur() {
                Tok::Op("==") => CmpOp::Eq,
                Tok::Op("!=") => CmpOp::Ne,
                Tok::Op("<") => CmpOp::Lt,
                Tok::Op("<=") => CmpOp::Le,
                Tok::Op(">") => CmpOp::Gt,
                Tok::Op(">=") => CmpOp::Ge,
                Tok::Name(n) if &**n == "in" => CmpOp::In,
                Tok::Name(n) if &**n == "is" => {
                    self.p += 1;
                    let o = if self.kw("not") {
                        CmpOp::IsNot
                    } else {
                        self.p -= 1;
                        CmpOp::Is
                    };
                    o
                }
                Tok::Name(n) if &**n == "not" && matches!(self.peek(1), Tok::Name(m) if &**m == "in") => {
                    self.p += 1;
                    CmpOp::NotIn
                }
                _ => break,
            };
            self.p += 1;
            v.push((o, self.or_bits()?));
        }
        if v.is_empty() {
            return Ok(a);
        }
        Ok(self.e(EK::Cmp(Box::new(a), v), s))
    }

    fn or_bits(&mut self) -> R<Expr> {
        self.bin(0)
    }
    fn bin(&mut self, level: usize) -> R<Expr> {
        const L: [&[(&str, Op)]; 6] = [
            &[("|", Op::BitOr)],
            &[("^", Op::BitXor)],
            &[("&", Op::BitAnd)],
            &[("<<", Op::Shl), (">>", Op::Shr)],
            &[("+", Op::Add), ("-", Op::Sub)],
            &[("*", Op::Mul), ("/", Op::Div), ("//", Op::FloorDiv), ("%", Op::Mod)],
        ];
        if level == L.len() {
            return self.unary();
        }
        let s = self.span();
        let mut a = self.bin(level + 1)?;
        loop {
            let Tok::Op(o) = *self.cur() else { return Ok(a) };
            let Some((_, op)) = L[level].iter().find(|(x, _)| *x == o) else { return Ok(a) };
            // leave `i++` for the statement parser
            if matches!(o, "+" | "-")
                && matches!(self.peek(1), Tok::Op(b) if *b == o)
                && matches!(self.peek(2), Tok::Newline | Tok::Eof | Tok::Dedent)
            {
                return Ok(a);
            }
            self.p += 1;
            let b = self.bin(level + 1)?;
            a = self.e(EK::Bin(*op, Box::new(a), Box::new(b)), s);
        }
    }
    fn unary(&mut self) -> R<Expr> {
        let s = self.span();
        let u = match self.cur() {
            Tok::Op("-") => UnOp::Neg,
            Tok::Op("+") => UnOp::Pos,
            Tok::Op("~") => UnOp::Inv,
            _ => return self.power(),
        };
        self.p += 1;
        let e = self.unary()?;
        Ok(match (u, &e.k) {
            (UnOp::Neg, EK::Int(i)) => self.e(EK::Int(-*i), s),
            (UnOp::Neg, EK::Float(f)) => self.e(EK::Float(-*f), s),
            (UnOp::Neg, EK::BigInt(b)) => match format!("-{b}").parse::<i64>() {
                Ok(v) => self.e(EK::Int(v), s),
                Err(_) => self.e(EK::BigInt(format!("-{b}").into()), s),
            },
            _ => self.e(EK::Un(u, Box::new(e)), s),
        })
    }
    fn power(&mut self) -> R<Expr> {
        let s = self.span();
        let a = self.postfix()?;
        if self.eat("**") {
            let b = self.unary()?;
            return Ok(self.e(EK::Bin(Op::Pow, Box::new(a), Box::new(b)), s));
        }
        Ok(a)
    }

    fn postfix(&mut self) -> R<Expr> {
        let s = self.span();
        let mut e = self.atom()?;
        loop {
            if self.eat(".") {
                if let Tok::Name(n) = self.cur().clone() {
                    self.p += 1;
                    e = self.e(EK::Attr(Box::new(e), n), s);
                } else {
                    return self.unexpected("an attribute name");
                }
            } else if self.eat("(") {
                let (mut args, mut kw) = (vec![], vec![]);
                while !self.op(")") {
                    let as_ = self.span();
                    if self.eat("**") {
                        let d = Diag::err("E109", as_, "`**` unpacking in calls is not supported").hint("pass each argument by name");
                        return self.fail(d);
                    }
                    if self.eat("*") {
                        let x = self.expr()?;
                        args.push(self.e(EK::Star(Box::new(x)), as_));
                    } else if matches!(self.cur(), Tok::Name(_)) && matches!(self.peek(1), Tok::Op("=")) {
                        let (k, _) = self.ident()?;
                        self.p += 1;
                        kw.push((k, self.expr()?));
                    } else {
                        let x = self.expr()?;
                        if self.kw("for") {
                            let c = self.comp_fors()?;
                            args.push(self.e(EK::Comp(CompKind::Gen, Box::new(x), None, c), as_));
                        } else {
                            args.push(x);
                        }
                    }
                    if !self.eat(",") {
                        break;
                    }
                }
                self.expect(")")?;
                e = self.e(EK::Call(Box::new(e), args, kw), s);
            } else if self.eat("[") {
                e = self.subscript(e, s)?;
            } else {
                return Ok(e);
            }
        }
    }

    fn subscript(&mut self, e: Expr, s: Span) -> R<Expr> {
        let is = self.span();
        let mut parts: [Option<Box<Expr>>; 3] = [None, None, None];
        let mut n = 0;
        let mut colon = false;
        loop {
            if self.op("]") {
                break;
            }
            if self.eat(":") {
                colon = true;
                n += 1;
                if n > 2 {
                    return self.unexpected("`]`");
                }
                continue;
            }
            if parts[n].is_some() {
                return self.unexpected("`]`");
            }
            let x = if colon { self.expr()? } else { self.expr_list()? };
            parts[n] = Some(Box::new(x));
        }
        self.expect("]")?;
        let [a, b, c] = parts;
        if colon {
            return Ok(self.e(EK::Slice(Box::new(e), a, b, c), s));
        }
        match a {
            Some(i) => Ok(self.e(EK::Index(Box::new(e), i), s)),
            None => self.fail(Diag::err("E100", is, "empty subscript")),
        }
    }

    fn comp_fors(&mut self) -> R<Vec<CompFor>> {
        let mut v = vec![];
        while self.eat_kw("for") {
            let target = self.targets()?;
            if !self.eat_kw("in") {
                return self.unexpected("`in`");
            }
            let iter = self.or()?;
            let mut ifs = vec![];
            while self.eat_kw("if") {
                ifs.push(self.or()?);
            }
            v.push(CompFor { target, iter, ifs });
        }
        Ok(v)
    }

    fn fparts(&mut self, v: Vec<FTok>) -> R<Vec<FPart>> {
        let mut out = vec![];
        for f in v {
            match f {
                FTok::Lit(s) => out.push(FPart::Lit(s.into())),
                FTok::Field { start, end, conv, spec, debug } => {
                    let txt = &self.src[start as usize..end as usize];
                    if txt.trim().is_empty() {
                        let sp = Span { s: self.base + start, e: self.base + end };
                        return self.fail(Diag::err("E006", sp, "empty `{}` in f-string"));
                    }
                    let mut diags = vec![];
                    // Parenthesize so newlines inside the field are ignored.
                    let wrapped = format!("({txt})");
                    let mut t = lex(&wrapped, &mut diags);
                    let off = self.base + start;
                    for k in &mut t {
                        k.span.s = (k.span.s + off).saturating_sub(1);
                        k.span.e = (k.span.e + off).saturating_sub(1).min(self.base + end);
                    }
                    for d in &mut diags {
                        d.span.s = d.span.s + off - 1;
                        d.span.e = d.span.e + off - 1;
                        for e in &mut d.fix {
                            e.span.s = e.span.s + off - 1;
                            e.span.e = e.span.e + off - 1;
                        }
                    }
                    let mut p = Parser {
                        src: &wrapped,
                        t,
                        p: 1,
                        diags,
                        base: off - 1,
                        next_id: self.next_id,
                        yields: vec![false],
                    };
                    let e = p.expr_list();
                    if e.is_ok() && !p.op(")") {
                        let _ = p.unexpected::<()>("`}`");
                    }
                    self.diags.append(&mut p.diags);
                    let spec = match spec {
                        Some(s) => Some(self.fparts(s)?),
                        None => None,
                    };
                    let dbg = debug.map(Rc::from);
                    out.push(FPart::Val(Box::new(e?), conv, spec, dbg));
                }
            }
        }
        Ok(out)
    }

    fn atom(&mut self) -> R<Expr> {
        let s = self.span();
        let t = self.cur().clone();
        match t {
            Tok::Int(i) => {
                self.p += 1;
                Ok(self.e(EK::Int(i), s))
            }
            Tok::BigInt(i) => {
                self.p += 1;
                Ok(self.e(EK::BigInt(i), s))
            }
            Tok::Float(f) => {
                self.p += 1;
                Ok(self.e(EK::Float(f), s))
            }
            Tok::Str(_) | Tok::FStr(_) => {
                let mut parts: Vec<FPart> = vec![];
                loop {
                    match self.cur().clone() {
                        Tok::Str(x) => {
                            self.p += 1;
                            parts.push(FPart::Lit(x));
                        }
                        Tok::FStr(v) => {
                            self.p += 1;
                            parts.append(&mut self.fparts(v)?);
                        }
                        _ => break,
                    }
                }
                if parts.iter().all(|p| matches!(p, FPart::Lit(_))) {
                    let joined: String = parts.iter().map(|p| if let FPart::Lit(l) = p { &**l } else { "" }).collect();
                    return Ok(self.e(EK::Str(joined.into()), s));
                }
                Ok(self.e(EK::FStr(parts), s))
            }
            Tok::Name(n) => match &*n {
                "None" => {
                    self.p += 1;
                    Ok(self.e(EK::None, s))
                }
                "True" | "False" => {
                    self.p += 1;
                    Ok(self.e(EK::Bool(&*n == "True"), s))
                }
                _ => {
                    self.ident()?;
                    Ok(name(&n, s))
                }
            },
            Tok::Op("...") => {
                self.p += 1;
                Ok(self.e(EK::Ellipsis, s))
            }
            Tok::Op("(") => {
                self.p += 1;
                if self.eat(")") {
                    return Ok(self.e(EK::Tuple(vec![]), s));
                }
                let e = self.star_expr()?;
                if self.kw("for") {
                    let c = self.comp_fors()?;
                    self.expect(")")?;
                    return Ok(self.e(EK::Comp(CompKind::Gen, Box::new(e), None, c), s));
                }
                if self.op(",") {
                    let mut v = vec![e];
                    while self.eat(",") {
                        if self.op(")") {
                            break;
                        }
                        v.push(self.star_expr()?);
                    }
                    self.expect(")")?;
                    return Ok(self.e(EK::Tuple(v), s));
                }
                self.expect(")")?;
                Ok(Expr { k: e.k, span: s.to(self.prev()) })
            }
            Tok::Op("[") => {
                self.p += 1;
                let mut v = vec![];
                while !self.op("]") {
                    let e = self.star_expr()?;
                    if v.is_empty() && self.kw("for") {
                        let c = self.comp_fors()?;
                        self.expect("]")?;
                        return Ok(self.e(EK::Comp(CompKind::List, Box::new(e), None, c), s));
                    }
                    v.push(e);
                    if !self.eat(",") {
                        break;
                    }
                }
                self.expect("]")?;
                Ok(self.e(EK::List(v), s))
            }
            Tok::Op("{") => {
                self.p += 1;
                let (mut d, mut st) = (vec![], vec![]);
                while !self.op("}") {
                    if self.eat("**") {
                        let e = self.or_bits()?;
                        d.push((None, e));
                    } else {
                        let k = self.star_expr()?;
                        if self.eat(":") {
                            let v = self.expr()?;
                            if d.is_empty() && self.kw("for") {
                                let c = self.comp_fors()?;
                                self.expect("}")?;
                                return Ok(self.e(EK::Comp(CompKind::Dict, Box::new(k), Some(Box::new(v)), c), s));
                            }
                            d.push((Some(k), v));
                        } else {
                            if st.is_empty() && self.kw("for") {
                                let c = self.comp_fors()?;
                                self.expect("}")?;
                                return Ok(self.e(EK::Comp(CompKind::Set, Box::new(k), None, c), s));
                            }
                            st.push(k);
                        }
                    }
                    if !self.eat(",") {
                        break;
                    }
                }
                self.expect("}")?;
                Ok(self.e(if st.is_empty() { EK::Dict(d) } else { EK::Set(st) }, s))
            }
            _ => self.unexpected("an expression"),
        }
    }
}
