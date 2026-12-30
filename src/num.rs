//! Number and string behaviour shared by both engines, matching CPython digit for digit.
use num_bigint::BigInt;
use num_traits::{Signed, ToPrimitive, Zero};

/// `repr(float)`: shortest digits that round-trip.
pub fn float_repr(x: f64) -> String {
    if x.is_nan() {
        return "nan".into();
    }
    if x.is_infinite() {
        return if x > 0.0 { "inf" } else { "-inf" }.into();
    }
    if x == 0.0 {
        return if x.is_sign_negative() { "-0.0" } else { "0.0" }.into();
    }
    let a = x.abs();
    if (1e-4..1e16).contains(&a) {
        let s = format!("{x}");
        return if s.contains('.') { s } else { s + ".0" };
    }
    let s = format!("{x:e}");
    let (m, e) = s.split_once('e').unwrap();
    let e: i32 = e.parse().unwrap();
    format!("{m}e{}{:02}", if e < 0 { '-' } else { '+' }, e.abs())
}

pub fn round_n(x: f64, n: i64) -> f64 {
    if !x.is_finite() || n > 300 {
        return x;
    }
    if n >= 0 {
        return format!("{:.*}", n as usize, x).parse().unwrap();
    }
    if n < -308 {
        return 0.0 * x;
    }
    let p = 10f64.powi(-n as i32);
    round_even(x / p) * p
}
pub fn round_even(x: f64) -> f64 {
    let r = x.round();
    if (x - x.trunc()).abs() == 0.5 {
        2.0 * (x / 2.0).round()
    } else {
        r
    }
}
pub fn round_int(x: i64, n: i64) -> Option<i64> {
    if n >= 0 {
        return Some(x);
    }
    let p = 10i64.checked_pow((-n) as u32)?;
    let q = x.div_euclid(p);
    let r = x.rem_euclid(p);
    let up = r * 2 > p || (r * 2 == p && q % 2 != 0);
    (q + up as i64).checked_mul(p)
}

pub fn fmod(a: f64, b: f64) -> f64 {
    let r = a % b;
    if r != 0.0 && (r < 0.0) != (b < 0.0) {
        r + b
    } else if r == 0.0 {
        0f64.copysign(b)
    } else {
        r
    }
}
pub fn ffloordiv(a: f64, b: f64) -> f64 {
    let m = a % b;
    let mut d = (a - m) / b;
    if m != 0.0 && (b < 0.0) != (m < 0.0) {
        d -= 1.0;
    }
    if d != 0.0 {
        let f = d.floor();
        if d - f > 0.5 {
            f + 1.0
        } else {
            f
        }
    } else {
        0f64.copysign(a / b)
    }
}
pub fn idiv(a: i64, b: i64) -> Option<i64> {
    let q = a.checked_div(b)?;
    Some(if (a % b != 0) && ((a < 0) != (b < 0)) { q - 1 } else { q })
}
pub fn imod(a: i64, b: i64) -> i64 {
    if b == -1 {
        return 0;
    }
    let r = a % b;
    if r != 0 && ((r < 0) != (b < 0)) {
        r + b
    } else {
        r
    }
}
/// Exact float of an integer ratio (`a / b` on ints), correct even past 2**53.
pub fn true_div(a: i64, b: i64) -> f64 {
    const M: i64 = 1 << 53;
    if (-M..=M).contains(&a) && (-M..=M).contains(&b) {
        return a as f64 / b as f64;
    }
    big_div(&BigInt::from(a), &BigInt::from(b))
}
pub fn big_div(a: &BigInt, b: &BigInt) -> f64 {
    if a.is_zero() {
        return 0.0;
    }
    let neg = a.is_negative() != b.is_negative();
    let (a, b) = (a.abs(), b.abs());
    // Scale so the quotient has at least 64 significant bits, then round once.
    let shift = 66 - (a.bits() as i64 - b.bits() as i64);
    let (n, d) = if shift > 0 { (a << shift as usize, b) } else { (a, b << (-shift) as usize) };
    let q: BigInt = &n / &d;
    let sticky = !(&n % &d).is_zero();
    let q = if sticky { q | BigInt::from(1) } else { q };
    let r = big_to_f64(&q) * 2f64.powi((-shift / 2) as i32) * 2f64.powi((-shift - (-shift / 2)) as i32);
    if neg {
        -r
    } else {
        r
    }
}
pub fn big_to_f64(b: &BigInt) -> f64 {
    let bits = b.bits();
    if bits <= 64 {
        return b.to_i128().unwrap() as f64;
    }
    let sh = bits - 64;
    let m: BigInt = b.abs() >> sh as usize;
    let lost = (m.clone() << sh as usize) != b.abs();
    let m = m.to_u64().unwrap() as u128 * 2 + lost as u128;
    let v = m as f64 * 2f64.powi(sh as i32 - 1);
    if b.is_negative() {
        -v
    } else {
        v
    }
}

pub fn parse_int(s: &str, base: u32) -> Option<BigInt> {
    let t = s.trim().replace('_', "");
    let (neg, t) = match t.as_bytes().first() {
        Some(b'-') => (true, &t[1..]),
        Some(b'+') => (false, &t[1..]),
        _ => (false, &t[..]),
    };
    let l = t.to_ascii_lowercase();
    let (base, t) = match (base, l.get(..2)) {
        (16 | 0, Some("0x")) => (16, &t[2..]),
        (2 | 0, Some("0b")) => (2, &t[2..]),
        (8 | 0, Some("0o")) => (8, &t[2..]),
        (0, _) => (10, t),
        (b, _) => (b, t),
    };
    if t.is_empty() || !t.chars().all(|c| c.is_digit(base)) {
        return None;
    }
    let v = BigInt::parse_bytes(t.as_bytes(), base)?;
    Some(if neg { -v } else { v })
}
pub fn parse_float(s: &str) -> Option<f64> {
    let t = s.trim().replace('_', "");
    let l = t.to_ascii_lowercase();
    match l.trim_start_matches(['+', '-']) {
        "inf" | "infinity" => return Some(if l.starts_with('-') { f64::NEG_INFINITY } else { f64::INFINITY }),
        "nan" => return Some(f64::NAN),
        _ => {}
    }
    if !l.bytes().all(|c| c.is_ascii_digit() || matches!(c, b'.' | b'e' | b'+' | b'-')) || !l.bytes().any(|c| c.is_ascii_digit()) {
        return None;
    }
    l.parse().ok()
}

pub fn str_repr(s: &str) -> String {
    let q = if s.contains('\'') && !s.contains('"') { '"' } else { '\'' };
    let mut o = String::with_capacity(s.len() + 2);
    o.push(q);
    for c in s.chars() {
        match c {
            '\n' => o.push_str("\\n"),
            '\t' => o.push_str("\\t"),
            '\r' => o.push_str("\\r"),
            '\\' => o.push_str("\\\\"),
            c if c == q => {
                o.push('\\');
                o.push(c)
            }
            c if (c as u32) < 32 || (127..161).contains(&(c as u32)) => o.push_str(&format!("\\x{:02x}", c as u32)),
            c => o.push(c),
        }
    }
    o.push(q);
    o
}

// ------------------------------------------------------------------ format()

pub struct Spec {
    fill: char,
    align: char,
    sign: char,
    alt: bool,
    zero: bool,
    width: usize,
    comma: char,
    prec: Option<usize>,
    pub ty: char,
}
pub fn parse_spec(s: &str) -> Result<Spec, String> {
    let c: Vec<char> = s.chars().collect();
    let mut i = 0;
    let mut f = Spec { fill: ' ', align: '\0', sign: '-', alt: false, zero: false, width: 0, comma: '\0', prec: None, ty: '\0' };
    let is_al = |c: Option<&char>| matches!(c, Some('<' | '>' | '^' | '='));
    if is_al(c.get(1)) {
        f.fill = c[0];
        f.align = c[1];
        i = 2;
    } else if is_al(c.first()) {
        f.align = c[0];
        i = 1;
    }
    if let Some(x @ ('+' | '-' | ' ')) = c.get(i) {
        f.sign = *x;
        i += 1;
    }
    if c.get(i) == Some(&'#') {
        f.alt = true;
        i += 1;
    }
    if c.get(i) == Some(&'0') {
        f.zero = true;
        i += 1;
    }
    let num = |i: &mut usize| {
        let mut n = None;
        while let Some(d) = c.get(*i).and_then(|c| c.to_digit(10)) {
            n = Some((n.unwrap_or(0usize) * 10 + d as usize).min(1_000_000));
            *i += 1;
        }
        n
    };
    f.width = num(&mut i).unwrap_or(0);
    if let Some(x @ (',' | '_')) = c.get(i) {
        f.comma = *x;
        i += 1;
    }
    if c.get(i) == Some(&'.') {
        i += 1;
        f.prec = Some(num(&mut i).ok_or("Format specifier missing precision")?);
    }
    if let Some(t) = c.get(i) {
        f.ty = *t;
        i += 1;
    }
    if i != c.len() {
        return Err(format!("Invalid format specifier '{s}'"));
    }
    if f.zero && f.align == '\0' {
        f.fill = '0';
        f.align = '=';
    }
    Ok(f)
}
fn group(digits: &str, sep: char, n: usize) -> String {
    let b = digits.as_bytes();
    let mut o = String::new();
    for (i, c) in b.iter().enumerate() {
        if i > 0 && (b.len() - i) % n == 0 {
            o.push(sep);
        }
        o.push(*c as char);
    }
    o
}
fn pad(f: &Spec, sign: &str, body: String, default: char) -> String {
    let len = sign.chars().count() + body.chars().count();
    let al = if f.align == '\0' { default } else { f.align };
    if len >= f.width {
        return format!("{sign}{body}");
    }
    let n = f.width - len;
    let fill = |n: usize| f.fill.to_string().repeat(n);
    match al {
        '<' => format!("{sign}{body}{}", fill(n)),
        '^' => format!("{}{sign}{body}{}", fill(n / 2), fill(n - n / 2)),
        '=' => {
            if f.comma != '\0' && f.fill == '0' {
                // zero padding is grouped too
                let (int, rest) = body.split_at(body.find(['.', 'e', '%']).unwrap_or(body.len()));
                let mut d: String = int.chars().filter(|c| c.is_ascii_digit()).collect();
                loop {
                    let g = group(&d, f.comma, 3);
                    if sign.len() + g.len() + rest.len() >= f.width {
                        return format!("{sign}{g}{rest}");
                    }
                    d.insert(0, '0');
                }
            }
            format!("{sign}{}{body}", fill(n))
        }
        _ => format!("{}{sign}{body}", fill(n)),
    }
}
fn sign_of(f: &Spec, neg: bool) -> &'static str {
    match (neg, f.sign) {
        (true, _) => "-",
        (_, '+') => "+",
        (_, ' ') => " ",
        _ => "",
    }
}
pub fn fmt_str(f: &Spec, s: &str) -> Result<String, String> {
    if !matches!(f.ty, '\0' | 's') {
        return Err(format!("Unknown format code '{}' for object of type 'str'", f.ty));
    }
    let b = match f.prec {
        Some(p) => s.chars().take(p).collect(),
        None => s.to_string(),
    };
    Ok(pad(f, "", b, '<'))
}
pub fn fmt_int(f: &Spec, v: &BigInt) -> Result<String, String> {
    if matches!(f.ty, 'f' | 'F' | 'e' | 'E' | 'g' | 'G' | '%') {
        return fmt_float(f, big_to_f64(v));
    }
    let a = v.abs();
    let (d, pre, n) = match f.ty {
        '\0' | 'd' | 'n' => (a.to_string(), "", 3),
        'x' => (a.to_str_radix(16), "0x", 4),
        'X' => (a.to_str_radix(16).to_uppercase(), "0X", 4),
        'b' => (a.to_str_radix(2), "0b", 4),
        'o' => (a.to_str_radix(8), "0o", 4),
        'c' => (char::from_u32(a.to_u32().unwrap_or(0xfffd)).unwrap_or('\u{fffd}').to_string(), "", 3),
        t => return Err(format!("Unknown format code '{t}' for object of type 'int'")),
    };
    let d = if f.comma != '\0' { group(&d, f.comma, n) } else { d };
    let sign = format!("{}{}", sign_of(f, v.is_negative()), if f.alt { pre } else { "" });
    Ok(pad(f, &sign, d, '>'))
}
pub fn fmt_float(f: &Spec, x: f64) -> Result<String, String> {
    let neg = x.is_sign_negative() && !x.is_nan();
    let a = x.abs();
    let exp2 = |s: String| {
        let (m, e) = s.split_once('e').unwrap();
        let e: i32 = e.parse().unwrap();
        format!("{m}e{}{:02}", if e < 0 { '-' } else { '+' }, e.abs())
    };
    let mut b = if !a.is_finite() {
        if a.is_nan() { "nan" } else { "inf" }.to_string()
    } else {
        match f.ty {
            'f' | 'F' => format!("{:.*}", f.prec.unwrap_or(6), a),
            '%' => format!("{:.*}%", f.prec.unwrap_or(6), a * 100.0),
            'e' | 'E' => exp2(format!("{:.*e}", f.prec.unwrap_or(6), a)),
            'g' | 'G' | '\0' | 'n' => {
                if f.ty == '\0' && f.prec.is_none() {
                    float_repr(a)
                } else {
                    let p = f.prec.unwrap_or(6).max(1);
                    let s = format!("{:.*e}", p - 1, a);
                    let e: i32 = s.split_once('e').unwrap().1.parse().unwrap();
                    let lim = if f.ty == '\0' { p as i32 - 1 } else { p as i32 };
                    let trim = |s: String| {
                        if s.contains('.') {
                            s.trim_end_matches('0').trim_end_matches('.').to_string()
                        } else {
                            s
                        }
                    };
                    if e < -4 || e >= lim {
                        let (m, _) = s.split_once('e').unwrap();
                        exp2(format!("{}e{e}", trim(m.to_string())))
                    } else {
                        let t = trim(format!("{:.*}", (p as i32 - 1 - e).max(0) as usize, a));
                        if f.ty == '\0' && !t.contains('.') {
                            t + ".0"
                        } else {
                            t
                        }
                    }
                }
            }
            t => return Err(format!("Unknown format code '{t}' for object of type 'float'")),
        }
    };
    if matches!(f.ty, 'E' | 'G' | 'F') {
        b = b.to_uppercase();
    }
    if f.comma != '\0' {
        let i = b.find(['.', 'e', '%']).unwrap_or(b.len());
        b = group(&b[..i], f.comma, 3) + &b[i..];
    }
    Ok(pad(f, sign_of(f, neg), b, '>'))
}

// ------------------------------------------------------------- str helpers

pub fn is_space(c: char) -> bool {
    c.is_whitespace() || ('\u{1c}'..='\u{1f}').contains(&c)
}
pub fn split_ws(s: &str, max: i64) -> Vec<&str> {
    let mut v = vec![];
    let mut r = s.trim_start_matches(is_space);
    while !r.is_empty() {
        if max >= 0 && v.len() as i64 == max {
            v.push(r);
            break;
        }
        let i = r.find(is_space).unwrap_or(r.len());
        v.push(&r[..i]);
        r = r[i..].trim_start_matches(is_space);
    }
    v
}
pub fn split_on<'a>(s: &'a str, sep: &str, max: i64) -> Vec<&'a str> {
    if max < 0 {
        s.split(sep).collect()
    } else {
        s.splitn(max as usize + 1, sep).collect()
    }
}
pub fn rsplit_on<'a>(s: &'a str, sep: &str, max: i64) -> Vec<&'a str> {
    if max < 0 {
        return s.split(sep).collect();
    }
    let mut v: Vec<&str> = s.rsplitn(max as usize + 1, sep).collect();
    v.reverse();
    v
}
pub fn splitlines(s: &str, keep: bool) -> Vec<&str> {
    let mut v = vec![];
    let mut st = 0;
    let b = s.as_bytes();
    let mut i = 0;
    while i < b.len() {
        if b[i] == b'\n' || b[i] == b'\r' {
            let e = i;
            if b[i] == b'\r' && b.get(i + 1) == Some(&b'\n') {
                i += 1;
            }
            v.push(&s[st..if keep { i + 1 } else { e }]);
            st = i + 1;
        }
        i += 1;
    }
    if st < b.len() {
        v.push(&s[st..]);
    }
    v
}
pub fn strip<'a>(s: &'a str, set: Option<&str>, l: bool, r: bool) -> &'a str {
    let f = |c: char| match set {
        None => is_space(c),
        Some(x) => x.contains(c),
    };
    let s = if l { s.trim_start_matches(f) } else { s };
    if r {
        s.trim_end_matches(f)
    } else {
        s
    }
}
pub fn capitalize(s: &str) -> String {
    let mut c = s.chars();
    match c.next() {
        Some(f) => f.to_uppercase().collect::<String>() + &c.as_str().to_lowercase(),
        None => String::new(),
    }
}
pub fn title(s: &str) -> String {
    let mut o = String::new();
    let mut prev = false;
    for c in s.chars() {
        if prev {
            o.extend(c.to_lowercase())
        } else {
            o.extend(c.to_uppercase())
        }
        prev = c.is_alphabetic();
    }
    o
}
pub fn swapcase(s: &str) -> String {
    s.chars()
        .flat_map(|c| if c.is_uppercase() { c.to_lowercase().collect::<Vec<_>>() } else { c.to_uppercase().collect() })
        .collect()
}
pub fn str_test(s: &str, name: &str) -> bool {
    let cased = |up: bool| {
        s.chars().any(|c| c.is_uppercase() || c.is_lowercase())
            && s.chars().all(|c| if up { !c.is_lowercase() } else { !c.is_uppercase() })
    };
    match name {
        "isupper" => cased(true),
        "islower" => cased(false),
        "isascii" => s.is_ascii(),
        _ if s.is_empty() => false,
        "isdigit" => s.chars().all(|c| c.is_ascii_digit() || (!c.is_ascii() && c.is_numeric() && !c.is_alphabetic() && !"½¼¾".contains(c))),
        "isdecimal" => s.chars().all(|c| c.is_ascii_digit()),
        "isnumeric" => s.chars().all(|c| c.is_numeric()),
        "isalpha" => s.chars().all(|c| c.is_alphabetic()),
        "isalnum" => s.chars().all(|c| c.is_alphanumeric()),
        "isspace" => s.chars().all(is_space),
        "isidentifier" => {
            !s.starts_with(|c: char| c.is_numeric()) && s.chars().all(|c| c.is_alphanumeric() || c == '_')
        }
        "istitle" => {
            let mut prev = false;
            let mut any = false;
            for c in s.chars() {
                if (c.is_uppercase() && prev) || (c.is_lowercase() && !prev) {
                    return false;
                }
                prev = c.is_alphabetic();
                any |= prev;
            }
            any
        }
        _ => false,
    }
}
pub fn justify(s: &str, w: i64, fill: char, mode: u8) -> String {
    let n = s.chars().count() as i64;
    if w <= n {
        return s.into();
    }
    let p = (w - n) as usize;
    let f = |k: usize| fill.to_string().repeat(k);
    match mode {
        b'l' => format!("{s}{}", f(p)),
        b'r' => format!("{}{s}", f(p)),
        _ => {
            let left = p / 2 + (p & w as usize & 1);
            format!("{}{s}{}", f(left), f(p - left))
        }
    }
}
pub fn zfill(s: &str, w: i64) -> String {
    let n = s.chars().count() as i64;
    if w <= n {
        return s.into();
    }
    let z = "0".repeat((w - n) as usize);
    match s.as_bytes().first() {
        Some(b'+' | b'-') => format!("{}{z}{}", &s[..1], &s[1..]),
        _ => z + s,
    }
}
pub fn expandtabs(s: &str, n: i64) -> String {
    let mut o = String::new();
    let mut col = 0i64;
    for c in s.chars() {
        match c {
            '\t' => {
                let k = if n > 0 { n - col % n } else { 0 };
                o.push_str(&" ".repeat(k as usize));
                col += k;
            }
            '\n' | '\r' => {
                o.push(c);
                col = 0
            }
            _ => {
                o.push(c);
                col += 1
            }
        }
    }
    o
}

/// Python's slice arithmetic: (start, step, count).
pub fn slice_ix(len: i64, a: Option<i64>, b: Option<i64>, step: i64) -> (i64, i64, i64) {
    let lo = if step < 0 { -1 } else { 0 };
    let hi = if step < 0 { len - 1 } else { len };
    let norm = |x: i64| (if x < 0 { x.saturating_add(len) } else { x }).clamp(lo, hi);
    let s = a.map_or(if step < 0 { hi } else { lo }, norm);
    let e = b.map_or(if step < 0 { lo } else { hi }, norm);
    let n = if step > 0 {
        if e > s { (e - s - 1) / step + 1 } else { 0 }
    } else if s > e {
        (s - e - 1) / step.checked_neg().unwrap_or(i64::MAX) + 1
    } else {
        0
    };
    (s, step, n)
}
pub fn byte_at(s: &str, i: usize) -> usize {
    if s.is_ascii() {
        i.min(s.len())
    } else {
        s.char_indices().nth(i).map_or(s.len(), |(b, _)| b)
    }
}

/// `x * y` as the nearest float and what is left over.
pub fn two_mul(x: f64, y: f64) -> (f64, f64) {
    let p = x * y;
    (p, x.mul_add(y, -p))
}
/// The square root of a sum of squares, right to the last digit.
pub fn norm(v: &[f64]) -> f64 {
    let m = v.iter().fold(0.0f64, |m, x| m.max(x.abs()));
    if v.iter().any(|x| x.is_infinite()) {
        return f64::INFINITY;
    }
    if m == 0.0 || v.iter().any(|x| x.is_nan()) {
        return if m == 0.0 && !v.iter().any(|x| x.is_nan()) { 0.0 } else { f64::NAN };
    }
    if v.len() == 1 {
        return m;
    }
    // Scale by a power of two, which loses nothing.
    let e = libm::frexp(m).1;
    let mut parts = Vec::with_capacity(2 * v.len() + 2);
    for x in v {
        let (a, b) = two_mul(libm::ldexp(*x, -e), libm::ldexp(*x, -e));
        parts.extend([a, b]);
    }
    let h = crate::stdlib::fsum(&parts).sqrt();
    let (a, b) = two_mul(h, h);
    parts.extend([-a, -b]);
    libm::ldexp(h + crate::stdlib::fsum(&parts) / (2.0 * h), e)
}

/// Mersenne Twister, so `random.seed(n)` gives CPython's sequence.
#[derive(Clone)]
pub struct Mt {
    s: [u32; 624],
    i: usize,
}
impl Mt {
    pub fn new(seed: i64) -> Mt {
        Mt::keyed(&BigInt::from(seed))
    }
    pub fn keyed(seed: &BigInt) -> Mt {
        let key = match seed.magnitude().to_u32_digits() {
            k if k.is_empty() => vec![0],
            k => k,
        };
        let mut m = Mt { s: [0; 624], i: 624 };
        m.s[0] = 19650218;
        for i in 1..624 {
            m.s[i] = 1812433253u32.wrapping_mul(m.s[i - 1] ^ (m.s[i - 1] >> 30)).wrapping_add(i as u32);
        }
        let (mut i, mut j) = (1, 0);
        for _ in 0..624.max(key.len()) {
            m.s[i] = (m.s[i] ^ (m.s[i - 1] ^ (m.s[i - 1] >> 30)).wrapping_mul(1664525))
                .wrapping_add(key[j])
                .wrapping_add(j as u32);
            i += 1;
            j += 1;
            if i >= 624 {
                m.s[0] = m.s[623];
                i = 1;
            }
            if j >= key.len() {
                j = 0;
            }
        }
        for _ in 0..623 {
            m.s[i] = (m.s[i] ^ (m.s[i - 1] ^ (m.s[i - 1] >> 30)).wrapping_mul(1566083941)).wrapping_sub(i as u32);
            i += 1;
            if i >= 624 {
                m.s[0] = m.s[623];
                i = 1;
            }
        }
        m.s[0] = 0x8000_0000;
        m
    }
    pub fn u32(&mut self) -> u32 {
        if self.i >= 624 {
            for k in 0..624 {
                let y = (self.s[k] & 0x8000_0000) | (self.s[(k + 1) % 624] & 0x7fff_ffff);
                self.s[k] = self.s[(k + 397) % 624] ^ (y >> 1) ^ if y & 1 != 0 { 0x9908_b0df } else { 0 };
            }
            self.i = 0;
        }
        let mut y = self.s[self.i];
        self.i += 1;
        y ^= y >> 11;
        y ^= (y << 7) & 0x9d2c_5680;
        y ^= (y << 15) & 0xefc6_0000;
        y ^ (y >> 18)
    }
    pub fn random(&mut self) -> f64 {
        let a = (self.u32() >> 5) as f64;
        let b = (self.u32() >> 6) as f64;
        (a * 67108864.0 + b) / 9007199254740992.0
    }
    pub fn bits(&mut self, k: i64) -> u64 {
        if k <= 0 {
            return 0;
        }
        if k <= 32 {
            return (self.u32() >> (32 - k)) as u64;
        }
        let lo = self.u32() as u64;
        let hi = (self.u32() >> (64 - k.min(64))) as u64;
        lo | hi << 32
    }
}
