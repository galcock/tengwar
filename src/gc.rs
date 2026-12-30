//! Memory: a non-moving mark-and-sweep collector that finds roots by scanning the stack.
//! Compiled code allocates by bumping a pointer through runs of free cells.
use crate::ir::*;

pub type P = *mut u8;
const BLK: usize = 1 << 16;
const SPACE: usize = 1 << 37;
pub const NC: usize = 46;
const BIG: [usize; 13] = [640, 768, 1024, 1280, 1536, 2048, 2560, 3072, 4096, 5440, 8192, 10880, 16384];
pub const MAX_SMALL: usize = 16384;
/// Type id of storage that holds no pointers the collector must follow by itself.
pub const T_RAW: u32 = u32::MAX;

#[derive(Clone, Copy, PartialEq)]
enum K {
    Free = 0,
    Small = 1,
    Large = 2,
    Cont = 3,
}
#[repr(C)]
struct Blk {
    size: u32,
    /// Cells, or blocks of a large object.
    n: u32,
    /// Next cell to look at; start block of a large object.
    pos: u32,
    live: u32,
    mark: [u64; 64],
}
#[repr(C)]
#[derive(Clone, Copy)]
pub struct Run {
    pub cur: usize,
    pub end: usize,
}
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Scan {
    Leaf,
    Words,
    List(bool),
    Dict(bool, bool),
    Str,
}
#[repr(C)]
pub struct Str {
    pub h: u64,
    /// bytes
    pub len: i64,
    pub hash: i64,
    /// characters
    pub count: i64,
    pub ptr: *const u8,
    /// Shared storage this text lives in, when not stored right here.
    pub buf: P,
}
#[repr(C)]
pub struct List {
    pub h: u64,
    pub data: *mut i64,
    pub len: i64,
    pub cap: i64,
    pub base: P,
    pub max: i64,
}
#[repr(C)]
#[derive(Clone, Copy)]
pub struct Ent {
    pub hash: i64,
    pub key: i64,
    pub val: i64,
}
#[repr(C)]
pub struct Dict {
    pub h: u64,
    pub ents: *mut Ent,
    pub used: i64,
    pub len: i64,
    pub index: *mut u32,
    pub mask: i64,
    pub factory: P,
    pub label: P,
    pub cap: i64,
    /// No live entry comes before this one.
    pub first: i64,
}
#[repr(C)]
pub struct Ctx {
    /// `try` blocks being run right now.
    pub tries: i64,
    /// Work being done ahead of time that Python would do later; anything visible ends the run.
    pub lazy: i64,
    /// Exception in flight.
    pub exc: P,
    pub run: [Run; NC],
    pub chars: [P; 128],
    pub globals: Vec<i64>,
    pub types: Vec<RtTy>,
    pub scan: Vec<Scan>,
    pub classes: Vec<ClassRt>,
    pub fns: Vec<*const u8>,
    pub stack: usize,
    pub nogc: u32,
    pub limit: usize,
    base: usize,
    top: usize,
    kind: *mut K,
    blk: *mut Blk,
    lists: Vec<Vec<u32>>,
    at: [usize; NC],
    free: Vec<u32>,
    nfree: usize,
    since: usize,
    threshold: usize,
    /// Collect at least this rarely.
    floor: usize,
    /// Overwrite what was freed, to expose mistakes.
    poison: bool,
    work: Vec<usize>,
    pub collections: usize,
}
pub static mut CTX: *mut Ctx = std::ptr::null_mut();

extern "C" {
    pub fn tw_enter(f: extern "C" fn()) -> i32;
    pub fn tw_exit(code: i32) -> !;
    fn tw_stack(f: unsafe extern "C" fn(*const u8));
}
/// Exit codes for `tw_exit`.
pub const EX_DEOPT: i32 = 1;
pub const EX_OOM: i32 = 3;
pub const EX_DONE: i32 = 4;
/// Told to stop, usually because time is up.
pub const EX_HALT: i32 = 5;

#[inline(always)]
pub fn cx() -> &'static mut Ctx {
    unsafe { &mut *CTX }
}

/// Size class and cell size.
pub fn class_of(size: usize) -> (usize, usize) {
    if size <= 512 {
        let c = size.div_ceil(16).max(1);
        (c, c * 16)
    } else {
        let i = BIG.iter().position(|b| *b >= size).unwrap();
        (33 + i, BIG[i])
    }
}
unsafe fn reserve(n: usize) -> *mut u8 {
    let p = libc::mmap(
        std::ptr::null_mut(),
        n,
        libc::PROT_READ | libc::PROT_WRITE,
        libc::MAP_PRIVATE | libc::MAP_ANON | libc::MAP_NORESERVE,
        -1,
        0,
    );
    if p == libc::MAP_FAILED {
        eprintln!("tengwar: cannot reserve memory");
        std::process::exit(70);
    }
    p as *mut u8
}

pub fn init(limit: usize) {
    let stress = std::env::var_os("TENGWAR_GC_STRESS").is_some();
    let floor = if stress { 64 << 10 } else { 48 << 20 };
    unsafe {
        let n = SPACE / BLK;
        let raw = reserve(SPACE + BLK) as usize;
        let c = Ctx {
            tries: 0,
            lazy: 0,
            exc: std::ptr::null_mut(),
            run: [Run { cur: 1, end: 0 }; NC],
            chars: [std::ptr::null_mut(); 128],
            globals: vec![],
            types: vec![],
            scan: vec![],
            classes: vec![],
            fns: vec![],
            stack: 0,
            nogc: 0,
            limit,
            base: raw.div_ceil(BLK) * BLK,
            top: 0,
            kind: reserve(n) as *mut K,
            blk: reserve(n * std::mem::size_of::<Blk>()) as *mut Blk,
            lists: vec![vec![]; NC],
            at: [0; NC],
            free: vec![],
            nfree: 0,
            since: 0,
            threshold: floor,
            floor,
            poison: stress,
            work: vec![],
            collections: 0,
        };
        CTX = Box::into_raw(Box::new(c));
        for i in 0..128u8 {
            (*CTX).chars[i as usize] = perm_str(&(i as char).to_string());
        }
    }
}
/// Text that lives as long as the program.
pub fn perm_str(s: &str) -> P {
    let n = 40 + s.len().max(8);
    unsafe {
        let v: Vec<u128> = vec![0; n.div_ceil(16)];
        let p = Box::leak(v.into_boxed_slice()).as_mut_ptr() as P;
        put_str(p, s);
        crate::rt::str_hash(p);
        p
    }
}
pub unsafe fn put_str(p: P, s: &str) {
    let o = p as *mut Str;
    (*o).h = T_STR as u64;
    (*o).len = s.len() as i64;
    (*o).hash = 0;
    (*o).count = if s.is_ascii() { s.len() } else { s.chars().count() } as i64;
    (*o).ptr = p.add(40);
    std::ptr::copy_nonoverlapping(s.as_ptr(), p.add(40), s.len());
}

impl Ctx {
    #[inline(always)]
    fn b(&self, i: usize) -> &'static mut Blk {
        unsafe { &mut *self.blk.add(i) }
    }
    #[inline(always)]
    fn k(&self, i: usize) -> K {
        unsafe { *self.kind.add(i) }
    }
    fn set_k(&mut self, i: usize, k: K) {
        unsafe { *self.kind.add(i) = k }
    }
    #[inline(always)]
    pub fn alloc(&mut self, size: usize, tid: u32) -> P {
        if size > MAX_SMALL {
            return self.large(size, tid);
        }
        let (c, sz) = class_of(size);
        let r = &mut self.run[c];
        let p = r.cur;
        if p + sz > r.end {
            return self.slow(c, sz, tid);
        }
        r.cur = p + sz;
        unsafe { *(p as *mut u64) = tid as u64 };
        p as P
    }
    #[cold]
    #[inline(never)]
    pub fn slow(&mut self, c: usize, sz: usize, tid: u32) -> P {
        self.refill(c, sz);
        let p = self.run[c].cur;
        self.run[c].cur = p + sz;
        unsafe { *(p as *mut u64) = tid as u64 };
        p as P
    }
    fn refill(&mut self, c: usize, sz: usize) {
        let mut tried = false;
        loop {
            while let Some(&bi) = self.lists[c].get(self.at[c]) {
                let b = self.b(bi as usize);
                let mut i = b.pos;
                if b.live != 0 {
                    while i < b.n && b.mark[i as usize / 64] >> (i % 64) & 1 == 1 {
                        i += 1;
                    }
                }
                if i >= b.n {
                    self.at[c] += 1;
                    continue;
                }
                let mut e = i + 1;
                if b.live == 0 {
                    e = b.n;
                } else {
                    while e < b.n && b.mark[e as usize / 64] >> (e % 64) & 1 == 0 {
                        e += 1;
                    }
                }
                b.pos = e;
                let p = self.base + bi as usize * BLK;
                self.run[c] = Run { cur: p + i as usize * sz, end: p + e as usize * sz };
                self.since += (e - i) as usize * sz;
                return;
            }
            if !tried && self.since > self.threshold && self.nogc == 0 {
                tried = true;
                self.collect();
                continue;
            }
            let bi = self.block();
            self.set_k(bi, K::Small);
            *self.b(bi) = Blk { size: sz as u32, n: (BLK / sz) as u32, pos: 0, live: 0, mark: [0; 64] };
            self.lists[c].push(bi as u32);
        }
    }
    fn block(&mut self) -> usize {
        while let Some(i) = self.free.pop() {
            if self.k(i as usize) == K::Free {
                self.nfree -= 1;
                return i as usize;
            }
        }
        self.extend(1)
    }
    fn extend(&mut self, n: usize) -> usize {
        let i = self.top;
        if (self.top + n - self.nfree) * BLK > self.limit || self.top + n > SPACE / BLK {
            unsafe { tw_exit(EX_OOM) }
        }
        self.top += n;
        i
    }
    fn large(&mut self, size: usize, tid: u32) -> P {
        let n = size.div_ceil(BLK);
        if self.since + size > self.threshold && self.nogc == 0 {
            self.collect();
        }
        self.since += n * BLK;
        let mut at = None;
        if self.nfree >= n {
            let mut run = 0;
            for i in 0..self.top {
                run = if self.k(i) == K::Free { run + 1 } else { 0 };
                if run == n {
                    at = Some(i + 1 - n);
                    break;
                }
            }
        }
        let s = match at {
            Some(s) => {
                self.nfree -= n;
                s
            }
            None => self.extend(n),
        };
        self.set_k(s, K::Large);
        *self.b(s) = Blk { size: 0, n: n as u32, pos: s as u32, live: 0, mark: [0; 64] };
        for i in s + 1..s + n {
            self.set_k(i, K::Cont);
            self.b(i).pos = s as u32;
        }
        let p = (self.base + s * BLK) as P;
        unsafe { *(p as *mut u64) = tid as u64 };
        p
    }
    fn free_blocks(&mut self, s: usize, n: usize) {
        for i in s..s + n {
            self.set_k(i, K::Free);
            self.free.push(i as u32);
        }
        self.nfree += n;
    }
    /// Give back storage nobody else can reach.
    pub fn release(&mut self, p: P) {
        let o = (p as usize).wrapping_sub(self.base);
        if o < self.top * BLK && self.k(o / BLK) == K::Large {
            let s = o / BLK;
            let n = self.b(s).n as usize;
            self.since = self.since.saturating_sub(n * BLK);
            self.free_blocks(s, n);
        }
    }
    /// Make a large object bigger where it is, if what follows is free.
    pub fn grow(&mut self, p: P, size: usize) -> bool {
        let o = (p as usize).wrapping_sub(self.base);
        if o >= self.top * BLK || self.k(o / BLK) != K::Large {
            return false;
        }
        let s = o / BLK;
        let old = self.b(s).n as usize;
        let n = size.div_ceil(BLK);
        for i in s + old..s + n {
            if i < self.top && self.k(i) != K::Free {
                return false;
            }
        }
        if s + n > self.top {
            let more = s + n - self.top;
            self.nfree -= self.top - (s + old);
            self.extend(more);
        } else {
            self.nfree -= n - old;
        }
        for i in s + old..s + n {
            self.set_k(i, K::Cont);
            self.b(i).pos = s as u32;
        }
        self.b(s).n = n as u32;
        self.since += (n - old) * BLK;
        true
    }

    fn wipe(&mut self) {
        for i in 0..self.top {
            let p = (self.base + i * BLK) as P;
            let k = self.k(i);
            let b = self.b(i);
            match k {
                K::Small => {
                    for j in 0..b.n as usize {
                        if b.mark[j / 64] >> (j % 64) & 1 == 0 {
                            unsafe { p.add(j * b.size as usize).write_bytes(0xA5, b.size as usize) };
                        }
                    }
                }
                K::Large if b.live == 0 => unsafe { p.write_bytes(0xA5, b.n as usize * BLK) },
                _ => {}
            }
        }
    }

    // -------------------------------------------------------- collection

    pub fn collect(&mut self) {
        self.collections += 1;
        for c in 0..NC {
            self.run[c] = Run { cur: 1, end: 0 };
            self.at[c] = 0;
        }
        for i in 0..self.top {
            if matches!(self.k(i), K::Small | K::Large) {
                let b = self.b(i);
                b.live = 0;
                let w = if b.size == 0 { 1 } else { (b.n as usize).div_ceil(64) };
                b.mark[..w].fill(0);
            }
        }
        unsafe { tw_stack(scan_stack) };
        for i in 0..self.globals.len() {
            self.mark(self.globals[i] as usize);
        }
        self.mark(self.exc as usize);
        self.drain();
        if self.poison {
            self.wipe();
        }
        // Sweep: whole blocks go back at once, the rest is reused lazily.
        let mut live = 0;
        for c in 0..NC {
            let mut v = std::mem::take(&mut self.lists[c]);
            v.retain(|&i| {
                let b = self.b(i as usize);
                b.pos = 0;
                live += b.live as usize * b.size as usize;
                if b.live == 0 {
                    self.free_blocks(i as usize, 1);
                }
                b.live != 0
            });
            self.lists[c] = v;
        }
        let mut i = 0;
        while i < self.top {
            if self.k(i) == K::Large {
                let n = self.b(i).n as usize;
                if self.b(i).live == 0 {
                    self.free_blocks(i, n);
                } else {
                    live += n * BLK;
                }
                i += n;
            } else {
                i += 1;
            }
        }
        self.since = 0;
        self.threshold = live.max(self.floor);
    }
    #[inline]
    fn mark(&mut self, w: usize) {
        let o = w.wrapping_sub(self.base);
        if o >= self.top * BLK {
            return;
        }
        let mut i = o / BLK;
        let (start, bit) = match self.k(i) {
            K::Free => return,
            K::Small => {
                let b = self.b(i);
                let c = (o % BLK) as u32 / b.size;
                if c >= b.n {
                    return;
                }
                (i * BLK + (c * b.size) as usize, c)
            }
            K::Large => (i * BLK, 0),
            K::Cont => {
                i = self.b(i).pos as usize;
                (i * BLK, 0)
            }
        };
        let b = self.b(i);
        let m = &mut b.mark[bit as usize / 64];
        if *m >> (bit % 64) & 1 == 0 {
            *m |= 1 << (bit % 64);
            b.live += 1;
            self.work.push(self.base + start);
        }
    }
    fn drain(&mut self) {
        while let Some(p) = self.work.pop() {
            unsafe {
                let tid = *(p as *const u32);
                let sc = if tid == T_RAW { Scan::Leaf } else { self.scan.get(tid as usize).copied().unwrap_or(Scan::Words) };
                match sc {
                    Scan::Leaf => {}
                    Scan::Str => self.mark((*(p as *const Str)).buf as usize * (*(p as *const Str)).shared() as usize),
                    Scan::Words => {
                        let i = (p - self.base) / BLK;
                        let b = self.b(i);
                        let n = if b.size == 0 { b.n as usize * BLK } else { b.size as usize } / 8;
                        for j in 1..n {
                            self.mark(*(p as *const usize).add(j));
                        }
                    }
                    Scan::List(ptrs) => {
                        let l = &*(p as *const List);
                        self.mark(l.base as usize);
                        if ptrs {
                            for j in 0..l.len as usize {
                                self.mark(*l.data.add(j) as usize);
                            }
                        }
                    }
                    Scan::Dict(k, v) => {
                        let d = &*(p as *const Dict);
                        self.mark(d.ents as usize);
                        self.mark(d.index as usize);
                        self.mark(d.factory as usize);
                        self.mark(d.label as usize);
                        if k || v {
                            for j in 0..d.used as usize {
                                let e = &*d.ents.add(j);
                                if k {
                                    self.mark(e.key as usize);
                                }
                                if v {
                                    self.mark(e.val as usize);
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    /// Pointer-bearing parts of every type.
    pub fn set_types(&mut self, types: Vec<RtTy>, classes: Vec<ClassRt>) {
        let ptr = |t: u32| !matches!(types[t as usize], RtTy::Int | RtTy::Float | RtTy::Num | RtTy::Bool | RtTy::NoneT);
        self.scan = types
            .iter()
            .map(|t| match t {
                RtTy::Int | RtTy::Float | RtTy::Num | RtTy::Bool | RtTy::NoneT => Scan::Leaf,
                RtTy::Nil | RtTy::Dyn | RtTy::Fn | RtTy::File => Scan::Words,
                RtTy::Str => Scan::Str,
                RtTy::List(e, _) => Scan::List(ptr(*e)),
                RtTy::Dict(k, v) => Scan::Dict(ptr(*k), ptr(*v)),
                RtTy::Set(k, _) => Scan::Dict(ptr(*k), false),
                RtTy::Tuple(v) => if v.iter().any(|t| ptr(*t)) { Scan::Words } else { Scan::Leaf },
                RtTy::Class(c) => {
                    if classes[*c as usize].fields.iter().any(|f| ptr(f.1)) { Scan::Words } else { Scan::Leaf }
                }
            })
            .collect();
        self.types = types;
        self.classes = classes;
    }
}
unsafe extern "C" fn scan_stack(lo: *const u8) {
    let c = cx();
    let mut p = lo as usize & !7;
    while p < c.stack {
        c.mark(*(p as *const usize));
        p += 8;
    }
}
impl Str {
    #[inline(always)]
    pub fn shared(&self) -> bool {
        self.h >> 32 & 1 == 1
    }
}
