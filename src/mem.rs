//! Counts memory so a program can be stopped before it takes the machine down.
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use std::sync::atomic::{AtomicBool, AtomicU8, AtomicUsize, Ordering::Relaxed};

pub struct Counting;
static USED: AtomicUsize = AtomicUsize::new(0);
static LIMIT: AtomicUsize = AtomicUsize::new(usize::MAX);
/// Why the program has to stop: 0 go on, 1 out of time, 2 out of memory.
pub static STOP: AtomicU8 = AtomicU8::new(0);
pub const TIME: u8 = 1;
pub const MEMORY: u8 = 2;
/// Called when one request alone is over the limit; it must not return.
static mut LAST: Option<fn(u8) -> !> = None;

/// Allow `n` more bytes than are in use now.
pub fn limit(n: usize, last: Option<fn(u8) -> !>) {
    LIMIT.store(USED.load(Relaxed).saturating_add(n), Relaxed);
    unsafe { LAST = last };
}
/// Is there room for this much more?
pub fn fits(n: usize) -> bool {
    USED.load(Relaxed).saturating_add(n) <= LIMIT.load(Relaxed)
}
pub fn last_words(why: u8) {
    if let Some(f) = unsafe { LAST } {
        f(why)
    }
}
#[inline]
fn add(n: usize) {
    let u = USED.fetch_add(n, Relaxed) + n;
    if u > LIMIT.load(Relaxed) {
        STOP.store(MEMORY, Relaxed);
        if n > 1 << 26 {
            last_words(MEMORY);
        }
    }
}

// Small blocks are cut from large ones and kept for reuse instead of being given back, which
// makes a program that creates many small objects a good deal faster.
const SMALL: usize = 256;
const CHUNK: usize = 1 << 16;
struct Pool {
    free: [Cell<*mut u8>; SMALL / 16 + 1],
    at: Cell<*mut u8>,
    left: Cell<usize>,
}
thread_local! {
    static POOL: Pool = const { Pool { free: [const { Cell::new(std::ptr::null_mut()) }; SMALL / 16 + 1], at: Cell::new(std::ptr::null_mut()), left: Cell::new(0) } };
}
static POOLED: AtomicBool = AtomicBool::new(false);
/// From here on, reuse small blocks. For a process that runs one program and ends: what a
/// thread keeps is lost when the thread ends.
pub fn reuse() {
    POOLED.store(true, Relaxed);
}
/// The size to really ask for. It never depends on whether blocks are reused, so that a
/// block from before `reuse` can join the pool.
#[inline(always)]
fn whole(l: Layout) -> Layout {
    if l.size() <= SMALL && l.align() <= 16 {
        // SAFETY: at most 256 bytes, aligned to 16
        unsafe { Layout::from_size_align_unchecked((l.size() + 15) & !15, 16) }
    } else {
        l
    }
}
#[inline(always)]
fn pooled(l: Layout) -> bool {
    l.size() <= SMALL && l.align() <= 16 && POOLED.load(Relaxed)
}
impl Pool {
    #[inline(always)]
    unsafe fn take(&self, size: usize) -> *mut u8 {
        let f = &self.free[size / 16];
        let p = f.get();
        if p.is_null() {
            return self.cut(size);
        }
        f.set(*(p as *mut *mut u8));
        p
    }
    #[inline(never)]
    unsafe fn cut(&self, size: usize) -> *mut u8 {
        if self.left.get() < size {
            add(CHUNK);
            let p = System.alloc(Layout::from_size_align_unchecked(CHUNK, 16));
            if p.is_null() {
                return p;
            }
            self.at.set(p);
            self.left.set(CHUNK);
        }
        let p = self.at.get();
        self.at.set(p.add(size));
        self.left.set(self.left.get() - size);
        p
    }
    #[inline(always)]
    unsafe fn give(&self, p: *mut u8, size: usize) {
        let f = &self.free[size / 16];
        *(p as *mut *mut u8) = f.get();
        f.set(p);
    }
}

unsafe impl GlobalAlloc for Counting {
    #[inline]
    unsafe fn alloc(&self, l: Layout) -> *mut u8 {
        let w = whole(l);
        if pooled(l) {
            return POOL.with(|p| p.take(w.size()));
        }
        add(w.size());
        System.alloc(w)
    }
    #[inline]
    unsafe fn alloc_zeroed(&self, l: Layout) -> *mut u8 {
        let w = whole(l);
        if pooled(l) {
            let p = POOL.with(|p| p.take(w.size()));
            if !p.is_null() {
                p.write_bytes(0, w.size());
            }
            return p;
        }
        add(w.size());
        System.alloc_zeroed(w)
    }
    #[inline]
    unsafe fn dealloc(&self, p: *mut u8, l: Layout) {
        let w = whole(l);
        if pooled(l) {
            return POOL.with(|q| q.give(p, w.size()));
        }
        USED.fetch_sub(w.size(), Relaxed);
        System.dealloc(p, w)
    }
    #[inline]
    unsafe fn realloc(&self, p: *mut u8, l: Layout, n: usize) -> *mut u8 {
        let small = |n: usize| n <= SMALL && l.align() <= 16;
        if small(l.size()) || small(n) {
            // Into, out of or between small blocks
            let m = Layout::from_size_align_unchecked(n, l.align());
            if small(l.size()) && small(n) && whole(l).size() == whole(m).size() {
                return p;
            }
            let q = self.alloc(m);
            if !q.is_null() {
                std::ptr::copy_nonoverlapping(p, q, n.min(l.size()));
                self.dealloc(p, l);
            }
            return q;
        }
        if n > l.size() {
            add(n - l.size());
        } else {
            USED.fetch_sub(l.size() - n, Relaxed);
        }
        System.realloc(p, l, n)
    }
}
