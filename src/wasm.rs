//! The WebAssembly build: one function that takes a JSON request and gives a JSON answer.
use crate::mem;
use std::sync::atomic::{AtomicU64, Ordering::Relaxed};

#[global_allocator]
static A: mem::Counting = mem::Counting;

#[link(wasm_import_module = "env")]
extern "C" {
    /// Milliseconds since some fixed moment, and since 1970.
    fn now() -> f64;
    fn wall() -> f64;
}
pub fn clock(w: bool) -> f64 {
    (if w { unsafe { wall() } } else { unsafe { now() } }) / 1e3
}
/// When to stop, as the bits of a float; 0 is never.
static UNTIL: AtomicU64 = AtomicU64::new(0);
pub fn deadline(secs: f64) {
    UNTIL.store((clock(false) + secs).to_bits(), Relaxed)
}
pub fn no_deadline() {
    UNTIL.store(0, Relaxed)
}
/// There are no threads here, so the engine looks at the clock itself now and then.
pub fn look() {
    let u = UNTIL.load(Relaxed);
    if u != 0 && clock(false) > f64::from_bits(u) {
        mem::STOP.store(mem::TIME, Relaxed)
    }
}

static mut BUF: Vec<u8> = vec![];

/// Room for a request of `n` bytes.
#[no_mangle]
#[allow(static_mut_refs)]
pub extern "C" fn tw_in(n: usize) -> *mut u8 {
    unsafe {
        BUF = vec![0; n];
        BUF.as_mut_ptr()
    }
}
/// Answer the request; the result is the length of the answer.
#[no_mangle]
#[allow(static_mut_refs)]
pub extern "C" fn tw_call() -> usize {
    unsafe {
        let q = String::from_utf8_lossy(&BUF).into_owned();
        mem::reuse();
        mem::limit(512 << 20, None);
        BUF = crate::api::handle(&q).into_bytes();
        BUF.len()
    }
}
#[no_mangle]
#[allow(static_mut_refs)]
pub extern "C" fn tw_out() -> *const u8 {
    unsafe { BUF.as_ptr() }
}
