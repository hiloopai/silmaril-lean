//! The wasm32 checker ABI: the only unsafe code in wiki-checker.
//!
//! Exports (besides `memory`):
//! - `wiki_alloc(len) -> ptr`: `len` bytes for the host to write a request into; 0 on failure.
//! - `wiki_free(ptr, len)`: free a buffer from `wiki_alloc`, `wiki_check` or `wiki_panic`.
//! - `wiki_check(ptr, len) -> (out_ptr << 32) | out_len`: the checkResponseV1 for the request
//!   at `ptr`; 0 if `ptr`/`len` are invalid. A kernel rejection traps (panics abort in wasm).
//! - `wiki_panic() -> (out_ptr << 32) | out_len`: after `wiki_check` trapped, the rejected
//!   response the kernel's panic produced, or 0 if the trap was not a kernel rejection.
#![allow(unsafe_code)]

use std::alloc::{Layout, alloc, dealloc};

/// The layout of every buffer crossing the ABI: `len` bytes, byte-aligned.
fn layout(len: i32) -> Option<Layout> {
    let len = usize::try_from(len).ok().filter(|len| *len > 0)?;
    Layout::from_size_align(len, 1).ok()
}

/// Hand `bytes` to the host, which frees them with `wiki_free(ptr, len)`.
fn pack(bytes: Vec<u8>) -> i64 {
    let bytes = bytes.into_boxed_slice();
    let len = bytes.len() as u64;
    if len == 0 {
        return 0;
    }
    // Leaked on purpose: ownership passes to the host. A boxed slice of `len` bytes has
    // exactly `layout(len)`, so `wiki_free` can release it.
    let ptr = Box::into_raw(bytes) as *mut u8 as usize as u64;
    ((ptr << 32) | len) as i64
}

#[unsafe(no_mangle)]
pub extern "C" fn wiki_alloc(len: i32) -> i32 {
    let Some(layout) = layout(len) else {
        return 0;
    };
    // SAFETY: `layout` has a non-zero size. A null result (out of memory) becomes 0.
    let ptr = unsafe { alloc(layout) };
    ptr as usize as i32
}

/// # Safety
///
/// `(ptr, len)` must come from `wiki_alloc(len)`, `wiki_check` or `wiki_panic`, and not have
/// been freed.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn wiki_free(ptr: i32, len: i32) {
    let Some(layout) = layout(len) else {
        return;
    };
    if ptr == 0 {
        return;
    }
    // SAFETY: by the caller's contract the buffer was allocated with exactly this layout.
    unsafe { dealloc(ptr as u32 as usize as *mut u8, layout) }
}

/// # Safety
///
/// `[ptr, ptr + len)` must be a live `wiki_alloc` buffer holding the request bytes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn wiki_check(ptr: i32, len: i32) -> i64 {
    let (Some(_), true) = (layout(len), ptr != 0) else {
        return 0;
    };
    // SAFETY: by the caller's contract the range is one live, initialized allocation.
    let request =
        unsafe { std::slice::from_raw_parts(ptr as u32 as usize as *const u8, len as usize) };
    pack(crate::check(request))
}

#[unsafe(no_mangle)]
pub extern "C" fn wiki_panic() -> i64 {
    crate::kernel::take_panic_response().map_or(0, pack)
}
