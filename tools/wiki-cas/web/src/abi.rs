//! The wasm32 ABI of wiki-web: the only unsafe code in the crate. No imports, no wasm-bindgen.
//!
//! Exports (besides `memory`); results are `(out_ptr << 32) | out_len` of UTF-8 JSON that the
//! page frees with `web_free`, or 0 if an input `(ptr, len)` is invalid. Inputs stay the page's.
//! - `web_alloc(len) -> ptr`: `len` bytes for the page to write into; 0 on failure.
//! - `web_free(ptr, len)`: free a `web_alloc` buffer or a result.
//! - `web_verify(ptr, len)`: the report for the bundle at `ptr` (see the crate docs). The
//!   instance keeps the verified blocks for `web_compare`, replacing any earlier bundle.
//! - `web_compare(index, via_panic, ptr, len)`: the comparison of the checkResponseV1 at `ptr`
//!   (read through the checker's `wiki_panic` after a trap if `via_panic` is non-zero) with
//!   request `index` of the last `web_verify`.
//! - `web_block(ptr, len)`: authenticate one fetched block, framed as `u32le cid length ‖ cid
//!   (UTF-8) ‖ block bytes`, and list its links only if it authenticates ([`crate::block_links`]).
#![allow(unsafe_code)]

use std::alloc::{Layout, alloc, dealloc};
use std::cell::RefCell;

use serde_json::{Value as Json, json};

thread_local! {
    static SESSION: RefCell<Option<crate::Session>> = const { RefCell::new(None) };
}

/// The layout of every buffer crossing the ABI: `len` bytes, byte-aligned.
fn layout(len: i32) -> Option<Layout> {
    let len = usize::try_from(len).ok().filter(|len| *len > 0)?;
    Layout::from_size_align(len, 1).ok()
}

/// Hand `json` to the page, which frees it with `web_free(ptr, len)`.
fn pack(json: &Json) -> i64 {
    let bytes = serde_json::to_vec(json)
        .unwrap_or_else(|_| br#"{"error":"unencodable report"}"#.to_vec())
        .into_boxed_slice();
    let len = bytes.len() as u64;
    // Leaked on purpose: ownership passes to the page. A boxed slice of `len` bytes has exactly
    // `layout(len)`, so `web_free` can release it.
    let ptr = Box::into_raw(bytes) as *mut u8 as usize as u64;
    ((ptr << 32) | len) as i64
}

/// # Safety
///
/// If `ptr` is non-zero and `len` positive, `[ptr, ptr + len)` must be one live, initialized
/// `web_alloc` buffer that outlives `'a`.
unsafe fn input<'a>(ptr: i32, len: i32) -> Option<&'a [u8]> {
    layout(len)?;
    if ptr == 0 {
        return None;
    }
    // SAFETY: by the caller's contract the range is one live, initialized allocation.
    Some(unsafe { std::slice::from_raw_parts(ptr as u32 as usize as *const u8, len as usize) })
}

#[unsafe(no_mangle)]
pub extern "C" fn web_alloc(len: i32) -> i32 {
    let Some(layout) = layout(len) else {
        return 0;
    };
    // SAFETY: `layout` has a non-zero size. A null result (out of memory) becomes 0.
    let ptr = unsafe { alloc(layout) };
    ptr as usize as i32
}

/// # Safety
///
/// `(ptr, len)` must come from `web_alloc(len)` or be a result, and not have been freed.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn web_free(ptr: i32, len: i32) {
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
/// `[ptr, ptr + len)` must be a live `web_alloc` buffer holding the bundle.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn web_verify(ptr: i32, len: i32) -> i64 {
    // SAFETY: forwarded from the caller.
    let Some(bundle) = (unsafe { input(ptr, len) }) else {
        return 0;
    };
    let (session, report) = crate::Session::verify(bundle);
    SESSION.with(|slot| *slot.borrow_mut() = session);
    pack(&report)
}

/// # Safety
///
/// `[ptr, ptr + len)` must be a live `web_alloc` buffer holding the response.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn web_compare(index: i32, via_panic: i32, ptr: i32, len: i32) -> i64 {
    // SAFETY: forwarded from the caller.
    let Some(response) = (unsafe { input(ptr, len) }) else {
        return 0;
    };
    let compared = SESSION.with(|slot| {
        let slot = slot.borrow();
        match (slot.as_ref(), usize::try_from(index)) {
            (Some(session), Ok(index)) => session.compare(index, via_panic != 0, response),
            (None, _) => json!({"index": index, "agrees": false,
                "error": {"kind": "session", "display": "web_verify has not run"}}),
            (_, Err(_)) => json!({"index": index, "agrees": false,
                "error": {"kind": "index", "display": "a negative index"}}),
        }
    });
    pack(&compared)
}

/// # Safety
///
/// `[ptr, ptr + len)` must be a live `web_alloc` buffer holding the framed block.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn web_block(ptr: i32, len: i32) -> i64 {
    // SAFETY: forwarded from the caller.
    let Some(framed) = (unsafe { input(ptr, len) }) else {
        return 0;
    };
    let framed = framed.split_first_chunk::<4>().and_then(|(cid_len, rest)| {
        let cid_len = u32::from_le_bytes(*cid_len) as usize;
        let (cid, block) = rest.split_at_checked(cid_len)?;
        Some((std::str::from_utf8(cid).ok()?, block))
    });
    match framed {
        Some((cid, block)) => pack(&crate::block_links(cid, block)),
        None => pack(
            &json!({"authentic": false, "links": [], "error": {"kind": "block",
            "fault": "framing", "display": "not u32le cid length, a UTF-8 cid and block bytes"}}),
        ),
    }
}
