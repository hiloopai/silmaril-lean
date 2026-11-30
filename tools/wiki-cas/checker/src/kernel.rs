//! Running nanoda in-process, turning its panics into rejected responses.
//!
//! nanoda rejects by panicking. While the kernel runs, a panic hook builds the rejected
//! response from the panic message and keeps its bytes for `wiki_panic` (wasm, where a panic
//! aborts); natively `catch_unwind` returns and the same response is used. Panics outside the
//! kernel go to the previous hook untouched and are never verdicts.

use std::cell::RefCell;
use std::panic::{self, AssertUnwindSafe};
use std::sync::Once;

use nanoda_lib::pretty_printer::PpOptions;
use nanoda_lib::util::Config;
use wiki_arena::request::CheckResponse;

use crate::Pending;

thread_local! {
    /// Set while the kernel runs.
    static PENDING: RefCell<Option<Pending>> = const { RefCell::new(None) };
    /// The rejected response a kernel panic produced.
    static PANICKED: RefCell<Option<Vec<u8>>> = const { RefCell::new(None) };
}

/// Check `ndjson` with nanoda: `Ok` (returning `pending`) if every declaration checks,
/// otherwise the rejected response.
pub(crate) fn run(
    ndjson: &str,
    permitted: Vec<String>,
    pending: Pending,
) -> Result<Pending, CheckResponse> {
    install_hook();
    PENDING.with(|p| *p.borrow_mut() = Some(pending));
    let result = panic::catch_unwind(AssertUnwindSafe(|| nanoda(ndjson, permitted)));
    let pending = PENDING.with(|p| p.borrow_mut().take()).expect("set above");
    let from_hook = PANICKED.with(|r| r.borrow_mut().take());
    match result {
        Ok(Ok(())) => Ok(pending),
        Ok(Err(message)) => Err(pending.kernel_rejection(&message)),
        Err(payload) => Err(
            match from_hook.and_then(|bytes| CheckResponse::decode(&bytes).ok()) {
                Some(response) => response,
                // Another hook replaced ours; the payload carries the same message.
                None => pending.kernel_rejection(&message(Some(payload.as_ref()))),
            },
        ),
    }
}

/// The rejected response bytes a kernel panic left, if any (the wasm `wiki_panic` export).
#[cfg_attr(not(target_arch = "wasm32"), allow(dead_code))]
pub(crate) fn take_panic_response() -> Option<Vec<u8>> {
    PANICKED.with(|r| r.borrow_mut().take())
}

/// Parse and check every declaration on this thread, as nanoda's serial checker does.
fn nanoda(ndjson: &str, permitted: Vec<String>) -> Result<(), String> {
    let config = Config {
        export_file_path: None,
        use_stdin: false,
        permitted_axioms: Some(permitted),
        unpermitted_axiom_hard_error: false,
        num_threads: 0,
        stack_size_bytes: 32 << 20,
        nat_extension: false,
        string_extension: false,
        pp_declars: None,
        unknown_pp_declar_hard_error: false,
        pp_options: PpOptions::default(),
        pp_output_path: None,
        pp_to_stdout: false,
        print_success_message: false,
        print_axioms: false,
        unsafe_permit_all_axioms: false,
    };
    let (export, _skipped) = nanoda_lib::parser::parse_export_file(ndjson.as_bytes(), config)
        .map_err(|error| format!("parse: {error}"))?;
    for declar in export.declars.values() {
        export.check_declar(declar);
    }
    Ok(())
}

fn message(payload: Option<&(dyn std::any::Any + Send)>) -> String {
    let text = payload.and_then(|p| {
        p.downcast_ref::<&str>()
            .copied()
            .or_else(|| p.downcast_ref::<String>().map(String::as_str))
    });
    text.unwrap_or("panic without a message").to_owned()
}

fn install_hook() {
    static HOOK: Once = Once::new();
    HOOK.call_once(|| {
        let previous = panic::take_hook();
        panic::set_hook(Box::new(move |info| {
            let response = PENDING.with(|p| {
                let pending = p.try_borrow().ok()?;
                let rejection = pending
                    .as_ref()?
                    .kernel_rejection(&message(Some(info.payload())));
                rejection.encode().ok()
            });
            match response {
                Some(bytes) => PANICKED.with(|r| *r.borrow_mut() = Some(bytes)),
                None => previous(info),
            }
        }));
    });
}
