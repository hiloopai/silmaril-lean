#!/usr/bin/env python3
"""Probe Rust 1.85.0's identifier behavior independently of the Lean frontend."""

import subprocess
from tempfile import TemporaryDirectory

RUSTC = ["rustc", "+1.85.0"]
COMMIT = "4d91de4e48198da2e33413efdcd9cd2cc0c46688"

# Each source either compiles or must produce the given diagnostic fragment.
CASES = [
    ("std Unicode version",
     "const _: () = assert!(matches!(std::char::UNICODE_VERSION, (16, 0, 0)));", None),
    ("ordinary and raw identifiers",
     "fn 東京(λ: u8) -> u8 { λ } fn r#κόσμος() {} fn _\u0301() {} fn r#gen() {}", None),
    ("Unicode macro name and argument",
     "macro_rules! 東京 { ($名:ident) => { () } } fn f() { r#東京!(e\u0301); }", None),
    ("Unicode 16 addition", "fn \U00011380() {}", None),
    ("Unicode 17 addition", "fn \u088f() {}", r"unknown start of token: \u{88f}"),
    ("combining mark at start", "fn \u0301x() {}", r"unknown start of token: \u{301}"),
    ("raw combining mark at start", "fn r#\u0301x() {}", "invalid character"),
    ("reserved keyword", "fn gen() {}", "reserved keyword `gen`"),
    ("forbidden raw keyword", "fn r#self() {}", "`self` cannot be a raw identifier"),
    ("reserved raw underscore", "fn r#_() {}", "`_` cannot be a raw identifier"),
    ("reserved identifier prefix", 'fn f() { λ"literal"; }', "prefix `λ` is unknown"),
    ("Unicode string suffix", 'fn f() { let _ = r"x"λ; }', "suffixes on string literals are invalid"),
    ("NFC duplicate", "fn f(é: u8, e\u0301: u8) {}", "is bound more than once"),
    ("NFC resolution", "fn café() {} fn f() { cafe\u0301(); }", None),
    # The pinned compiler accepts both joiners in identifier bodies.
    ("joiner discrepancy", "fn x\u200cy() {} fn r#x\u200dy() {}", None),
    ("lifetimes outside the Lean profile", "fn f<'λ>(x: &'λ u8) {} fn g<'r#gen>(x: &'r#gen u8) {}", None),
]


def main():
    version = subprocess.check_output([*RUSTC, "-vV"], encoding="utf-8")
    if f"commit-hash: {COMMIT}" not in version.splitlines() or "release: 1.85.0" not in version.splitlines():
        raise SystemExit(f"unexpected Rust compiler:\n{version}")
    print(version, end="")
    with TemporaryDirectory() as out:
        command = [
            *RUSTC, "--edition=2024", "--crate-name", "xid_probe", "--crate-type=lib",
            "--emit=metadata", "--out-dir", out, "-",
        ]
        for name, source, error in CASES:
            result = subprocess.run(command, input=source, capture_output=True, encoding="utf-8")
            if error is None:
                passed = result.returncode == 0
            else:
                passed = result.returncode != 0 and error in result.stderr
            if not passed:
                raise SystemExit(f"{name}: unexpected exit {result.returncode}\n{result.stderr}")
            print(f"{name}: {'accepted' if error is None else 'rejected as expected'}")


if __name__ == "__main__":
    main()
