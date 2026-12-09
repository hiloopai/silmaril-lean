"""Probe Rust 1.85.0 generic union syntax and validation separately."""

import os
import subprocess
import tempfile


RUSTC = ["rustc", "+1.85.0"]
PHASES = ["-Zparse-crate-root-only", "-Zno-analysis", "--emit=metadata"]
CASES = [
    ("parameters only", "union U<T: Copy> { a: T }", "111", None),
    ("where only", "mod m { union U where u8: Copy { a: u8 } }", "111", None),
    ("composed and ordered", 'pub union U<T: Copy,const N: usize,> where T: Copy,u8: Copy, '
        '{ #[doc = "field"] pub a: T, b: u8 }', "111", None),
    ("written empty clauses", "union U<> where { a: u8 }", "111", None),
    ("unbounded field type", "union U<T> { a: T }", "110", "error[E0740]"),
    ("ordinary non-Copy field", "union U { a: String }", "110", "error[E0740]"),
    ("empty union body", "union U<> {}", "100", "unions cannot have zero fields"),
    ("no braces", "union U<T> where T: Copy;", "000", None),
    ("no field comma", "union U<T: Copy> { a: T b: T }", "000", None),
    ("bad parameter separator", "union U<T,,> { a: T }", "000", None),
    ("raw spelling not a declaration", "r#union U<T> { a: T }", "000", None),
    ("weak spelling as macro and function",
        "macro_rules! union { () => {} } union!(); r#union!(); fn union() {}", "111", None),
    ("local form, outside Lean", "fn f() { union U<T: Copy> { a: T } }", "111", None),
]


def main():
    env = dict(os.environ)
    env.pop("RUSTC_BOOTSTRAP", None)
    version = subprocess.check_output(RUSTC + ["-vV"], text=True, env=env)
    assert "commit-hash: 4d91de4e48198da2e33413efdcd9cd2cc0c46688" in version, version
    print(version, end="")
    with tempfile.TemporaryDirectory(prefix="rust-generic-union-") as cwd:
        for name, source, expected, metadata_diagnostic in CASES:
            actual = ""
            for mode in PHASES:
                phase_env = env | ({"RUSTC_BOOTSTRAP": "1"} if mode.startswith("-Z") else {})
                result = subprocess.run(RUSTC + ["--edition=2024", "--crate-type=lib", "-Adead_code",
                    mode, "-o", "probe.rmeta", "-"], input=source, text=True, capture_output=True,
                    env=phase_env, cwd=cwd)
                accepted = result.returncode == 0
                actual += str(int(accepted))
                print(name, mode, "accepted" if accepted else result.stderr.splitlines()[0])
                if mode == "--emit=metadata" and metadata_diagnostic is not None:
                    assert metadata_diagnostic in result.stderr, result.stderr
            assert actual == expected, (name, expected, actual)


if __name__ == "__main__":
    main()
