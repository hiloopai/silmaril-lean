"""Check range-for labels and endpoints with pinned Rust 1.85.0 Edition 2024."""

import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory


RUSTC = ["rustc", "+1.85.0"]
COMMIT = "4d91de4e48198da2e33413efdcd9cd2cc0c46688"
PHASES = ("-Zparse-crate-root-only", "-Zno-analysis", "--emit=metadata")


def probe(directory, name, source, syntax=None, expansion=None, analysis=None):
    print(f"{name}: {source}")
    for phase, expected in zip(PHASES, (syntax, expansion or syntax, analysis or expansion or syntax)):
        env = os.environ | {"RUSTC_BOOTSTRAP": "1"} if phase.startswith("-Z") else None
        result = subprocess.run(
            RUSTC + ["--edition=2024", "--crate-type=lib", "--crate-name=probe", "--error-format=json",
                     "-A", "warnings", phase, "-o", str(directory / "probe.rmeta"), "-"],
            input=source, text=True, capture_output=True, env=env,
        )
        diagnostics = []
        for line in result.stderr.splitlines():
            diag = json.loads(line)
            if diag["level"] == "error" and diag["spans"]:
                code = (diag["code"] or {}).get("code")
                diagnostics.append(f"{code}: {diag['message']}" if code else diag["message"])
        passed = result.returncode == 0 if expected is None else (
            result.returncode == 1 and any(expected in message for message in diagnostics)
        )
        if not passed:
            raise RuntimeError(f"{name} ({phase}) expected {expected!r}\n{result.stderr}")
        print(f"  {phase}: {' | '.join(diagnostics) if expected else 'accepted'}")


def main():
    version = subprocess.check_output(RUSTC + ["--version", "--verbose"], text=True)
    if f"commit-hash: {COMMIT}" not in version:
        raise RuntimeError(version)
    print(version.strip(), "\nEdition 2024")
    with TemporaryDirectory() as tmp:
        directory = Path(tmp)
        for name, statement in [
            ("unlabeled control", "for _ in 0..2 {}"),
            ("raw Unicode spelling and following statement", "'r#λ: for _ in 0..=2 {let _=(); ()}; let _=();"),
            ("bare Unicode name", "'λ: for _ in 0..2 {}"),
            ("plain label and resolved jump", "'out: for x in 0..2 { continue 'out; }"),
            ("raw reserved spelling", "'r#static: for _ in 0..2 {}"),
            ("valid Rust range inside the body", "'out: for _ in 0..2 {let _=0..1;}"),
        ]:
            probe(directory, name, f"fn f() {{ {statement} }}")

        probe(directory, "valid Rust named bound", "fn f(lo: u8) { 'out: for _ in lo..2 {} }")
        probe(directory, "raw Unicode named bounds, label, and sibling",
              "fn f(r#β: u8, end: u8) { 'r#λ: for _ in r#β..=end {let _=(); ()}; let _=(); }")
        probe(directory, "mixed decimal and name", "fn f(hi: u8) { for _ in 0..hi {} }")
        probe(directory, "unresolved bound", "fn f(hi: u8) { for _ in lo..hi {} }", expansion="E0425")
        probe(directory, "incompatible bounds", "fn f(lo: u8, hi: u16) { for _ in lo..hi {} }", analysis="E0308")
        probe(directory, "open lower bound with a name", "fn f(hi: u8) { for _ in ..hi {} }", analysis="E0277")
        for name, source in [
            ("call bound", "fn lo() -> u8 {0} fn f() { for _ in lo()..2 {} }"),
            ("qualified bound", "mod lo { pub const HI: u8=0; } fn f() { for _ in lo::HI..2 {} }"),
            ("empty turbofish bound", "const LO: u8=0; fn f() { for _ in LO::<>..2 {} }"),
            ("brace expression bound", "fn f(hi: u8) { for _ in {0}..hi {} }"),
            ("named range in the body", "fn f(lo: u8, hi: u8) { for _ in lo..hi {let _=lo..hi;} }"),
        ]:
            probe(directory, name, source)
        take = "fn lo(_: core::ops::Range<u8>, x: u8) -> u8 { x } "
        probe(directory, "tight bare call and plain parentheses",
              take + "fn f(hi: u8) { 'out: for _ in lo(1..2, 0,)..=(hi) { () }; let _=(); }")
        probe(directory, "plain ranged parentheses as endpoints",
              "fn f() { for _ in (0u8..1)..=(2u8..3) {} }", analysis="E0277")
        probe(directory, "tight call resolution", "fn f() { for _ in missing(1..2)..(3) {} }", expansion="E0425")
        probe(directory, "tight call type checking",
              take + "fn f() { for _ in lo(1..2, ())..(3) {} }", analysis="E0308")
        probe(directory, "method endpoint outside the caller profile",
              "fn f() { for _ in (1..2).count()..(4) {} }")
        probe(directory, "nested call outside the caller profile",
              "fn inner() -> u8 {0} fn lo(x: u8) -> u8 {x} fn f() { for _ in lo(inner())..(4) {} }")
        probe(directory, "iterator validity", "fn f() { 'out: for _ in ..2 {} }", analysis="E0277")
        probe(directory, "label resolution", "fn f() { 'out: for _ in 0..2 { break 'other; } }",
              expansion="E0426")

        for name, statement, error in [
            ("underscore label", "'_: for _ in 0..2 {}", "invalid label name"),
            ("static label", "'static: for _ in 0..2 {}", "invalid label name"),
            ("double colon", "'out:: for _ in 0..2 {}", "labeled expression must be followed by `:`"),
            ("missing colon", "'out for _ in 0..2 {}", "labeled expression must be followed by `:`"),
            ("missing inclusive end", "'out: for _ in 0..= {}", "E0586"),
            ("missing inclusive end after a name", "for _ in lo..= {}", "E0586"),
            ("missing inclusive end inside tight call", "for _ in lo(..=)..(2) {}", "E0586"),
            ("missing inclusive end inside parentheses", "for _ in lo(..)..(2..=) {}", "E0586"),
            ("missing inclusive end at tight iterator EOF", "for _ in lo(..)..= {}", "E0586"),
            ("missing comma inside tight call", "for _ in lo(1..2 0)..(3) {}", "found `0`"),
            ("tight loop body child EOF", "for _ in lo(..)..(2) {let _=()}", "found `}`"),
            ("missing brace body", "'out: for _ in 0..2", "expected `{`"),
            ("wrong delimiter before brace body", "'out: for _ in 0..2 [] {}", "expected expression"),
            ("child EOF before let semicolon", "'out: for _ in 0..2 {let _=()}", "found `}`"),
        ]:
            probe(directory, name, f"fn f() {{ {statement} }}", syntax=error)


if __name__ == "__main__":
    main()
