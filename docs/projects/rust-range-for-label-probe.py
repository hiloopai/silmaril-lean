"""Check labeled range-for phases with pinned Rust 1.85.0 Edition 2024."""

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
        probe(directory, "iterator validity", "fn f() { 'out: for _ in ..2 {} }", analysis="E0277")
        probe(directory, "label resolution", "fn f() { 'out: for _ in 0..2 { break 'other; } }",
              expansion="E0426")

        for name, statement, error in [
            ("underscore label", "'_: for _ in 0..2 {}", "invalid label name"),
            ("static label", "'static: for _ in 0..2 {}", "invalid label name"),
            ("double colon", "'out:: for _ in 0..2 {}", "labeled expression must be followed by `:`"),
            ("missing colon", "'out for _ in 0..2 {}", "labeled expression must be followed by `:`"),
            ("missing inclusive end", "'out: for _ in 0..= {}", "E0586"),
            ("missing brace body", "'out: for _ in 0..2", "expected `{`"),
            ("wrong delimiter before brace body", "'out: for _ in 0..2 [] {}", "expected expression"),
            ("child EOF before let semicolon", "'out: for _ in 0..2 {let _=()}", "found `}`"),
        ]:
            probe(directory, name, f"fn f() {{ {statement} }}", syntax=error)


if __name__ == "__main__":
    main()
