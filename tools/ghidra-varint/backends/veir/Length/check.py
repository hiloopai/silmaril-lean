#!/usr/bin/env python3
"""Rebuild and certify the original SQLite length MLIR under VeIR's toolchain."""

import argparse
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
VEIR = HERE.parent
BACKENDS = VEIR.parent
REPO = BACKENDS.parents[2]
PIN = "4888294eb0bd4acba85ba530f57408b356160f05"
SHA256 = "a17b65e6a8ff3f7494bc1b4416cf18c8f9feea87de49a9bd7bcc96e78532edb4"


def edits(program):
    # Well-typed mutations. Each replacement is anchored to one site.
    for name, old, new in [
        ("shift", '%v19_2 = "arith.constant"() <{value = 7', '%v19_2 = "arith.constant"() <{value = 8'),
        ("property", '"arith.shrui"(%r0_rdi, %v0_11)', '"arith.shrui"(%r0_rdi, %v0_11) <{isExact}>'),
        ("edge", "[^pc16, ^pc25]", "[^pc25, ^pc16]"),
        ("return", '"func.return"(%r25_rdi, %r25_rax', '"func.return"(%r25_rax, %r25_rdi'),
        ("flags", "%r32_sf, %r32_pf, %r32_zf)", "%r32_sf, %r32_zf, %r32_pf)"),
        ("padding", '"arith.muli"(%r26_rax', '"arith.addi"(%r26_rax'),
        ("symbol", 'sym_name = "pcode"', 'sym_name = "other"'),
    ]:
        if program.count(old) != 1:
            raise ValueError(f"Expected a unique edit site for {name}")
        yield name, program.replace(old, new)


def rejected(command, markers, **kwargs):
    p = subprocess.run(command, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, **kwargs)
    if p.returncode != 1 or not all(marker in p.stdout for marker in markers):
        raise RuntimeError(f"Unexpected status {p.returncode} or diagnostic\n{p.stdout}")


def build(upstream, stage, artifact, fresh):
    env = dict(os.environ, ELAN_TOOLCHAIN=(upstream / "lean-toolchain").read_text().strip())
    opts = dict(cwd=upstream, env=env)
    src = stage.relative_to(upstream)
    lib = stage / "Length"
    lib.mkdir()
    (lib / "Proofs").mkdir()
    for mod in HERE.rglob("*.lean"):
        shutil.copyfile(mod, lib / mod.relative_to(HERE))
    for mod in ("Runner", "Sound"):
        shutil.copyfile(VEIR / f"{mod}.lean", stage / f"{mod}.lean")
    (stage / "Silmaril").symlink_to(REPO / "Silmaril", target_is_directory=True)
    shutil.copyfile(artifact, lib / "length.mlir")

    # MLIR is an elaborator input outside Lake's Lean import graph. Include
    # the fresh staging directory in the source hash so the parser always runs.
    template = (HERE / "Emitted.lean").read_text()
    (lib / "Emitted.lean").write_text(template + f"\n-- Input directory {stage.name}\n")
    config = (upstream / "lakefile.toml").read_text() + f"""
[[lean_lib]]
name = "GhidraLength"
srcDir = "{src}"
roots = ["Length", "Runner", "Sound", "Silmaril"]

[[lean_exe]]
name = "ghidra-length-cert"
srcDir = "{src}"
root = "Length.Check"
"""
    (stage / "lakefile.toml").write_text(config)
    lake = ["lake", "-f", str(src / "lakefile.toml")]
    subprocess.run([*lake, "build", "--wfail", "+Length.Audit", "ghidra-length-cert"], check=True, **opts)
    checker = upstream / ".lake/build/bin/ghidra-length-cert"
    subprocess.run([checker, artifact], check=True, **opts)

    for name, program in edits(artifact.read_text()):
        bad = lib / f"{name}.mlir"
        bad.write_text(program)
        rejected([checker, bad], ["Length CFG mismatch after VeIR verification"], **opts)
        # Re-elaborate the same closed equality on the edited input. Do not
        # let a parser error, a stale olean or a byte digest count as rejection.
        (lib / "Negative.lean").write_text(template.replace('"length.mlir"', f'"{bad.name}"'))
        rejected([*lake, "env", "lean", "-DwarningAsError=true", "--tstack=400000", "-R", src,
                  src / "Length/Negative.lean"], ["Tactic `rfl` failed", "⊢ emitted = expected"], **opts)
        print(f"Verified {name} edit rejected by context check and closed equality", flush=True)

    if fresh:
        subprocess.run([*lake, "env", "leanchecker", "--fresh", "Length.Thms"], check=True, **opts)
        print("Fresh kernel replay of Length.Thms and all imports passed", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fresh", action="store_true", help="also replay all imports in a fresh kernel")
    parser.add_argument("--out", type=Path, help="save the exact MLIR and length traces in a new directory")
    args = parser.parse_args()
    if args.out and args.out.exists():
        parser.error("--out requires a new directory")

    with tempfile.TemporaryDirectory() as tmp:
        cases = Path(tmp) / "cases"
        subprocess.run([BACKENDS / "check.py", "--lean-only", "--out", cases], check=True)
        # Use the existing pinned checkout, verifier, runner and emitter. The
        # optional final argument saves the very same file used for replay.
        replay = cases / "length.veir.jsonl"
        subprocess.run([VEIR / "run.sh", cases / "length.json", replay, tmp], check=True)
        if replay.read_bytes() != (cases / "length.expected.jsonl").read_bytes():
            raise ValueError("VeIR replay differs from the raw length trace")
        artifact = Path(tmp) / "program.mlir"
        digest = hashlib.sha256(artifact.read_bytes()).hexdigest()
        if digest != SHA256:
            raise ValueError(f"Unexpected length MLIR SHA-256 {digest}")
        print(f"Length traces match. MLIR SHA-256 {digest}", flush=True)
        cache = Path(os.environ.get("XDG_CACHE_HOME") or Path.home() / ".cache")
        upstream = Path(os.environ.get("VEIR_DIR") or cache / "ghidra-varint" / f"veir-{PIN}").resolve()
        with tempfile.TemporaryDirectory(dir=upstream / ".lake", prefix="length-") as stage:
            build(upstream, Path(stage), artifact, args.fresh)
        if args.out:
            args.out.mkdir(parents=True)
            shutil.copyfile(artifact, args.out / "length.mlir")
            for path in cases.glob("length.*"):
                shutil.copyfile(path, args.out / path.name)


if __name__ == "__main__":
    main()
