#!/usr/bin/env python3
"""Kernel and compiled comparisons for checked packed byte segments.

The kernel harness times one fresh theorem declaration at a time.  The compiled harness is a
small generated Lean executable and reports direct calls to `unpack`, `unpackFast`, the rolling
decoder, and the chunked mask/shift decoder.  Python supplies every expected byte list.
"""

from __future__ import annotations

import argparse
import hashlib
import statistics
import subprocess
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]

KERNEL_HEADER = r'''module

public meta import Lean.Elab.Command
import Silmaril.Prelude.PackedBytes.Thms
open Lean Elab Command Term Meta Silmaril Silmaril.PackedBytes
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 140000

elab "#kb " tag:str reps:num claim:term : command => do
  let proposition ← liftTermElabM do
    let p ← elabType claim
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars p
  let proof := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
  for r in [0:reps.getNat] do
    let name ← liftTermElabM (mkFreshUserName `packedSegmentBench)
    let start ← IO.monoNanosNow
    liftCoreM <| addDecl (.thmDecl { name, levelParams := [], type := proposition, value := proof })
    let elapsed := (← IO.monoNanosNow) - start
    IO.println s!"KB\t{tag.getString}\t{r}\t{elapsed}"
    (← IO.getStdout).flush
'''


CASE_NAMES = ("all_zero", "leading_zero", "trailing_zero", "high_bit")


def value(length: int, case: int) -> int:
    raw = hashlib.sha256(f"packed-segments/{length}/{case}".encode()).digest()
    data = (raw * ((length + 31) // 32))[:length]
    if case == 0:
        return 0
    if case == 1:
        prefix = min(length, max(1, length // 3))
        return int.from_bytes(bytes([0] * prefix) + data[prefix:], "little")
    if case == 2:
        suffix = min(length, max(1, length // 3))
        return int.from_bytes(data[: length - suffix] + bytes([0] * suffix), "little")
    if length == 0:
        return 0
    mutable = bytearray(data)
    mutable[length // 2] |= 0x80
    return int.from_bytes(mutable, "little")


def list_literal(xs: list[int]) -> str:
    return "[" + ", ".join(f"0x{x:02X}" for x in xs) + "]"


def cases(length: int, case: int) -> tuple[list[str], list[tuple[str, str]]]:
    x = value(length, case)
    xs = [(x >> (8 * i)) & 255 for i in range(length)]
    expected = list_literal(xs)
    defs = [f"def X : Nat := {x}", f"def P : PackedBytes {length} := ⟨PackedNat.ofNatLt X (by decide)⟩"]
    chunk = 8 if length % 8 == 0 else 1
    claims = [
        ("unpack", f"(KBytes.unpack {length} X == {expected}) = true"),
        ("unpackFast", f"(KBytes.unpackFast {length} X == {expected}) = true"),
        ("rolling", f"(decodeRolling {length} X == {expected}) = true"),
        ("chunked", f"(decodeChunked {chunk} {length // chunk} X == {expected}) = true"),
        ("packed_toList", f"(P.toList == {expected}) = true"),
        ("checked_accept", f"((PackedBytes.ofNat? X : Option (PackedBytes {length})).isSome) = true"),
        ("checked_reject", f"((PackedBytes.ofNat? (X + 2 ^ (8 * {length})) : Option (PackedBytes {length})).isNone) = true"),
    ]
    if length:
        i = length // 2
        byte = xs[i]
        claims += [("packed_get", f"(P.get {i} == 0x{byte:02X}) = true")]
        if length >= 2:
            sub = xs[1:-1]
            claims += [("packed_slice", f"((P.slice 1 {length - 2} (by decide)).toList == {list_literal(sub)}) = true")]
    return defs, claims


def run_kernel(lengths: list[int], runs: int, reps: int, raw_path: Path | None) -> None:
    rows: list[tuple[int, int, int, str, float]] = []
    for length in lengths:
        for case in range(len(CASE_NAMES)):
            defs, claims = cases(length, case)
            source = KERNEL_HEADER + "\n".join(defs) + "\n" + "\n".join(
                f'#kb "{tag}" {reps} {claim}' for tag, claim in claims
            )
            for run in range(runs):
                with tempfile.TemporaryDirectory() as td:
                    src = Path(td) / f"PackedSegments{length}.lean"
                    src.write_text(source)
                    proc = subprocess.run(
                        ["lake", "env", "lean", str(src)],
                        cwd=ROOT,
                        text=True,
                        capture_output=True,
                        check=False,
                    )
                    if proc.returncode:
                        raise SystemExit(proc.stdout + proc.stderr)
                    for line in proc.stdout.splitlines():
                        parts = line.split("\t")
                        if len(parts) == 4 and parts[0] == "KB":
                            rows.append((length, run, case, parts[1], int(parts[3]) / 1000))
    if raw_path:
        with raw_path.open("w") as out:
            out.write("length\trun\tcorpus_case\toperation\tus\n")
            for row in rows:
                out.write("\t".join(map(str, row)) + "\n")
    print("length\tcase\tn\tmedian_us\tmin_us\tmax_us")
    grouped: dict[tuple[int, str], list[float]] = {}
    for length, _, _, tag, us in rows:
        grouped.setdefault((length, tag), []).append(us)
    for (length, tag), values in sorted(grouped.items()):
        print(f"{length}\t{tag}\t{len(values)}\t{statistics.median(values):.1f}\t{min(values):.1f}\t{max(values):.1f}")


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--lengths", default="0,1,8,64")
    parser.add_argument("--runs", type=int, default=3)
    parser.add_argument("--reps", type=int, default=5)
    parser.add_argument("--raw", type=Path)
    args = parser.parse_args()
    run_kernel([int(x) for x in args.lengths.split(",")], args.runs, args.reps, args.raw)


if __name__ == "__main__":
    main()
