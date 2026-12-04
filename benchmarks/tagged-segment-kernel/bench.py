#!/usr/bin/env python3
"""Reproducible kernel checks for KBytes, packed leaves, and tagged segments.

The generated Lean files put all literals, bound proofs, and shape checks before the
timed declarations.  ``#kernel_time`` times only the kernel's ``addDecl`` check.
"""

from __future__ import annotations

import argparse
import hashlib
import os
import re
import statistics
import subprocess
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SIZES = [16, 64, 128, 512, 1024]
REPEATS = 3

HARNESS = r'''
open Lean Elab Term Meta in
elab "#kernel_time " claim:term : command => Command.liftTermElabM do
  let boolType := Lean.mkConst ``Bool
  let claim ← elabTerm claim (some boolType)
  Term.synthesizeSyntheticMVarsNoPostponing
  let claim ← instantiateMVars claim
  let proposition := mkApp3 (Lean.mkConst ``Eq [Level.one]) boolType claim
    (Lean.mkConst ``Bool.true)
  let proof := mkApp2 (Lean.mkConst ``Eq.refl [Level.one]) boolType (Lean.mkConst ``Bool.true)
  let name ← mkFreshUserName `bench
  let start ← IO.monoNanosNow
  addDecl (.thmDecl { name, levelParams := [], type := proposition, value := proof })
  let elapsed := (← IO.monoNanosNow) - start
  logInfo m!"KERNEL_MS {elapsed.toFloat / 1e6}"

open Lean Elab Term Meta in
elab "#kernel_refl " name:ident " : " claim:term : command => Command.liftTermElabM do
  let type ← elabType claim
  Term.synthesizeSyntheticMVarsNoPostponing
  let type ← instantiateMVars type
  let some (α, lhs, _) := type.eq? | throwError "expected an equation"
  let value := mkApp2 (Lean.mkConst ``Eq.refl [← getLevel α]) α lhs
  addDecl (.thmDecl { name := name.getId, levelParams := [], type, value })
'''


def data(n: int) -> bytes:
    out = b""
    k = 0
    while len(out) < n:
        out += hashlib.sha256(f"tagged-segment-kernel/{n}/{k}".encode()).digest()
        k += 1
    return out[:n]


def nat(bs: bytes) -> int:
    return int.from_bytes(bs, "little")


def lit(bs: bytes) -> str:
    return str(nat(bs))


def leaf(bs: bytes) -> str:
    return f"(.leaf {len(bs)} {lit(bs)})"


def fixed_tree(bs: bytes) -> str:
    q = len(bs) // 4
    a, b, c, d = (bs[i * q:(i + 1) * q] for i in range(4))
    return f"(.node {len(bs)} (.node {2*q} {leaf(a)} {leaf(b)}) (.node {2*q} {leaf(c)} {leaf(d)}))"


def packed_leaf(bs: bytes) -> str:
    return f"(packedLeaf none none (⟨{lit(bs)}, by decide⟩ : PackedNat (8 * {len(bs)})))"


def segment_tree(bs: bytes, generic: bool) -> str:
    q = len(bs) // 4
    pieces = [bs[i * q:(i + 1) * q] for i in range(4)]
    ctor = "(@Segment.mk GenericLeaves Unit Unit %d (.leaf none none %d) P%d)"
    leaves = [ctor % (len(p), len(p), i) for i, p in enumerate(pieces)]
    if not generic:
        leaves = [packed_leaf(p) for p in pieces]
    fuse = "Segment.fuse none"
    if generic:
        return (f"(Segment.fuse none (Segment.fuse none {leaves[0]} {leaves[1]}) "
                f"(Segment.fuse none {leaves[2]} {leaves[3]}))")
    return (f"(Segment.fuse none (Segment.fuse none {leaves[0]} {leaves[1]}) "
            f"(Segment.fuse none {leaves[2]} {leaves[3]}))")


def source(n: int) -> tuple[str, dict[str, int]]:
    bs = data(n)
    positions = [0, n // 2 - 1, n - 1]
    expected = {i: bs[i] for i in positions}
    bad_last = bytes(bs[:-1] + bytes([bs[-1] ^ 1]))
    bad_cross = bytearray(bs)
    bad_cross[n // 2] ^= 1
    bad_cross = bytes(bad_cross)
    chunks = [bs[i * (n // 4):(i + 1) * (n // 4)] for i in range(4)]
    packed = "".join(
        f"def P{i} : PackedNat (8 * {len(c)}) := ⟨{lit(c)}, by decide⟩\n"
        for i, c in enumerate(chunks))
    generic = r'''
def GenericLeaves : LeafFamily where
  Leaf n := PackedNat (8 * n)
  bytes x := x.toListLE
  get x i := x.getByte i
  length_bytes x := by
    rw [PackedNat.length_toListLE]
    simpa [Nat.mul_comm] using (Nat.mul_div_left n 8)
  get_eq_bytes x i := by
    have hlen : i.1 < x.toListLE.length := by
      rw [PackedNat.length_toListLE]
      simpa [Nat.mul_comm] using i.2
    exact (PackedNat.getElem_toListLE x hlen).symm
'''
    defs = f'''import Lean.Elab.Command
import Silmaril.Prelude.TaggedSegments.Bridge.Thms
open Silmaril Silmaril.KBytes Silmaril.PackedNat Silmaril.TaggedSegments
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 200000
{HARNESS}

def KB : KBytes := {leaf(bs)}
def KF : KBytes := {fixed_tree(bs)}
def KBadLast : KBytes := {leaf(bad_last)}
def KBadCross : KBytes := {leaf(bad_cross)}
{packed}
{generic}
def PS : PackedSegment Unit Unit {n} := {segment_tree(bs, False)}
def GS : Segment GenericLeaves Unit Unit {n} := {segment_tree(bs, True)}

-- Fixture and shape checks run before timing.
#kernel_refl kb_wf : KB.wf = true
#kernel_refl kf_wf : KF.wf = true
#kernel_refl ps_len : PS.bytes.length = {n}
#kernel_refl gs_len : GS.bytes.length = {n}
'''
    claims: dict[str, str] = {
        "control": "true",
        "decode/kbytes_length": f"decide (KB.toList.length = {n})",
        "decode/fixed_length": f"decide (KF.toList.length = {n})",
        "decode/packed_segment": f"decide (PS.bytes.length = {n})",
        "decode/generic_segment": f"decide (GS.bytes.length = {n})",
        "slice/kbytes_single": f"decide (KB.read {n//2 - 1} 8 = {nat(bs[n//2-1:n//2+7])})",
        "slice/kbytes_fixed": f"decide (KF.read {n//2 - 1} 8 = {nat(bs[n//2-1:n//2+7])})",
        "same_bytes/positive": "KBytes.sameBytes 16 KB KF",
        "same_bytes/negative_last": "!KBytes.sameBytes 16 KB KBadLast",
        "same_bytes/negative_crossing": "!KBytes.sameBytes 16 KB KBadCross",
        "tagged_bridge/positive": f"TBytes.placedCheck 16 KB 0 (PS.toTBytes packedCodec)",
        "arith/positive": f"decide ({n//2 - 1} + 8 ≤ {n})",
        "arith/negative": f"!decide ({n} + 1 ≤ {n})",
        "range/positive": f"decide (Nat.shiftRight {nat(bs)} (8 * {n}) = 0)",
        "range/negative": f"decide (Nat.shiftRight ({nat(bs)} + 2 ^ (8 * {n})) (8 * {n}) = 1)",
    }
    for i, pos in enumerate(positions):
        claims[f"lookup/kbytes_single/{i}"] = f"decide (KB.byte {pos} = {expected[pos]})"
        claims[f"lookup/kbytes_fixed/{i}"] = f"decide (KF.byte {pos} = {expected[pos]})"
        claims[f"lookup/packed_segment/{i}"] = f"decide (PS.get ⟨{pos}, by decide⟩ = UInt8.ofNat {expected[pos]})"
        claims[f"lookup/generic_segment/{i}"] = f"decide (GS.get ⟨{pos}, by decide⟩ = UInt8.ofNat {expected[pos]})"
    for name, claim in claims.items():
        safe = re.sub(r"[^A-Za-z0-9]+", "_", name).strip("_")
        defs += f"\n-- {name}\n#kernel_time {claim}\n#kernel_time {claim}\n"
    return defs, {"n": n, "bytes": n, "sha256": hashlib.sha256(bs).hexdigest(),
                  "cases": len(claims), "names": list(claims)}


def run_case(n: int, timeout_s: int, lean_cmd: list[str]) -> tuple[list[str], dict]:
    text, meta = source(n)
    with tempfile.TemporaryDirectory(prefix="tagged-segment-kernel-") as d:
        path = Path(d) / "Bench.lean"
        path.write_text(text)
        started = time.monotonic()
        try:
            proc = subprocess.run(lean_cmd + [str(path)], cwd=ROOT, text=True,
                                  capture_output=True, timeout=timeout_s)
            status = "ok" if proc.returncode == 0 else "error"
            output = proc.stdout + proc.stderr
        except subprocess.TimeoutExpired as exc:
            status = "timeout"
            output = (exc.stdout or "") + (exc.stderr or "")
        wall = time.monotonic() - started
    times = [float(x) for x in re.findall(r"KERNEL_MS ([0-9.eE+-]+)", output)]
    expected = meta["cases"] * 2
    rows = []
    if status == "ok" and len(times) != expected:
        status = "error"
    for i in range(meta["cases"]):
        vals = times[2 * i:2 * i + 2]
        rows.append((i, vals[0] if vals else "", vals[1] if len(vals) > 1 else "", status))
    meta.update(status=status, wall_s=f"{wall:.3f}", output_tail=output[-500:])
    return rows, meta


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--sizes", default=",".join(map(str, SIZES)))
    ap.add_argument("--runs", type=int, default=REPEATS)
    ap.add_argument("--timeout-s", type=int, default=300)
    ap.add_argument("--raw", type=Path, default=Path("benchmarks/tagged-segment-kernel/raw.tsv"))
    ap.add_argument("--lean", nargs="+", default=["lake", "env", "lean"])
    args = ap.parse_args()
    sizes = [int(x) for x in args.sizes.split(",") if x]
    args.raw.parent.mkdir(parents=True, exist_ok=True)
    with args.raw.open("w") as out:
        out.write("size\trun\tcase\tfirst_ms\tsecond_ms\tstatus\twall_s\tsha256\n")
        for n in sizes:
            for rep in range(args.runs):
                rows, meta = run_case(n, args.timeout_s, args.lean)
                for i, first, second, status in rows:
                    case = meta["names"][i] if i < len(meta["names"]) else f"case_{i}"
                    out.write(f"{n}\t{rep}\t{case}\t{first}\t{second}\t{status}\t{meta['wall_s']}\t{meta['sha256']}\n")
                out.flush()
                if meta["status"] != "ok":
                    print(f"{n} run {rep}: {meta['status']}\n{meta['output_tail']}")


if __name__ == "__main__":
    main()
