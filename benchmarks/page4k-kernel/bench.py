#!/usr/bin/env python3
"""Kernel time of equivalent operations on three 4096-byte storage page representations.

Representations (all `Silmaril.StoragePage` instances):
  chunk  `Silmaril.ChunkPage`: four `Blake3Chunk`s (eight 512-byte `Sector` numbers)
  lane   `Silmaril.Machine.PageStorage.LanePage`: perfect tree of 128 `O256` lanes
  tree   `Silmaril.Machine.Page.Page 12`: height-12 compressed byte tree

Each claim is proved as `of_decide_eq_true _ _ (Eq.refl true)` (what `decide +kernel` builds)
and only the `addDecl` call is timed: kernel type checking, which evaluates the claim. The data,
its literals and the expected values are generated here, so every claim is checked against an
independent Python model. Usage, from the repository root after
`lake build Silmaril.Machine.PageStorage.Thms Silmaril.Machine.PageStorage.Lanes.Thms
Silmaril.Prelude.Sector.ChunkPage.Thms`:

    python3 -I benchmarks/page4k-kernel/bench.py [--runs N] [--only REGEX]
"""
import argparse
import re
import statistics
import subprocess
import sys
import tempfile
from pathlib import Path

N = 4096
DATA = [(i + i // 1024) % 256 for i in range(N)]
# Indices written by the 16-write cases, and the value each gets.
WRITES = [(i * 257 + 11) % N for i in range(16)]


def le(bs):
    return sum(b << (8 * k) for k, b in enumerate(bs))


MOD = 4294967291


def checksum(bs):
    acc = 0
    for b in bs:
        acc = (acc * 257 + b) % MOD
    return acc


def chunk_lit(bs):
    return f"(Blake3Page.ofNatWrap {le(bs)})"


def lit(rep, bs):
    """A materialized term: the representation's normal form written out."""
    if rep == "chunk":
        cs = [chunk_lit(bs[1024 * q:1024 * q + 1024]) for q in range(4)]
        return "(ChunkPage.mk " + " ".join(cs) + ")"
    if rep == "lane":
        def tree(lo, n):
            if n == 1:
                return f"(.leaf {le(bs[32 * lo:32 * lo + 32])}#256)"
            return f"(.node {tree(lo, n // 2)} {tree(lo + n // 2, n // 2)})"
        return f"({tree(0, 128)} : LanePage)"
    if rep == "tree":
        def tree(lo, n):
            if len(set(bs[lo:lo + n])) == 1:
                return f"(.uniform {bs[lo]})"
            return f"(.branch {tree(lo, n // 2)} {tree(lo + n // 2, n // 2)})"
        return f"({tree(0, N)} : Page 12)"
    raise ValueError(rep)


TYPE = {"chunk": "ChunkPage", "lane": "LanePage", "tree": "Page 12"}

HEADER = """import Lean.Elab.Tactic
import Silmaril.Machine.PageStorage.Thms
import Silmaril.Machine.PageStorage.Lanes.Thms
import Silmaril.Prelude.Sector.ChunkPage.Thms
open Silmaril Silmaril.Machine.Page Silmaril.Machine.PageStorage StoragePage
open Lean Elab Term Meta
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 8192
elab "#kernel_time " tag:ident claim:term : command => Command.liftTermElabM do
  let proposition ← elabType claim
  Term.synthesizeSyntheticMVarsNoPostponing
  let proposition ← instantiateMVars proposition
  let inst ← instantiateMVars (← synthInstance (mkApp (Lean.mkConst ``Decidable) proposition))
  let proof := mkApp3 (Lean.mkConst ``of_decide_eq_true) proposition inst
    (mkApp2 (Lean.mkConst ``Eq.refl [Level.one]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true))
  let name ← mkFreshUserName `bench
  let start ← IO.monoNanosNow
  addDecl (.thmDecl { name, levelParams := [], type := proposition, value := proof })
  let elapsed := (← IO.monoNanosNow) - start
  logInfo m!"KERNEL {tag.getId} {elapsed.toFloat / 1e6}"

/-- The 4096 bytes, computed: byte `i` is `(i + i / 1024) % 256`. -/
def data : List UInt8 := (List.range 4096).map fun i => UInt8.ofNat (i + i / 1024)

/-- An order-sensitive checksum that reads every byte (a full observation of a byte list that is
cheaper than list equality on `UInt8`). -/
def sum (bs : List UInt8) : Nat := bs.foldl (fun acc b => (acc * 257 + b.toNat) % 4294967291) 0
"""


def cases():
    out = []
    data2 = list(DATA)
    for k, i in enumerate(WRITES):
        data2[i] = k
    slice2 = DATA[2048:3072]
    S = checksum(DATA)
    out.append(("baseline", "data_sum", f"sum data = {S}"))
    out.append(("baseline", "lit_list_sum", f"sum {DATA} = {S}"))
    out.append(("baseline", "data_eq", "data = data"))
    for rep in ("chunk", "lane", "tree"):
        T = TYPE[rep]
        L = f"lit_{rep}"
        Z = f"(zero : {T})"
        M = f"(ofListLE data : {T})"
        writes = L
        for k, i in enumerate(WRITES):
            writes = f"(setByte {writes} {i} {k})"
        zwrite = f"(setByte {Z} 3000 1)"
        out += [
            (rep, "lit_read", f"getByte {L} 3000 = {DATA[3000]}"),
            (rep, "lit_write_read", f"getByte (setByte {L} 3000 171) 3000 = 171"),
            (rep, "lit_write16_read", f"getByte {writes} {WRITES[-1]} = 15"),
            (rep, "lit_write16_sum", f"sum (StoragePage.toListLE {writes}) = {checksum(data2)}"),
            (rep, "lit_chunk_eq", f"StoragePage.chunk {L} 2 = {chunk_lit(slice2)}"),
            (rep, "lit_chunk_sum", f"sum (StoragePage.chunk {L} 2).toListLE = {checksum(slice2)}"),
            (rep, "lit_sum", f"sum (StoragePage.toListLE {L}) = {S}"),
            (rep, "list_read", f"getByte {M} 3000 = {DATA[3000]}"),
            (rep, "list_sum", f"sum (StoragePage.toListLE {M}) = {S}"),
            (rep, "list_chunk_eq", f"StoragePage.chunk {M} 2 = {chunk_lit(slice2)}"),
            (rep, "zero_write_read", f"getByte {zwrite} 3000 = 1"),
            (rep, "zero_chunk_eq",
             f"StoragePage.chunk {zwrite} 2 = {chunk_lit([0] * 952 + [1] + [0] * 71)}"),
            (rep, "zero_sum", f"sum (StoragePage.toListLE {zwrite}) = {checksum([0] * 3000 + [1] + [0] * 1095)}"),
        ]
        for other in ("chunk", "lane", "tree"):
            if other != rep:
                out.append((rep, f"convert_to_{other}_sum",
                            f"sum (StoragePage.toListLE (convert ({TYPE[other]}) {L})) = {S}"))
    return out


def main():
    args = argparse.ArgumentParser()
    args.add_argument("--runs", type=int, default=3)
    args.add_argument("--only", default="")
    options = args.parse_args()
    selected = [c for c in cases() if not options.only or re.search(options.only, f"{c[0]}.{c[1]}")]
    header = HEADER + "".join(f"def lit_{r} : {TYPE[r]} := {lit(r, DATA)}\n" for r in TYPE)
    times = {(r, t): [] for r, t, _ in selected}
    with tempfile.TemporaryDirectory() as scratch:
        target = Path(scratch, "PageProbe.lean")
        for run in range(options.runs):
            body = "".join(f"#kernel_time {r}_{t} {claim}\n" for r, t, claim in selected)
            target.write_text(header + body)
            out = subprocess.run(["lake", "env", "lean", str(target)], capture_output=True, text=True)
            if out.returncode != 0:
                sys.stderr.write(out.stdout[-4000:] + out.stderr[-2000:])
            for r, t, _ in selected:
                found = re.search(rf"KERNEL {r}_{t} ([0-9.]+)", out.stdout)
                times[(r, t)].append(float(found.group(1)) if found else float("nan"))
    print("rep\tcase\tmedian_ms\truns_ms")
    for (r, t), runs in times.items():
        print(f"{r}\t{t}\t{statistics.median(runs):.2f}\t{','.join(f'{x:.2f}' for x in runs)}")


if __name__ == "__main__":
    main()
