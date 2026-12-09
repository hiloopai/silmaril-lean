#!/usr/bin/env python3
"""Kernel time of `decide`-style facts about `Sector` and `Blake3Page`; run from the repo root.

Each case is checked as a theorem `of_decide_eq_true _ _ (Eq.refl true)` added with `addDecl`, and
only the `addDecl` call (kernel type checking, which normalizes the `Decidable` instance) is
timed. Elaboration of the claim and process start-up are excluded. Usage:

    lake build Silmaril.Prelude.Sector.Page.Thms
    python3 -I benchmarks/sector-kernel/bench.py [--runs N]
"""
import argparse
import re
import statistics
import subprocess
import sys
import tempfile
from pathlib import Path

HEADER = """import Lean.Elab.Tactic
import Silmaril.Prelude.Sector.Page.Thms
open Silmaril Lean Elab Term Meta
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

/-- Byte `i` is `i % 256`, built from a list (structural recursion only). -/
def rampS : Sector := Sector.ofNatWrap (KBytes.leVal ((List.range 512).map UInt8.ofNat))
/-- The same sector built through `Vector.ofFn` (an `Array` loop). -/
def rampSofFn : Sector := Sector.ofBytesLE (Vector.ofFn fun i => UInt8.ofNat i.val)
def rampP : Blake3Page := Blake3Page.ofNatWrap (KBytes.leVal ((List.range 1024).map UInt8.ofNat))
/-- The list model of the same 512 bytes. -/
def rampL : List UInt8 := (List.range 512).map UInt8.ofNat
"""

RAMP = sum((i % 256) << (8 * i) for i in range(512))
HEADER += f"/-- `rampS` as a numeral: no construction work for the kernel. -/\n"
HEADER += f"def litS : Sector := Sector.ofNatWrap {RAMP}\n"

# (tag, claim). Tags starting with `naive_` use operations this API avoids, for comparison.
CASES = [
    ("zero_check", "Sector.ofNat? (2 ^ 4096) = none"),
    ("build_ramp", "rampS.val % 256 = 0"),
    ("literal_val", "litS.val % 256 = 0"),
    ("literal_getByte", "Sector.getByte litS 300 = 44"),
    ("literal_setByte_getByte", "Sector.getByte (Sector.setByte litS 300 0xAB) 300 = 0xAB"),
    ("literal_eq", "litS = rampS"),
    ("getByte", "Sector.getByte rampS 300 = 44"),
    ("getByte_x16", " ∧ ".join(f"Sector.getByte rampS {i} = {i % 256}" for i in range(0, 512, 32))),
    ("setByte_getByte", "Sector.getByte (Sector.setByte rampS 300 0xAB) 300 = 0xAB"),
    ("setByte_x16", "(" + "".join("Sector.setByte (" for _ in range(16)) + "rampS"
        + "".join(f") {i} 0" for i in range(0, 512, 32)) + ").val < 2 ^ 4096"),
    ("toBytesLE_index", "(Sector.toBytesLE rampS)[300] = 44"),
    ("toBytesBE_index", "(Sector.toBytesBE rampS)[211] = 44"),
    ("roundtrip_LE", "Sector.ofBytesLE (Sector.toBytesLE rampS) = rampS"),
    ("roundtrip_BE", "Sector.ofBytesBE (Sector.toBytesBE rampS) = rampS"),
    ("roundtrip_list", "Sector.ofListLE? (Sector.toListLE rampS) = some rampS"),
    ("toListLE_eq", "Sector.toListLE rampS = rampL"),
    ("lt_BE_lists", "Sector.toListBE (Sector.ofNatWrap 1) < Sector.toListBE (Sector.ofNatWrap 256)"),
    ("list_model_set_get", "(rampL.set 300 0xAB)[300]! = 0xAB"),
    ("page_getByte", "Blake3Page.getByte rampP 1000 = 232"),
    ("page_roundtrip", "Blake3Page.ofBytes (Blake3Page.toBytes rampP) = rampP"),
    ("page_lt", "Blake3Page.ofNatWrap 5 < Blake3Page.ofNatWrap (2 ^ 4096)"),
    ("naive_ofFn_getByte", "Sector.getByte rampSofFn 300 = 44"),
    ("naive_array_reverse_index", "((Sector.toBytesLE rampS).reverse)[211] = 44"),
    ("naive_vector_eq", "Sector.toBytesLE rampS = Sector.toBytesLE rampS"),
]


def main():
    args = argparse.ArgumentParser()
    args.add_argument("--runs", type=int, default=3)
    args.add_argument("--only", default="")
    options = args.parse_args()
    cases = [c for c in CASES if not options.only or re.search(options.only, c[0])]
    times = {tag: [] for tag, _ in cases}
    with tempfile.TemporaryDirectory() as scratch:
        for run in range(options.runs):
            for tag, claim in cases:
                target = Path(scratch, "SectorProbe.lean")
                target.write_text(HEADER + f"#kernel_time {tag} {claim}\n")
                out = subprocess.run(["lake", "env", "lean", str(target)],
                                     capture_output=True, text=True)
                found = re.search(rf"KERNEL {tag} ([0-9.]+)", out.stdout)
                if out.returncode != 0 or not found:
                    sys.stderr.write(f"{tag}: failed\n{out.stdout}{out.stderr}\n")
                    times[tag].append(float("nan"))
                else:
                    times[tag].append(float(found.group(1)))
    print("case\tmedian_ms\truns_ms")
    for tag, _ in cases:
        runs = times[tag]
        print(f"{tag}\t{statistics.median(runs):.2f}\t{','.join(f'{t:.2f}' for t in runs)}")


if __name__ == "__main__":
    main()
