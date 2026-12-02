#!/usr/bin/env python3
"""Kernel time of page → CV and paged hashing versus the byte-list specification; run from the
repository root.

Each case is a claim `lhs = value`, where `value` is a literal computed beforehand by `#eval`. The
claim is checked as the theorem `of_decide_eq_true _ _ (Eq.refl true)` (the proof `decide +kernel`
produces). The timer covers only the `addDecl` call, that is, kernel type checking. Usage:

    lake build Silmaril.Crypto.Blake3.Page.Paged.Thms
    python3 -I benchmarks/blake3-page/bench.py [--runs N] [--only REGEX]
"""
import argparse
import re
import statistics
import subprocess
import sys
import tempfile
from pathlib import Path


def page_value(k):
    return sum(((1024 * k + i) % 251) << (8 * i) for i in range(1024))


HEADER = """import Lean.Elab.Tactic
import Silmaril.Crypto.Blake3.Page.Paged.Thms
open Silmaril Silmaril.Crypto.Blake3 Lean Elab Term Meta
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

def input (n : Nat) : Bytes := (List.range n).map fun i => UInt8.ofNat (i % 251)
/-- Page `k` of the official test input, built from a 1024-element list. -/
def pageL (k : Nat) : Blake3Page :=
  Blake3Page.ofNatWrap (KBytes.leVal ((List.range 1024).map fun i => UInt8.ofNat ((1024 * k + i) % 251)))
/-- A cheap stand-in compression (reads cv, all block words, counter, length and flags). -/
def mock (input : Input) : CV :=
  let b := input.block
  let s := input.counter.toUInt32 + input.blockLen + input.flags
  #v[input.cv[0] ^^^ b[0] ^^^ b[8] + s, input.cv[1] ^^^ b[1] ^^^ b[9], input.cv[2] ^^^ b[2] ^^^ b[10],
    input.cv[3] ^^^ b[3] ^^^ b[11], input.cv[4] ^^^ b[4] ^^^ b[12], input.cv[5] ^^^ b[5] ^^^ b[13],
    input.cv[6] ^^^ b[6] ^^^ b[14], input.cv[7] ^^^ b[7] ^^^ b[15]]
"""
for k in range(3):
    HEADER += f"/-- `pageL {k}` as a numeral. -/\ndef pageN{k} : Blake3Page := Blake3Page.ofNatWrap {page_value(k)}\n"

# (tag, left-hand side : Nat). The right-hand side is the `#eval` value of the left-hand side.
D = "KBytes.leVal"  # a digest as one number
CASES = [
    # Building a page.
    ("build_page_list", "(pageL 0).toNat % 1000003"),
    ("build_page_numeral", "pageN0.toNat % 1000003"),
    # Input preparation only: a cheap stand-in compression, so only bytes/numbers → blocks is timed.
    ("prep_spec_list", "(chunkOutput mock false ⟨0, input 1024⟩).toO256.toNat"),
    ("prep_spec_page_numeral", "(chunkOutput mock false ⟨0, pageN0.toListLE⟩).toO256.toNat"),
    ("prep_page_list", "(pageOutput mock false 0 (pageL 0)).toO256.toNat"),
    ("prep_page_numeral", "(pageOutput mock false 0 pageN0).toO256.toNat"),
    # One page → CV.
    ("cv_spec32_list", "(chunkCV compress32 ⟨0, input 1024⟩).toNat"),
    ("cv_numeric32_numeral", "(pageCV compress32 0 pageN0).toNat"),
    ("cv_numeric_swarbackend_numeral", "(pageCV Swar.compressSwar 0 pageN0).toNat"),
    ("cv_swar_bytes_list", "(Swar.chunkCVSwar ⟨0, input 1024⟩).toNat"),
    ("cv_swar_page_list", "(Swar.pageCVSwar 0 (pageL 0)).toNat"),
    ("cv_swar_page_numeral", "(Swar.pageCVSwar 0 pageN0).toNat"),
    # End to end.
    ("hash1025_spec32_list", f"{D} (hashFold compress32 (input 1025))"),
    ("hash1025_swar_bytes_list", f"{D} (Swar.hashSwar (input 1025))"),
    ("hash1025_paged_swar_numeral", f"{D} (PagedInput.ofPagesTail 0 [pageN0] [UInt8.ofNat 20]).hashSwar"),
    ("hash3072_spec32_list", f"{D} (hashFold compress32 (input 3072))"),
    ("hash3072_paged32_list", f"{D} ((PagedInput.ofPages 0 [pageL 0, pageL 1, pageL 2]).hash compress32)"),
    ("hash3072_swar_bytes_list", f"{D} (Swar.hashSwar (input 3072))"),
    ("hash3072_paged_swar_list", f"{D} (PagedInput.ofPages 0 [pageL 0, pageL 1, pageL 2]).hashSwar"),
    ("hash3072_paged_swar_numeral", f"{D} (PagedInput.ofPages 0 [pageN0, pageN1, pageN2]).hashSwar"),
    ("hash3072_pagedbytes_swar_list", f"{D} (PagedBytes.ofBytes (input 3072) : PagedBytes Blake3Page).blake3HashSwar"),
    ("hash16384_swar_bytes_list", f"{D} (Swar.hashSwar (input 16384))"),
    ("hash16384_paged_swar_list", f"{D} (PagedInput.ofPages 0 ((List.range 16).map pageL)).hashSwar"),
]


def lean(source, scratch):
    target = Path(scratch, "PageProbe.lean")
    target.write_text(source)
    return subprocess.run(["lake", "env", "lean", str(target)], capture_output=True, text=True)


def main():
    args = argparse.ArgumentParser()
    args.add_argument("--runs", type=int, default=3)
    args.add_argument("--only", default="")
    options = args.parse_args()
    cases = [c for c in CASES if not options.only or re.search(options.only, c[0])]
    with tempfile.TemporaryDirectory() as scratch:
        # Compiled `#eval` of every left-hand side, to state each claim against a literal.
        probe = HEADER + "".join(f"#eval IO.println s!\"VALUE {tag} {{toString (({lhs}) : Nat)}}\"\n"
                                 for tag, lhs in cases)
        out = lean(probe, scratch)
        values = dict(re.findall(r"^VALUE (\w+) ([0-9]+)$", out.stdout, re.M))
        missing = [tag for tag, _ in cases if tag not in values]
        if missing:
            sys.exit(f"no value for {missing}\n{out.stdout}{out.stderr}")
        times = {tag: [] for tag, _ in cases}
        for _ in range(options.runs):
            for tag, lhs in cases:
                out = lean(HEADER + f"#kernel_time {tag} ({lhs}) = {values[tag]}\n", scratch)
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
