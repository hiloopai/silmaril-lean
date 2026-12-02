"""Kernel cost of bit windows: packed `KBits.read` against the `List Bool` baseline.

For each case this script writes a Lean file with one `decide +kernel` fact under
`set_option maxHeartbeats H`, and finds the least passing `H` by bisection (the kernel and the
elaborator both stop with a deterministic timeout past `H * 1000` heartbeats). It also records
the wall-clock time of one run at a generous budget. Run from the repository root after
`lake build Silmaril.Prelude.Bits.Defs Silmaril.Prelude.Bytes.Elab.Defs`:

    python3 -I benchmarks/kernel-bits/bench.py [max-heartbeats]

Both sides of every fact are computed by the kernel from two differently shaped trees holding
the same bits (`hello` as built, and a rope cut at an unaligned bit offset), so there are no
literals to elaborate and a wrong implementation fails the check.
"""

import os
import subprocess
import sys
import tempfile
import time

ROOT = os.getcwd()
HELLO = os.path.join(ROOT, "examples/dyn/pinned/hello-gcc")
BITS = os.path.getsize(HELLO) * 8
CAP = int(sys.argv[1]) if len(sys.argv) > 1 else 400000

HEADER = """module
public import Silmaril.Prelude.Bits.Defs
public import Silmaril.Prelude.Bytes.Elab.Defs
open Silmaril Silmaril.KBits
@[expose] public section
kbytes_def hello from_file "{hello}"
noncomputable def helloBits : KBits := ofKBytes hello
/-- The same bits as `helloBits`, as a rope cut at an unaligned bit offset. -/
noncomputable def ropeBits : KBits :=
  helloBits.slice 0 40001 ++ helloBits.slice 40001 ({bits} - 40001)
"""

def fact(route, off, w):
    if route == "control":
        return "True"
    if route == "packed":
        return f"helloBits.read {off} {w} = ropeBits.read {off} {w}"
    return (f"(helloBits.toList.drop {off}).take {w} = "
            f"(ropeBits.toList.drop {off}).take {w}")

def run(route, off, w, hb, tmp):
    path = os.path.join(tmp, "Case.lean")
    with open(path, "w") as f:
        f.write(HEADER.format(hello=HELLO, bits=BITS))
        f.write(f"set_option maxHeartbeats {hb} in\n")
        f.write(f"theorem case : {fact(route, off, w)} := by decide +kernel\n")
    t = time.time()
    r = subprocess.run(["lake", "env", "lean", path], capture_output=True, text=True)
    ok = r.returncode == 0 and "error" not in r.stdout
    return ok, time.time() - t

def least(route, off, w, tmp):
    ok, secs = run(route, off, w, CAP, tmp)
    if not ok:
        return None, secs
    lo, hi = 0, CAP
    while hi - lo > max(1, hi // 50):  # 2% resolution
        mid = (lo + hi) // 2
        if run(route, off, w, mid, tmp)[0]:
            hi = mid
        else:
            lo = mid
    return hi, secs

CASES = [
    # (name, off, w): seam = the 4096-byte leaf boundary at bit 32768.
    ("aligned, inside a leaf", 8 * 64, 8 * 56),
    ("unaligned, inside a leaf", 8 * 64 + 3, 8 * 56),
    ("unaligned across the leaf seam", 32768 - 13, 40),
    ("unaligned across the leaf seam", 32768 - 2045, 4096),
    ("unaligned across the leaf seam", 32768 - 16381, 32768),
    ("unaligned, whole file but 3 bits", 3, BITS - 3),
]

def main():
    print("case\toff\tw\troute\tleast maxHeartbeats\tseconds at cap")
    with tempfile.TemporaryDirectory() as tmp:
        # Start-up, imports and `kbytes_def` of the file, with a trivial fact.
        hb, secs = least("control", 0, 0, tmp)
        print(f"control (start-up)\t-\t-\tcontrol\t{hb}\t{secs:.2f}", flush=True)
        for name, off, w in CASES:
            for route in ("packed", "list"):
                hb, secs = least(route, off, w, tmp)
                cell = str(hb) if hb is not None else f"> {CAP} (timeout)"
                print(f"{name}\t{off}\t{w}\t{route}\t{cell}\t{secs:.2f}", flush=True)

if __name__ == "__main__":
    main()
