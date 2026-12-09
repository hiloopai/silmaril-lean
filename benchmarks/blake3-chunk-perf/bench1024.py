#!/usr/bin/env python3
"""Head-to-head kernel benchmark: the typed `Chunk1024` entry points vs #6961's `Swar.chunkOutputNat … 1024`.

Both backends check the same equation (same chunk value, counter, root flag and expected output
from the independent Python reference in `../blake3-kernel/bench.py`) in the same `lean` process.
Cases are interleaved: each repetition alternates the backend order, so drift in the machine
affects both. The kernel-only harness is `../blake3-kernel/Harness.lean` (`decide` mode).

Cases: test pattern and seeded random bytes; chaining value with counter 5 and with a counter
above 2^32; singleton ROOT (counter 0, a real one-chunk hash).

Backends:
* `lib`: #6961's `Swar.chunkOutputNat root chunk 1024 v`;
* already-materialized inputs (the value is a literal of the type in the checked statement):
  `compress1024` (one `Nat`), `compress1024Sectors` (two `Sector` literals), `compress1024Page`,
  `compress1024Words32` (32 `O256` literals), `compress1024Tree` (`WordTree` literal),
  `compress1024Blocks` (`Vector (O256 × O256) 16` literal), `compress1024Words` (`Vector O256 32`);
* the same for `compress1024Lines16` (sixteen `CacheLine` literals) and `compress1024Lines`
  (`Vector CacheLine 16`);
* `const:` rows read the input from a constant declared (and checked) once before the timed
  checks: the representation already exists, and only the access and hashing are timed;
* `build:` rows also construct the input inside the check (lines from the `Nat`, from adjacent
  `O256` pairs with `CacheLine.ofHalves`, from sixteen 64-byte lists with `CacheLine.ofListLE?`): a page from the `Nat`
  (`Blake3Page.ofNatWrap`), words from the `Nat`, a page or a `Nat` from a 1024-byte `List UInt8`
  literal. Subtracting the matching materialized row gives the conversion cost.

`--backends` selects a subset (default: all).

    lake build Silmaril.Crypto.Blake3.Chunk1024.Defs
    python3 -I benchmarks/blake3-chunk-perf/bench1024.py [--runs 10] [--reps 4]

Prints one TSV row per (repetition, case, backend), then pooled medians and the ratio.
"""

import argparse
import importlib.util
import os
import random
import statistics
import subprocess
import sys
import tempfile

sys.set_int_max_str_digits(0)
HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.dirname(os.path.dirname(HERE))
KDIR = os.path.join(REPO, "benchmarks", "blake3-kernel")
_spec = importlib.util.spec_from_file_location("blake3_kernel_bench", os.path.join(KDIR, "bench.py"))
ref = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(ref)

def bv(x):
    return f"{x:#x}#256"


def words(v):
    return [(v >> (256 * k)) % 2 ** 256 for k in range(32)]


def tree(ws, lo=0, depth=5):
    if depth == 0:
        return bv(ws[lo])
    return f"({tree(ws, lo, depth - 1)}, {tree(ws, lo + 2 ** (depth - 1), depth - 1)})"


def sec(x):
    return f"(Sector.ofNatLt {x} (by decide))"


CONST = {}  # filled in main: backends reading checked constants


def lines(v):
    return [(v >> (512 * t)) % 2 ** 512 for t in range(16)]


def line(x):
    return f"(CacheLine.ofNatLt {x} (by decide))"


def blist64(x):
    return "([" + ", ".join(str(b) for b in x.to_bytes(64, "little")) + "] : List UInt8)"


def blist(v):
    return "[" + ", ".join(str(b) for b in v.to_bytes(1024, "little")) + "]"


BACKENDS = {
    "lib Swar.chunkOutputNat": lambda r, c, v: f"Swar.chunkOutputNat {r} {c} 1024 {v}",
    "compress1024 (Nat)": lambda r, c, v: f"Chunk1024.compress1024 {r} {c} {v}",
    "compress1024Packed (Packed8192 literal)": lambda r, c, v: f"Chunk1024.compress1024Packed {r} {c} (PackedNat.ofNatLt {v} (by decide))",
    "compress1024Div (/ %)": lambda r, c, v: f"Chunk1024.compress1024Div {r} {c} {v}",
    "extract: shift+mask (slice)": lambda r, c, v: f"X.slice {r} {c} {v}",
    "extract: / only": lambda r, c, v: f"X.divOnly {r} {c} {v}",
    "extract: / % by literal numerals": lambda r, c, v: f"X.divLit {r} {c} {v}",
    "extract: peel (r >>> 512 chain)": lambda r, c, v: f"X.peel {r} {c} {v}",
    "extract: balanced split": lambda r, c, v: f"X.balanced {r} {c} {v}",
    "build: Packed8192 from page (toPacked)": lambda r, c, v: f"Chunk1024.compress1024Packed {r} {c} (Blake3Page.toPacked ⟨{sec(v % 2 ** 4096)}, {sec(v >> 4096)}⟩)",
    "build: Packed8192 from two sectors (ofSectors)": lambda r, c, v: f"Chunk1024.compress1024Packed {r} {c} (Packed8192.ofSectors {sec(v % 2 ** 4096)} {sec(v >> 4096)})",
    "build: Packed8192 from 1024-byte List (ofListLEWrap)": lambda r, c, v: f"Chunk1024.compress1024Packed {r} {c} (PackedNat.ofListLEWrap {blist(v)})",
    "compress1024Sectors": lambda r, c, v: f"Chunk1024.compress1024Sectors {r} {c} {sec(v % 2 ** 4096)} {sec(v >> 4096)}",
    "compress1024Page": lambda r, c, v: f"Chunk1024.compress1024Page {r} {c} ⟨{sec(v % 2 ** 4096)}, {sec(v >> 4096)}⟩",
    "compress1024Words32": lambda r, c, v: f"Chunk1024.compress1024Words32 {r} {c} " + " ".join(bv(w) for w in words(v)),
    "compress1024Tree": lambda r, c, v: f"Chunk1024.compress1024Tree {r} {c} {tree(words(v))}",
    "compress1024Blocks": lambda r, c, v: f"Chunk1024.compress1024Blocks {r} {c} #v[" + ", ".join(
        f"({bv(words(v)[2 * i])}, {bv(words(v)[2 * i + 1])})" for i in range(16)) + "]",
    "compress1024Words": lambda r, c, v: f"Chunk1024.compress1024Words {r} {c} #v[" + ", ".join(bv(w) for w in words(v)) + "]",
    "compress1024Lines16": lambda r, c, v: f"Chunk1024.compress1024Lines16 {r} {c} " + " ".join(line(x) for x in lines(v)),
    "compress1024Lines16 (ofNatWrap literals)": lambda r, c, v: f"Chunk1024.compress1024Lines16 {r} {c} " + " ".join(f"(CacheLine.ofNatWrap {x})" for x in lines(v)),
    "compress1024Sectors (ofNatWrap literals)": lambda r, c, v: f"Chunk1024.compress1024Sectors {r} {c} (Sector.ofNatWrap {v % 2 ** 4096}) (Sector.ofNatWrap {v >> 4096})",
    "compress1024Lines": lambda r, c, v: f"Chunk1024.compress1024Lines {r} {c} #v[" + ", ".join(line(x) for x in lines(v)) + "]",
    "build: lines from Nat": lambda r, c, v: f"Chunk1024.compress1024Lines {r} {c} (linesOfNat {v})",
    "build: lines from words (ofHalves)": lambda r, c, v: f"Chunk1024.compress1024Lines16 {r} {c} " + " ".join(
        f"(CacheLine.ofHalves {bv(words(v)[2 * i])} {bv(words(v)[2 * i + 1])})" for i in range(16)),
    "build: lines from 64-byte lists (ofListLE?)": lambda r, c, v: f"Chunk1024.compress1024Lines {r} {c} #v[" + ", ".join(
        f"((CacheLine.ofListLE? {blist64(x)}).getD default)" for x in lines(v)) + "]",
    "build: page from Nat (ofNatWrap)": lambda r, c, v: f"Chunk1024.compress1024Page {r} {c} (Blake3Page.ofNatWrap {v})",
    "build: words from Nat": lambda r, c, v: f"Chunk1024.compress1024Words {r} {c} (wordsOfNat {v})",
    "build: page from List UInt8": lambda r, c, v: f"(Blake3Page.ofList? ({blist(v)} : List UInt8)).elim 0 (Chunk1024.compress1024Page {r} {c})",
    "build: Nat from List UInt8 (leVal)": lambda r, c, v: f"Chunk1024.compress1024 {r} {c} (KBytes.leVal ({blist(v)} : List UInt8))",
}


def cases():
    pat, rnd = ref.pattern(1024, 0), random.Random(9).randbytes(1024)
    for kind, data in (("pattern", pat), ("random", rnd)):
        for label, root, ctr in (("CV ctr=5", False, 5), ("CV ctr=2^32+0x23456789", False, 0x123456789),
                                 ("ROOT ctr=0", True, 0)):
            yield f"{kind} {label}", root, ctr, data


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("--runs", type=int, default=10, help="kernel checks per case and repetition")
    p.add_argument("--reps", type=int, default=4, help="interleaved repetitions (order alternates)")
    p.add_argument("--backends", nargs="*", default=None, help="subset of backend names")
    args = p.parse_args()
    harness = open(os.path.join(KDIR, "Harness.lean")).read().replace("import Lean\n", "")
    src = ("import Lean\nimport Silmaril.Crypto.Blake3.Swar.Defs\nimport Silmaril.Crypto.Blake3.Chunk1024.Defs\n"
           + "import Silmaril.Prelude.PackedNat.Bytes.Defs\nimport Silmaril.Prelude.PackedNat.Sector.Defs\n"
           + harness + "\nopen Silmaril Silmaril.Crypto.Blake3\nset_option maxHeartbeats 0\n"
           + "set_option maxRecDepth 100000\nset_option exponentiation.threshold 8192\n"
           + open(os.path.join(HERE, "Extract1024.lean")).read() + "\n"
           + "def linesOfNat (v : Nat) : Vector CacheLine 16 :=\n"
           + "  ⟨((List.range 16).map fun t => CacheLine.ofNatWrap (Nat.shiftRight v (512 * t))).toArray, by simp⟩\n"
           + "def wordsOfNat (v : Nat) : Vector O256 32 :=\n"
           + "  ⟨((List.range 32).map fun k => BitVec.ofNat 256 (Nat.shiftRight v (256 * k))).toArray, by simp⟩\n")
    names = args.backends or (list(BACKENDS) + ["const: Nat (compress1024)", "const: Packed8192 (compress1024Packed)",
        "const: Packed8192 split to sectors (compress1024Split)", "const: Nat (compress1024Div)", "const: Blake3Page",
        "const: Vector O256 32", "const: Vector CacheLine 16", "const: 16 CacheLine args"])
    # Already-packed inputs as checked constants (one per input value): the checks below only
    # reference them, so their literals and range proofs are checked once, at declaration.
    seen = {}
    for label, root, ctr, data in cases():
        v = int.from_bytes(data, "little")
        if v in seen:
            continue
        k = seen[v] = f"in{len(seen)}"
        src += f"def {k}Nat : Nat := {v}\n"
        src += f"def {k}Packed : Packed8192 := PackedNat.ofNatLt {v} (by decide)\n"
        src += f"def {k}Page : Blake3Page := ⟨{sec(v % 2 ** 4096)}, {sec(v >> 4096)}⟩\n"
        src += f"def {k}Words : Vector O256 32 := #v[" + ", ".join(bv(w) for w in words(v)) + "]\n"
        src += f"def {k}Lines : Vector CacheLine 16 := #v[" + ", ".join(line(x) for x in lines(v)) + "]\n"
        for t, x in enumerate(lines(v)):
            src += f"def {k}L{t} : CacheLine := {line(x)}\n"
    CONST.update({
        "const: Nat (compress1024)": lambda r, c, v: f"Chunk1024.compress1024 {r} {c} {seen[v]}Nat",
        "const: Packed8192 (compress1024Packed)": lambda r, c, v: f"Chunk1024.compress1024Packed {r} {c} {seen[v]}Packed",
        "const: Packed8192 split to sectors (compress1024Split)": lambda r, c, v: f"Chunk1024.compress1024Split {r} {c} {seen[v]}Packed",
        "const: Nat (compress1024Div)": lambda r, c, v: f"Chunk1024.compress1024Div {r} {c} {seen[v]}Nat",
        "const: Blake3Page": lambda r, c, v: f"Chunk1024.compress1024Page {r} {c} {seen[v]}Page",
        "const: Vector O256 32": lambda r, c, v: f"Chunk1024.compress1024Words {r} {c} {seen[v]}Words",
        "const: Vector CacheLine 16": lambda r, c, v: f"Chunk1024.compress1024Lines {r} {c} {seen[v]}Lines",
        "const: 16 CacheLine args": lambda r, c, v: f"Chunk1024.compress1024Lines16 {r} {c} " + " ".join(
            f"{seen[v]}L{t}" for t in range(16)),
    })
    for rep in range(args.reps):
        for label, root, ctr, data in cases():
            v = int.from_bytes(data, "little")
            exp = ref.pack(ref.chunk_output(ctr, data, root))
            rs = "true" if root else "false"
            for name in (names if rep % 2 == 0 else names[::-1]):
                src += f'#kbench "{rep}\\t{label}\\t{name}" decide {args.runs} : {(BACKENDS.get(name) or CONST[name])(rs, ctr, v)} = {exp}\n'
    with tempfile.TemporaryDirectory() as tmp:
        path = os.path.join(tmp, "Bench1024.lean")
        open(path, "w").write(src)
        res = subprocess.run(["lake", "env", "lean", path], cwd=REPO, capture_output=True, text=True)
    print(ref.environment())
    print("rep\tcase\tbackend\tmode\tmedian_ms\tmin_ms\theartbeats_k\truns_ms")
    rows = []
    out_lines = res.stdout.splitlines()
    for i, out_line in enumerate(out_lines):
        if "KBENCH\t" in out_line:
            row = out_line.split("KBENCH\t", 1)[1]
            j = i
            while "]" not in row and j + 1 < len(out_lines):  # the run list may wrap
                j += 1
                row += " " + out_lines[j].strip()
            print(row)
            rows.append(row.split("\t"))
    if res.returncode != 0 or any("error" in l for l in res.stdout.splitlines()):
        print(res.stdout[-3000:] + res.stderr[-2000:], file=sys.stderr)
        sys.exit(1)
    # Pooled: all individual runs of a (case, backend) across repetitions.
    print("\n# pooled over repetitions: case\tbackend\tmedian_ms\tmin_ms\tmax_ms\theartbeats_k")
    pooled = {}
    for rep, case, backend, _mode, _med, _mn, hb, runs in rows:
        vals = [float(x) for x in runs.strip("[]").split(",")]
        pooled.setdefault((case, backend), ([], hb))[0].extend(vals)
    for (case, backend), (vals, hb) in pooled.items():
        print(f"# {case}\t{backend}\t{statistics.median(vals):.2f}\t{min(vals):.2f}\t{max(vals):.2f}\t{hb}")
    print("\n# ratio to lib (pooled medians): case\tbackend\tratio\t[per-repetition range]")
    for label, *_ in cases():
        lib = statistics.median(pooled[(label, names[0])][0])
        for name in names[1:]:
            new = statistics.median(pooled[(label, name)][0])
            per = []
            for rep in range(args.reps):
                m = {r[2]: float(r[4]) for r in rows if r[0] == str(rep) and r[1] == label}
                per.append(m[names[0]] / m[name])
            print(f"# {label}\t{name}\t{lib / new:.2f}x\t[{min(per):.2f}x, {max(per):.2f}x]")


if __name__ == "__main__":
    main()
