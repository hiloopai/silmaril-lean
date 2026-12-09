#!/usr/bin/env python3
"""Kernel benchmarks: BLAKE3 specification `compress32` vs the SWAR backend and alternatives.

Generates one Lean file (Harness.lean + Candidates.lean + the cases below), runs it with
`lake env lean`, and prints one TSV row per case. Every case is an equation `lhs = rhs` whose
right-hand side comes from the independent Python reference below (checked against the official
BLAKE3 vectors at start-up), so a wrong backend fails the kernel check instead of timing.

Usage (from the repository root, after `lake build Silmaril.Crypto.Blake3.Swar.Thms`):

    python3 -I benchmarks/blake3-kernel/bench.py [--runs 5] [--spec-hash-max 4096] [--groups ...]
"""

import argparse
import os
import platform
import re
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.dirname(os.path.dirname(HERE))

# --- Reference BLAKE3 (from the specification document; independent of the Lean code) ---------

IV = [0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A, 0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19]
PERM = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8]
CHUNK_START, CHUNK_END, PARENT, ROOT = 1, 2, 4, 8
M32 = 0xFFFFFFFF


def rotr(x, n):
    return ((x >> n) | (x << (32 - n))) & M32


def g(s, a, b, c, d, mx, my):
    s[a] = (s[a] + s[b] + mx) & M32
    s[d] = rotr(s[d] ^ s[a], 16)
    s[c] = (s[c] + s[d]) & M32
    s[b] = rotr(s[b] ^ s[c], 12)
    s[a] = (s[a] + s[b] + my) & M32
    s[d] = rotr(s[d] ^ s[a], 8)
    s[c] = (s[c] + s[d]) & M32
    s[b] = rotr(s[b] ^ s[c], 7)


def compress(cv, m, counter, block_len, flags):
    s = list(cv) + IV[:4] + [counter & M32, (counter >> 32) & M32, block_len & M32, flags & M32]
    m = list(m)
    for r in range(7):
        g(s, 0, 4, 8, 12, m[0], m[1]); g(s, 1, 5, 9, 13, m[2], m[3])
        g(s, 2, 6, 10, 14, m[4], m[5]); g(s, 3, 7, 11, 15, m[6], m[7])
        g(s, 0, 5, 10, 15, m[8], m[9]); g(s, 1, 6, 11, 12, m[10], m[11])
        g(s, 2, 7, 8, 13, m[12], m[13]); g(s, 3, 4, 9, 14, m[14], m[15])
        m = [m[p] for p in PERM]
    return [s[i] ^ s[i + 8] for i in range(8)]


def words(b, n):
    b = b + bytes(4 * n - len(b))
    return [int.from_bytes(b[4 * i:4 * i + 4], "little") for i in range(n)]


def chunk_output(index, data, root):
    cv = IV
    blocks = [data[i:i + 64] for i in range(0, len(data), 64)] or [b""]
    for k, blk in enumerate(blocks):
        flags = (CHUNK_START if k == 0 else 0) | (CHUNK_END if k == len(blocks) - 1 else 0)
        last = k == len(blocks) - 1
        if root and last:
            flags |= ROOT
        cv = compress(cv, words(blk, 16), 0 if (root and last) else index, len(blk), flags)
    return cv


def parent_output(left, right, root):
    return compress(IV, left + right, 0, 64, PARENT | (ROOT if root else 0))


def left_len(n):
    p = 1
    while 2 * p < n:
        p *= 2
    return p


def subtree_cv(chunks, first):
    if len(chunks) == 1:
        return chunk_output(first, chunks[0], False)
    k = left_len(len(chunks))
    return parent_output(subtree_cv(chunks[:k], first), subtree_cv(chunks[k:], first + k), False)


def blake3(data):
    chunks = [data[i:i + 1024] for i in range(0, len(data), 1024)] or [b""]
    if len(chunks) == 1:
        out = chunk_output(0, chunks[0], True)
    else:
        k = left_len(len(chunks))
        out = parent_output(subtree_cv(chunks[:k], 0), subtree_cv(chunks[k:], k), True)
    return b"".join(w.to_bytes(4, "little") for w in out)


def pattern(n, start=0):
    return bytes((start + i) % 251 for i in range(n))


assert blake3(pattern(0)).hex() == "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262"
assert blake3(pattern(2049)).hex() == "5f4d72f40d7a5f82b15ca2b2e44b1de3c2ef86c426c95c1af0b6879522563030"

# --- Lean literals -----------------------------------------------------------------------------


def pack(ws):
    return sum(w << (32 * i) for i, w in enumerate(ws))


def vec(ws):
    return "#v[" + ", ".join(str(w) for w in ws) + "]"


def bv(ws, width):
    return f"{pack(ws):#x}#{width}"


def blist(data):
    return "[" + ", ".join(str(b) for b in data) + "]"


def lcg(s):
    return (s * 6364136223846793005 + 1442695040888963407) % 2 ** 64


def rand_words(seed, n):
    out, s = [], seed
    for _ in range(n):
        s = lcg(s)
        out.append(s >> 32)
    return out


# --- Cases -------------------------------------------------------------------------------------


def cases(args):
    """(group, label, kernel statement, runs, `#eval` statement or None). The `#eval` statement
    mentions a runtime `s : Nat` (always 0) so that the compiler cannot evaluate it ahead of time."""
    out = []
    r = args.runs

    # One compression: every field random (counter uses all 64 bits, flags and length all 32).
    cv, blk = rand_words(1, 8), rand_words(2, 16)
    counter, blen, flags = (lcg(3) << 0) % 2 ** 64, rand_words(4, 1)[0], rand_words(5, 1)[0]
    o = compress(cv, blk, counter, blen, flags)
    inp = f"⟨{vec(cv)}, {vec(blk)}, {counter}, {blen}, {flags}⟩"
    inp_s = f"⟨{vec(cv)}, {vec(blk)}, UInt64.ofNat ({counter} + s), {blen}, {flags}⟩"
    nat = f"{pack(cv)} {pack(blk)} {counter} {blen} {flags}"
    nat_s = f"{pack(cv)} {pack(blk)} ({counter} + s) {blen} {flags}"
    out += [
        ("compress", "spec compress32 (Input)", f"compress32 {inp} = {vec(o)}", 1,
         f"compress32 {inp_s} = {vec(o)}"),
        ("compress", "compressSwar (Input, drop-in)", f"Swar.compressSwar {inp} = {vec(o)}", r,
         f"Swar.compressSwar {inp_s} = {vec(o)}"),
        ("compress", "compressO256 (O256, BitVec 512)",
         f"Swar.compressO256 {bv(cv, 256)} {bv(blk, 512)} {counter} {blen} {flags} = {bv(o, 256)}", r,
         f"Swar.compressO256 {bv(cv, 256)} {bv(blk, 512)} (UInt64.ofNat ({counter} + s)) {blen} {flags} = {bv(o, 256)}"),
        ("compress", "compressNat (packed Nat)", f"Swar.compressNat {nat} = {pack(o)}", r,
         f"Swar.compressNat {nat_s} = {pack(o)}"),
        ("compress", "candidate Scalar (instances)", f"Candidates.Scalar.compress {nat} = {pack(o)}", r,
         f"Candidates.Scalar.compress {nat_s} = {pack(o)}"),
        ("compress", "candidate ScalarPrim", f"Candidates.ScalarPrim.compress {nat} = {pack(o)}", r,
         f"Candidates.ScalarPrim.compress {nat_s} = {pack(o)}"),
        ("compress", "candidate SwarInst (instances)", f"Candidates.SwarInst.compress {nat} = {pack(o)}", r,
         f"Candidates.SwarInst.compress {nat_s} = {pack(o)}"),
    ]

    # One parent compression on O256 chaining values.
    lw, rw = rand_words(6, 8), rand_words(7, 8)
    po = parent_output(lw, rw, False)
    ls = f"({bv(lw, 256)} + BitVec.ofNat 256 s)"
    out += [
        ("parent", "spec parentCV compress32", f"parentCV compress32 {bv(lw, 256)} {bv(rw, 256)} = {bv(po, 256)}", 1,
         f"parentCV compress32 {ls} {bv(rw, 256)} = {bv(po, 256)}"),
        ("parent", "parentCV compressSwar", f"parentCV Swar.compressSwar {bv(lw, 256)} {bv(rw, 256)} = {bv(po, 256)}", r,
         f"parentCV Swar.compressSwar {ls} {bv(rw, 256)} = {bv(po, 256)}"),
        ("parent", "parentCVSwar", f"Swar.parentCVSwar {bv(lw, 256)} {bv(rw, 256)} = {bv(po, 256)}", r,
         f"Swar.parentCVSwar {ls} {bv(rw, 256)} = {bv(po, 256)}"),
        ("parent", "parentNat", f"Swar.parentNat false {pack(lw)} {pack(rw)} = {pack(po)}", r,
         f"Swar.parentNat false ({pack(lw)} + s) {pack(rw)} = {pack(po)}"),
    ]

    # One full chunk (16 compressions), chunk index 5, bytes as a literal list or a KBytes leaf.
    data = pattern(1024, 17)
    co = chunk_output(5, data, False)
    chunk = f"⟨5, {blist(data)}⟩"
    chunk_s = f"⟨5 + s, {blist(data)}⟩"
    out += [
        ("chunk", "spec chunkCV compress32 (List)", f"chunkCV compress32 {chunk} = {bv(co, 256)}", 1,
         f"chunkCV compress32 {chunk_s} = {bv(co, 256)}"),
        ("chunk", "chunkCV compressSwar (List)", f"chunkCV Swar.compressSwar {chunk} = {bv(co, 256)}", r,
         f"chunkCV Swar.compressSwar {chunk_s} = {bv(co, 256)}"),
        ("chunk", "chunkCVSwar (List)", f"Swar.chunkCVSwar {chunk} = {bv(co, 256)}", r,
         f"Swar.chunkCVSwar {chunk_s} = {bv(co, 256)}"),
        ("chunk", "chunkOutputNat (leaf Nat)",
         f"Swar.chunkOutputNat false 5 1024 {int.from_bytes(data, 'little')} = {pack(co)}", r,
         f"Swar.chunkOutputNat false (5 + s) 1024 {int.from_bytes(data, 'little')} = {pack(co)}"),
    ]

    # A 4 KiB page (4 chunks, 67 compressions) to its non-root chaining value.
    page = pattern(4096, 3)
    chunks = [page[1024 * i:1024 * (i + 1)] for i in range(4)]
    pg = subtree_cv(chunks, 8)
    leaves = " ".join(str(int.from_bytes(c, "little")) for c in chunks)
    out += [
        ("page", "spec fold compress32 (List)",
         f"(chunkTree 1024 8 {blist(page)}).fold (chunkCV compress32) (parentCV compress32) = {bv(pg, 256)}", 1,
         f"(chunkTree 1024 (8 + s) {blist(page)}).fold (chunkCV compress32) (parentCV compress32) = {bv(pg, 256)}"),
        ("page", "fold Swar O256 (List)",
         f"(chunkTree 1024 8 {blist(page)}).fold Swar.chunkCVSwar Swar.parentCVSwar = {bv(pg, 256)}", r,
         f"(chunkTree 1024 (8 + s) {blist(page)}).fold Swar.chunkCVSwar Swar.parentCVSwar = {bv(pg, 256)}"),
        ("page", "page4 leaves (Nat)", f"page4 8 {leaves} = {pack(pg)}", r, f"page4 (8 + s) {leaves} = {pack(pg)}"),
        ("page", "candidate Many page4 leaves (Nat)", f"Candidates.Many.page4 8 {leaves} = {pack(pg)}", r,
         f"Candidates.Many.page4 (8 + s) {leaves} = {pack(pg)}"),
    ]
    # Sixteen 1 KiB chunks (a 16 KiB run) to their chaining values, one chain at a time vs all at once.
    run = pattern(16384, 5)
    rchunks = [run[1024 * i:1024 * (i + 1)] for i in range(16)]
    rvals = [int.from_bytes(c, "little") for c in rchunks]
    rcvs = "[" + ", ".join(str(pack(chunk_output(40 + i, c, False))) for i, c in enumerate(rchunks)) + "]"
    rlist = "[" + ", ".join(str(v) for v in rvals) + "]"
    out += [
        ("page", "16 chunkOutputNat leaves (Nat)",
         f"({rlist}).zipIdx.map (fun (v, j) => Swar.chunkOutputNat false (40 + j) 1024 v) = {rcvs}", r,
         f"({rlist}).zipIdx.map (fun (v, j) => Swar.chunkOutputNat false (40 + s + j) 1024 v) = {rcvs}"),
        ("page", "candidate Many 16 chunks (Nat)", f"Candidates.Many.chunkCVs 40 {rlist} = {rcvs}", r,
         f"Candidates.Many.chunkCVs (40 + s) {rlist} = {rcvs}"),
    ]

    # Whole hashes; the input list is built in the kernel by `input n` for every backend.
    for n in args.hash_sizes:
        d = blist(blake3(pattern(n)))
        out.append(("hash", f"input {n} (list only)", f"(input {n}).length = {n}", 1,
                    f"(input ({n} + s)).length = {n}"))
        if n <= args.spec_hash_max:
            out.append(("hash", f"spec hashFold compress32 {n}", f"hashFold compress32 (input {n}) = {d}", 1,
                        f"hashFold compress32 (input ({n} + s)) = {d}"))
            out.append(("hash", f"hashFold compressSwar {n}", f"hashFold Swar.compressSwar (input {n}) = {d}", 1,
                        f"hashFold Swar.compressSwar (input ({n} + s)) = {d}"))
        out.append(("hash", f"hashSwar {n}", f"Swar.hashSwar (input {n}) = {d}", 1,
                    f"Swar.hashSwar (input ({n} + s)) = {d}"))
    return [c for c in out if c[0] in args.groups]


PRELUDE = """
open Silmaril Silmaril.Crypto.Blake3

def input (n : Nat) : Bytes := (List.range n).map fun i => UInt8.ofNat (i % 251)

/-- Four 1024-byte chunks (KBytes leaves) to the page chaining value. -/
def page4 (first v0 v1 v2 v3 : Nat) : Nat :=
  Swar.parentNat false
    (Swar.parentNat false (Swar.chunkOutputNat false first 1024 v0) (Swar.chunkOutputNat false (first + 1) 1024 v1))
    (Swar.parentNat false (Swar.chunkOutputNat false (first + 2) 1024 v2) (Swar.chunkOutputNat false (first + 3) 1024 v3))

set_option maxHeartbeats 0
set_option maxRecDepth 100000
"""


EVAL_TEMPLATE = """#eval show IO Unit from do
  let mut times : Array Float := #[]
  let zero ← IO.mkRef (0 : Nat)
  for _ in [0:{runs}] do
    let s ← zero.get
    let t0 ← IO.monoNanosNow
    let ok := decide ({ev})
    if !ok then throw (IO.userError "eval mismatch: {label}")
    let t1 ← IO.monoNanosNow
    times := times.push ((t1 - t0).toFloat / 1e6)
  let sorted := times.qsort (· < ·)
  IO.println s!"KBENCH\\t{group}\\t{label}\\teval\\t{{sorted[sorted.size / 2]!}}\\t{{sorted[0]!}}\\t-\\t{{times.toList}}"
"""


def lean_file(selected, modes, eval_runs):
    harness = open(os.path.join(HERE, "Harness.lean")).read()
    cands = open(os.path.join(HERE, "Candidates.lean")).read()
    lines = ["import Lean", "import Silmaril.Crypto.Blake3.Swar.Thms",
             harness.replace("import Lean\n", ""), cands, PRELUDE]
    for group, label, stmt, runs, ev in selected:
        for mode in modes:
            lines.append(f'#kbench "{group}\\t{label}" {mode} {runs} : {stmt}')
        if ev and eval_runs:
            # Interpreted `#eval` (the generated file is not compiled); `s` is 0 at run time.
            lines.append(EVAL_TEMPLATE.format(runs=eval_runs, ev=ev, group=group, label=label))
    return "\n".join(lines) + "\n"


def environment():
    info = {}
    try:
        for line in open("/proc/cpuinfo"):
            key, _, value = line.partition(":")
            info.setdefault(key.strip(), value.strip())
    except OSError:
        pass
    cpu = f"{info.get('vendor_id', '?')} family {info.get('cpu family', '?')} model {info.get('model', '?')} ({info.get('model name', '?')})"
    lean = subprocess.run(["lake", "env", "lean", "--version"], cwd=REPO, capture_output=True, text=True).stdout.strip()
    commit = subprocess.run(["git", "rev-parse", "--short", "HEAD"], cwd=REPO, capture_output=True, text=True).stdout.strip()
    return f"# commit {commit}; {lean}; {platform.system()} {platform.machine()}; {os.cpu_count()} cpus; {cpu}"


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("--runs", type=int, default=5, help="kernel checks per fast case (spec cases: 1)")
    p.add_argument("--modes", nargs="+", default=["decide", "rfl"], choices=["decide", "rfl"])
    p.add_argument("--groups", nargs="+", default=["compress", "parent", "chunk", "page", "hash"])
    p.add_argument("--hash-sizes", nargs="+", type=int, default=[1024, 2049, 4096, 8192])
    p.add_argument("--spec-hash-max", type=int, default=4096, help="largest hash size run on the spec")
    p.add_argument("--eval-runs", type=int, default=3, help="interpreted #eval runs per case (0: none)")
    p.add_argument("--timeout", type=int, default=3600)
    p.add_argument("--keep", help="also write the generated Lean file here")
    args = p.parse_args()
    src = lean_file(cases(args), args.modes, args.eval_runs)
    if args.keep:
        open(args.keep, "w").write(src)
    with tempfile.TemporaryDirectory() as tmp:
        path = os.path.join(tmp, "Blake3KernelBench.lean")
        open(path, "w").write(src)
        res = subprocess.run(["lake", "env", "lean", path], cwd=REPO, capture_output=True, text=True,
                             timeout=args.timeout)
    print(environment())
    print("group\tcase\tmode\tmedian_ms\tmin_ms\theartbeats_k\truns_ms")
    rows = [l.split("KBENCH\t", 1)[1] for l in res.stdout.splitlines() if "KBENCH\t" in l]
    for row in rows:
        print(row)
    errors = [l for l in (res.stdout + res.stderr).splitlines() if "error" in l]
    if res.returncode != 0 or errors:
        print("\n".join(errors[:20]) or res.stderr[-2000:], file=sys.stderr)
        sys.exit(1)


if __name__ == "__main__":
    main()
