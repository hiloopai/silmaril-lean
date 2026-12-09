#!/usr/bin/env python3
"""Kernel benchmarks for the BLAKE3 chunk / chaining-value-tree hot path.

Reuses the kernel harness (`../blake3-kernel/Harness.lean`) and the independent Python reference
(`../blake3-kernel/bench.py`, checked against the official vectors when loaded) of the
`blake3-kernel` benchmark. Every case is an equation `lhs = rhs` whose right-hand side comes from
that reference, so a wrong candidate fails the kernel check instead of reporting a time; every
backend of a case gets the same input and the same expected value.

Usage (from the repository root, after `lake build Silmaril.Crypto.Blake3.Swar.Thms` and, for the
proved fast path, `lake build Silmaril.Crypto.Blake3.Wide.Thms`):

    python3 -I benchmarks/blake3-chunk-perf/bench.py [--runs 5] [--groups ...] [--keep out.lean]
"""

import argparse
import importlib.util
import os
import random
import subprocess
import sys
import tempfile

sys.set_int_max_str_digits(0)

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.dirname(os.path.dirname(HERE))
KDIR = os.path.join(REPO, "benchmarks", "blake3-kernel")

_spec = importlib.util.spec_from_file_location("blake3_kernel_bench", os.path.join(KDIR, "bench.py"))
ref = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(ref)  # runs the reference self-check against the official vectors

pack, compress, chunk_output, parent_output, subtree_cv, blake3 = (
    ref.pack, ref.compress, ref.chunk_output, ref.parent_output, ref.subtree_cv, ref.blake3)


def le(b):
    return int.from_bytes(b, "little")


def data(kind, n, seed):
    """`pattern`: the official test pattern (offset by `seed`); `random`: seeded high-entropy bytes."""
    if kind == "pattern":
        return ref.pattern(n, seed)
    return random.Random(seed).randbytes(n)


def cv_tree(cvs, root):
    """Left-balanced tree over precomputed chaining values (lists of 8 words)."""
    if len(cvs) == 1:
        return cvs[0]
    k = ref.left_len(len(cvs))
    return parent_output(cv_tree(cvs[:k], False), cv_tree(cvs[k:], False), root)


def nat_list(xs):
    return "[" + ", ".join(str(x) for x in xs) + "]"


def cases(args):
    """(group, label, statement, runs)."""
    out = []
    r = args.runs
    rnd = random.Random(1)

    # One compression, every field random.
    cv = [rnd.getrandbits(32) for _ in range(8)]
    blk = [rnd.getrandbits(32) for _ in range(16)]
    ctr, blen, flags = rnd.getrandbits(64), rnd.getrandbits(32), rnd.getrandbits(32)
    o = pack(compress(cv, blk, ctr, blen, flags))
    a = f"{pack(cv)} {pack(blk)} {ctr} {blen} {flags}"
    out += [("compress", "lib compressNat", f"Swar.compressNat {a} = {o}", r),
            ("compress", "cand compress1 (mul-rotr, rows)", f"ChunkPerf.compress1 {a} = {o}", r)]

    # One parent.
    lw, rw = [rnd.getrandbits(32) for _ in range(8)], [rnd.getrandbits(32) for _ in range(8)]
    for root in (False, True):
        po = pack(parent_output(lw, rw, root))
        rs = "true" if root else "false"
        out += [("parent", f"lib parentNat root={rs}", f"Swar.parentNat {rs} {pack(lw)} {pack(rw)} = {po}", r),
                ("parent", f"cand parent1 root={rs}", f"ChunkPerf.parent1 {rs} {pack(lw)} {pack(rw)} = {po}", r),
                ("parent", f"cand V2.parent1 root={rs}", f"ChunkPerf.V2.parent1 {rs} {pack(lw)} {pack(rw)} = {po}", r)]

    # One full chunk, non-root chaining value, in each layout.
    for kind in args.kinds:
        d = data(kind, 1024, 17)
        idx = 5 if kind == "pattern" else 0x1_2345_6789  # a counter above 2^32 for the random case
        co = pack(chunk_output(idx, d, False))
        v, s0, s1 = le(d), le(d[:512]), le(d[512:])
        blocks = nat_list(le(d[64 * i:64 * i + 64]) for i in range(16))
        out += [
            ("chunk", f"lib chunkOutputNat [{kind}]", f"Swar.chunkOutputNat false {idx} 1024 {v} = {co}", r),
            ("chunk", f"cand chunk1 8192-bit LE [{kind}]", f"ChunkPerf.chunk1 {idx} {v} = {co}", r),
            ("chunk", f"cand chunk1 2x4096 sectors [{kind}]", f"ChunkPerf.chunk1Sectors {idx} {s0} {s1} = {co}", r),
            ("chunk", f"cand chunk1 16x512 blocks [{kind}]", f"ChunkPerf.chunk1Blocks {idx} {blocks} = {co}", r),
            ("chunk", f"cand treeW k=1 (generic wide) [{kind}]", f"ChunkPerf.treeW false 0 {idx} [{v}] = {co}", r),
            ("chunk", f"cand V2.chunk1 inlined G [{kind}]", f"ChunkPerf.V2.chunk1 {idx} {v} = {co}", r),
            ("chunk", f"cand V2.treeZ k=1 [{kind}]", f"ChunkPerf.V2.treeZ false 0 {idx} [{v}] = {co}", r),
            ("chunk", f"Wide.tree k=1 (proved) [{kind}]", f"Wide.tree false 0 {idx} [{v}] = {co}", r),
        ]
        # Preparation / conversion only.
        out += [
            ("prep", f"join 2 sectors -> 8192-bit [{kind}]", f"Nat.add {s0} (Nat.shiftLeft {s1} 4096) = {v}", r),
            ("prep", f"split 8192-bit -> 16 blocks [{kind}]",
             f"(List.range 16).map (fun t => Nat.mod (Nat.shiftRight {v} (512 * t)) (2 ^ 512)) = {blocks}", r),
        ]

    # Sustained: 2^q full chunks (raw leaves) to the subtree CV and to the root output.
    for q in args.tree_q:
        n = 2 ** q
        for kind in args.kinds:
            d = data(kind, 1024 * n, 3)
            chunks = [d[1024 * i:1024 * (i + 1)] for i in range(n)]
            vals = nat_list(le(c) for c in chunks)
            first = 8 * n
            sub = pack(subtree_cv(chunks, first))
            root = le(blake3(d))  # root output, chunk counters from 0
            rr = r if n <= 16 else 1
            out += [
                ("tree", f"lib {n} chunks -> subtree CV [{kind}]", f"ChunkPerf.treeLib false {q} {first} {vals} = {sub}", rr),
                ("tree", f"cand treeW {n} chunks -> subtree CV [{kind}]", f"ChunkPerf.treeW false {q} {first} {vals} = {sub}", rr),
                ("tree", f"cand treeZ {n} chunks -> subtree CV [{kind}]", f"ChunkPerf.treeZ false {q} {first} {vals} = {sub}", rr),
                ("tree", f"cand V2.treeZ {n} chunks -> subtree CV [{kind}]", f"ChunkPerf.V2.treeZ false {q} {first} {vals} = {sub}", rr),
                ("tree", f"Wide.tree {n} chunks -> subtree CV [{kind}]", f"Wide.tree false {q} {first} {vals} = {sub}", rr),
                ("tree", f"lib {n} chunks -> ROOT [{kind}]", f"ChunkPerf.treeLib true {q} 0 {vals} = {root}", rr),
                ("tree", f"cand treeW {n} chunks -> ROOT [{kind}]", f"ChunkPerf.treeW true {q} 0 {vals} = {root}", rr),
                ("tree", f"cand treeZ {n} chunks -> ROOT [{kind}]", f"ChunkPerf.treeZ true {q} 0 {vals} = {root}", rr),
                ("tree", f"cand V2.treeZ {n} chunks -> ROOT [{kind}]", f"ChunkPerf.V2.treeZ true {q} 0 {vals} = {root}", rr),
                ("tree", f"Wide.tree {n} chunks -> ROOT [{kind}]", f"Wide.tree true {q} 0 {vals} = {root}", rr),
            ]
            leaves = sum(pack(chunk_output(first + i, c, False)) << (256 * i) for i, c in enumerate(chunks))
            out += [
                ("leaves", f"lib {n} chunk CVs [{kind}]", f"ChunkPerf.leavesLib {first} {vals} = {leaves}", rr),
                ("leaves", f"cand leavesZ {n} chunk CVs [{kind}]", f"ChunkPerf.leavesZ {q} {first} {vals} = {leaves}", rr),
                ("leaves", f"cand V2.leavesZ {n} chunk CVs [{kind}]", f"ChunkPerf.V2.leavesZ {q} {first} {vals} = {leaves}", rr),
            ]

    # Parent-only: 2^q precomputed chaining values (random) to the subtree CV / root output.
    for q in args.cv_q:
        n = 2 ** q
        cvs = [[rnd.getrandbits(32) for _ in range(8)] for _ in range(n)]
        lst = nat_list(pack(c) for c in cvs)
        for root in (False, True):
            rs = "true" if root else "false"
            exp = pack(cv_tree(cvs, root))
            out += [
                ("cvtree", f"lib parentNat tree {n} CVs root={rs}", f"ChunkPerf.cvTreeLib {rs} {q} {lst} = {exp}", r),
                ("cvtree", f"cand cvTreeW {n} CVs root={rs}", f"ChunkPerf.cvTreeW {rs} {q} {lst} = {exp}", r),
                ("cvtree", f"cand cvTreeZ {n} CVs root={rs}", f"ChunkPerf.cvTreeZ {rs} {q} {lst} = {exp}", r),
                ("cvtree", f"cand V2.cvTreeZ {n} CVs root={rs}", f"ChunkPerf.V2.cvTreeZ {rs} {q} {lst} = {exp}", r),
                ("cvtree", f"Wide.cvTree {n} CVs root={rs}", f"Wide.cvTree {rs} {q} {lst} = {exp}", r),
            ]
            if n == 4:
                args4 = " ".join(str(pack(c)) for c in cvs)
                out.append(("cvtree", f"cand fuse4 root={rs}", f"ChunkPerf.fuse4 {rs} {args4} = {exp}", r))
    # Any number of leaves: left-balanced trees with an unpaired node carried up.
    for n in args.tree_n:
        d = data("random", 1024 * n, 11)
        chunks = [d[1024 * i:1024 * (i + 1)] for i in range(n)]
        vals = nat_list(le(c) for c in chunks)
        first = 3 * n
        sub, root = pack(subtree_cv(chunks, first)), le(blake3(d))
        out += [
            ("treeN", f"lib {n} chunks -> subtree CV", f"ChunkPerf.treeLibN false {first} {vals} = {sub}", 1),
            ("treeN", f"cand V2.treeN {n} chunks -> subtree CV", f"ChunkPerf.V2.treeN false {first} {vals} = {sub}", r),
            ("treeN", f"cand V2.treeN {n} chunks -> ROOT", f"ChunkPerf.V2.treeN true 0 {vals} = {root}", r),
        ]
    for n in args.cv_n:
        cvs = [[rnd.getrandbits(32) for _ in range(8)] for _ in range(n)]
        lst = nat_list(pack(c) for c in cvs)
        for root in (False, True):
            rs = "true" if root else "false"
            exp = pack(cv_tree(cvs, root))
            out += [
                ("cvtreeN", f"lib parentNat tree {n} CVs root={rs}", f"ChunkPerf.cvTreeLibN {rs} {lst} = {exp}", r),
                ("cvtreeN", f"cand V2.cvTreeN {n} CVs root={rs}", f"ChunkPerf.V2.cvTreeN {rs} {lst} = {exp}", r),
            ]
    # Setup only: the transposition of the proved path (`Wide.scatter` of `Wide.spread`).
    def brev(q, j):
        return int(format(j, f"0{q}b")[::-1], 2) if q else 0
    for q in args.tree_q:
        n, S = 2 ** q, 64 * 2 ** q
        d = data("random", 1024 * n, 3)
        vs = [le(d[1024 * i:1024 * (i + 1)]) for i in range(n)]
        Z = sum(((v >> (32 * i)) & 0xFFFFFFFF) << (S * i + 64 * brev(q, j)) for j, v in enumerate(vs) for i in range(256))
        out.append(("setup", f"Wide.scatter/spread {n} chunks (transpose only)",
                    f"Wide.scatter {q} (Wide.spread 8 {S}) {nat_list(vs)} = {Z}", r))
    for q in args.cv_q:
        n, S = 2 ** q, 64 * 2 ** q
        cvs = [rnd.getrandbits(256) for _ in range(n)]
        Z = sum(((v >> (32 * i)) & 0xFFFFFFFF) << (S * i + 64 * brev(q, j)) for j, v in enumerate(cvs) for i in range(8))
        out.append(("setup", f"Wide.scatter/spread {n} CVs (transpose only)",
                    f"Wide.scatter {q} (Wide.spread 3 {S}) {nat_list(cvs)} = {Z}", r))
    return [c for c in out if c[0] in args.groups]


PRELUDE = """
open Silmaril Silmaril.Crypto.Blake3

set_option maxHeartbeats 0
set_option maxRecDepth 100000
"""


def lean_file(selected, modes, imports):
    harness = open(os.path.join(KDIR, "Harness.lean")).read()
    cands = open(os.path.join(HERE, "Candidates.lean")).read()
    lines = ["import Lean"] + [f"import {m}" for m in imports]
    lines += [harness.replace("import Lean\n", ""), cands, PRELUDE]
    for group, label, stmt, runs in selected:
        for mode in modes:
            lines.append(f'#kbench "{group}\\t{label}" {mode} {runs} : {stmt}')
    return "\n".join(lines) + "\n"


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("--runs", type=int, default=5)
    p.add_argument("--modes", nargs="+", default=["decide"], choices=["decide", "rfl"])
    p.add_argument("--groups", nargs="+", default=["compress", "parent", "chunk", "prep", "leaves", "tree", "cvtree", "treeN", "cvtreeN"])
    p.add_argument("--kinds", nargs="+", default=["pattern", "random"])
    p.add_argument("--tree-q", nargs="+", type=int, default=[2, 4])
    p.add_argument("--cv-q", nargs="+", type=int, default=[1, 2, 4, 6])
    p.add_argument("--tree-n", nargs="*", type=int, default=[3, 5, 12])
    p.add_argument("--cv-n", nargs="*", type=int, default=[3, 5, 7, 12, 100])
    p.add_argument("--proved", nargs="*", default=[], help="include proved Wide cases (needs the module)")
    p.add_argument("--timeout", type=int, default=7200)
    p.add_argument("--keep", help="also write the generated Lean file here")
    args = p.parse_args()
    imports = ["Silmaril.Crypto.Blake3.Swar.Defs", "Silmaril.Crypto.Blake3.Wide.Defs"]
    src = lean_file(cases(args), args.modes, imports)
    if args.keep:
        open(args.keep, "w").write(src)
    with tempfile.TemporaryDirectory() as tmp:
        path = os.path.join(tmp, "Blake3ChunkBench.lean")
        open(path, "w").write(src)
        res = subprocess.run(["lake", "env", "lean", path], cwd=REPO, capture_output=True, text=True,
                             timeout=args.timeout)
    print(ref.environment())
    print("group\tcase\tmode\tmedian_ms\tmin_ms\theartbeats_k\truns_ms")
    for line in res.stdout.splitlines():
        if "KBENCH\t" in line:
            print(line.split("KBENCH\t", 1)[1], flush=True)
    errors = [l for l in (res.stdout + res.stderr).splitlines() if "error" in l]
    if res.returncode != 0 or errors:
        print("\n".join(errors[:20]) or res.stderr[-2000:], file=sys.stderr)
        sys.exit(1)


if __name__ == "__main__":
    main()
