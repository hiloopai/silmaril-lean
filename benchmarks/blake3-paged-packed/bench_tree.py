#!/usr/bin/env python3
"""Kernel benchmark: BLAKE3 over paged bytes, one number per chunk vs two sectors per chunk.

Each message is declared once as a checked constant (the page tree is an explicit `LBTree`
literal and the zero-padding proof is checked at declaration), so the timed checks measure
hashing an existing representation:

* `new packed`: `PagedBytes.blake3HashPacked` on `PagedBytes Packed8192` (one number per chunk,
  direct recursion over the tree, `compress1024` per full chunk, no lists);
* `existing sectors`: `PagedBytes.blake3HashSwar` on `PagedBytes Blake3Page` (two sectors per
  chunk; the chunk list, `BinTree.balanced` over list indexing, the two-sector chain);
* `existing generic on packed`: `blake3HashSwar` on the same `PagedBytes Packed8192`;
* `convert sectors->packed + new`: `toPackedChunks` then `blake3HashPacked` (conversion included);
* `… root only`: the root output as a number, without formatting the 32-byte digest (the existing
  path formats it with `digestBytes`, about 22 ms in the kernel; the new path with
  `KBytes.unpack 32`, about 3 ms).

Every check compares against the BLAKE3 digest from the reference in `../blake3-kernel/bench.py`.

    python3 -I benchmarks/blake3-paged-packed/bench_tree.py [--sizes 0 100 1024 ...] [--runs 3] [--reps 2]
"""
import argparse, importlib.util, os, random, statistics, subprocess, sys, tempfile
sys.set_int_max_str_digits(0)
HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.dirname(os.path.dirname(HERE))
KDIR = os.path.join(REPO, "benchmarks", "blake3-kernel")
_spec = importlib.util.spec_from_file_location("blake3_kernel_bench", os.path.join(KDIR, "bench.py"))
ref = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(ref)

DEFAULT_SIZES = [0, 100, 1024, 1500, 4096, 5000, 16384, 13 * 1024 + 100, 65536, 100 * 1024, 256 * 1024]


def ll(n):
    p = 1
    while 2 * p < n:
        p *= 2
    return p


def lbtree(leaves, lo, n):
    if n == 1:
        return f"(LBTree.leaf {leaves[lo]})"
    k = ll(n)
    return f"(LBTree.node (n := {n}) (by decide) {lbtree(leaves, lo, k)} {lbtree(leaves, lo + k, n - k)})"


BACKENDS = {
    "new packed (blake3HashPacked)": lambda k: f"{k}P.blake3HashPacked",
    "existing sectors (blake3HashSwar)": lambda k: f"{k}S.blake3HashSwar",
    "existing generic on packed (blake3HashSwar)": lambda k: f"{k}P.blake3HashSwar",
    "convert sectors->packed + new": lambda k: f"{k}S.toPackedChunks.blake3HashPacked",
    "new packed, root only (pagesRoot)": lambda k: f"PackedPage.pagesRoot {k}P.size {k}P.pages",
    "existing sectors, root only (pageTreeRootSwar)": lambda k: f"(pageTreeRootSwar {k}S.blake3Input.tree).toNat",
}
ROOT_ONLY = {"new packed, root only (pagesRoot)", "existing sectors, root only (pageTreeRootSwar)"}


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("--sizes", nargs="+", type=int, default=DEFAULT_SIZES)
    p.add_argument("--runs", type=int, default=3)
    p.add_argument("--reps", type=int, default=2)
    p.add_argument("--backends", nargs="*", default=None)
    a = p.parse_args()
    names = a.backends or list(BACKENDS)
    src = ("import Lean\nimport Silmaril.Crypto.Blake3.Page.Packed.Thms\n"
           + open(os.path.join(KDIR, "Harness.lean")).read().replace("import Lean\n", "")
           + "\nopen Silmaril Silmaril.Crypto.Blake3 Silmaril.Crypto.Blake3.PackedPage\nset_option maxHeartbeats 0\nset_option maxRecDepth 1000000\n"
           + "set_option exponentiation.threshold 8192\n")
    msgs = []
    for s in a.sizes:
        data = random.Random(s).randbytes(s)
        n = (s + 1023) // 1024
        padded = data + bytes(1024 * n - s)
        vals = [int.from_bytes(padded[1024 * i:1024 * i + 1024], "little") for i in range(n)]
        k = f"m{s}"
        if n == 0:
            src += f"def {k}P : PagedBytes Packed8192 := ⟨0, PageTree.empty, by decide +kernel⟩\n"
            src += f"def {k}S : PagedBytes Blake3Page := ⟨0, PageTree.empty, by decide +kernel⟩\n"
        else:
            tp = lbtree([f"(PackedNat.ofNatLt {v} (by decide))" for v in vals], 0, n)
            ts = lbtree([f"(⟨⟨{v % 2 ** 4096}, by decide⟩, ⟨{v >> 4096}, by decide⟩⟩ : Blake3Page)" for v in vals], 0, n)
            src += f"def {k}P : PagedBytes Packed8192 := ⟨{s}, PageTree.tree {tp}, by decide +kernel⟩\n"
            src += f"def {k}S : PagedBytes Blake3Page := ⟨{s}, PageTree.tree {ts}, by decide +kernel⟩\n"
        digest = "[" + ", ".join(str(b) for b in ref.blake3(data)) + "]"
        msgs.append((s, n, k, (digest, str(int.from_bytes(ref.blake3(data), "little")))))
    for rep in range(a.reps):
        for s, n, k, digest in msgs:
            for name in (names if rep % 2 == 0 else names[::-1]):
                expect = digest[1] if name in ROOT_ONLY else digest[0]
                src += f'#kbench "{rep}\\t{s} B ({n} chunks)\\t{name}" decide {a.runs} : {BACKENDS[name](k)} = {expect}\n'
    with tempfile.TemporaryDirectory() as tmp:
        path = os.path.join(tmp, "BenchTree.lean")
        open(path, "w").write(src)
        res = subprocess.run(["lake", "env", "lean", path], cwd=REPO, capture_output=True, text=True)
    print(ref.environment())
    print("rep\tmessage\tbackend\tmode\tmedian_ms\tmin_ms\theartbeats_k")
    rows = []
    for line in res.stdout.splitlines():
        if "KBENCH\t" in line:
            f = line.split("KBENCH\t", 1)[1].split("\t")
            print("\t".join(f[:7]))
            rows.append(f)
    if res.returncode != 0 or any("error" in l for l in res.stdout.splitlines()):
        print(res.stdout[-3000:] + res.stderr[-2000:], file=sys.stderr)
        sys.exit(1)
    print("\n# medians over repetitions: message\tbackend\tms\tper chunk ms\tratio existing-sectors/backend")
    for s, n, k, digest in msgs:
        label = f"{s} B ({n} chunks)"
        med = {name: statistics.median(float(r[4]) for r in rows if r[1] == label and r[2] == name) for name in names}
        base = med.get("existing sectors (blake3HashSwar)")
        for name in names:
            per = med[name] / max(n, 1)
            ratio = f"{base / med[name]:.2f}x" if base else "-"
            print(f"# {label}\t{name}\t{med[name]:.2f}\t{per:.2f}\t{ratio}")


if __name__ == "__main__":
    main()
