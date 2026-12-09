#!/usr/bin/env python3
"""Kernel cost-model micro-benchmarks behind `README.md` ("Cost model").

* `chain`: 100 / 1000 steps of one `Nat` operation each, written as structural recursion,
  direct `Nat.rec`, `Nat.repeat`, and over a literal 1000-element list (structural, `List.rec`,
  `foldl`, `foldr`).
* `width`: 100 `G` steps (10 per structural step) on rows of `k = 1 … 1024` instances (lane-major,
  `4 k` 64-bit slots), with the same number of `Nat` operations for every `k`.
* `inline`: 100 `G` steps with the library `Swar.g` (helper functions), all operations inlined,
  and inlined with multiply-based rotation.

Same harness as `bench.py` (`../blake3-kernel/Harness.lean`); expected values come from Python.

    python3 -I benchmarks/blake3-chunk-perf/micro.py [--runs 5]
"""

import argparse
import os
import random
import subprocess
import sys
import tempfile

sys.set_int_max_str_digits(0)
HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.dirname(os.path.dirname(HERE))
HARNESS = os.path.join(REPO, "benchmarks", "blake3-kernel", "Harness.lean")
L1 = sum(0xFFFFFFFF << (64 * i) for i in range(4))

DEFS = r"""
open Silmaril.Crypto.Blake3
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def xchain : Nat → Nat → Nat
  | 0, x => x
  | n+1, x => xchain n (Nat.xor x 0x123456789)
def xrec (n x : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun x => x) (fun _ ih x => ih (Nat.xor x 0x123456789)) n x
def xrep (n x : Nat) : Nat := Nat.repeat (fun x => Nat.xor x 0x123456789) n x
def lsum : List Nat → Nat → Nat
  | [], acc => acc
  | v :: vs, acc => lsum vs (Nat.xor acc v)
def lrec (l : List Nat) (acc : Nat) : Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun acc => acc) (fun v _ ih acc => ih (Nat.xor acc v)) l acc
def lfold (l : List Nat) (acc : Nat) : Nat := l.foldl Nat.xor acc
def lfoldr (l : List Nat) (acc : Nat) : Nat := l.foldr (fun v a => Nat.xor a v) acc

def gW (L : Nat) (r : Swar.Rows) (mx my : Nat) : Swar.Rows :=
  let a := Nat.land (Nat.add (Nat.add r.a r.b) mx) L
  let d := Nat.land (Nat.shiftRight (Nat.mul (Nat.xor r.d a) 4294967297) 16) L
  let c := Nat.land (Nat.add r.c d) L
  let b := Nat.land (Nat.shiftRight (Nat.mul (Nat.xor r.b c) 4294967297) 12) L
  let a := Nat.land (Nat.add (Nat.add a b) my) L
  let d := Nat.land (Nat.shiftRight (Nat.mul (Nat.xor d a) 4294967297) 8) L
  let c := Nat.land (Nat.add c d) L
  let b := Nat.land (Nat.shiftRight (Nat.mul (Nat.xor b c) 4294967297) 7) L
  ⟨a, b, c, d⟩
def gB (r : Swar.Rows) (mx my : Nat) : Swar.Rows :=
  let a := Nat.land (Nat.add (Nat.add r.a r.b) mx) Swar.laneMask
  let d := Nat.land (Nat.shiftRight (Nat.add (Nat.xor r.d a) (Nat.shiftLeft (Nat.xor r.d a) 32)) 16) Swar.laneMask
  let c := Nat.land (Nat.add r.c d) Swar.laneMask
  let b := Nat.land (Nat.shiftRight (Nat.add (Nat.xor r.b c) (Nat.shiftLeft (Nat.xor r.b c) 32)) 12) Swar.laneMask
  let a := Nat.land (Nat.add (Nat.add a b) my) Swar.laneMask
  let d := Nat.land (Nat.shiftRight (Nat.add (Nat.xor d a) (Nat.shiftLeft (Nat.xor d a) 32)) 8) Swar.laneMask
  let c := Nat.land (Nat.add c d) Swar.laneMask
  let b := Nat.land (Nat.shiftRight (Nat.add (Nat.xor b c) (Nat.shiftLeft (Nat.xor b c) 32)) 7) Swar.laneMask
  ⟨a, b, c, d⟩
def g10 (g : Swar.Rows → Nat → Nat → Swar.Rows) (r : Swar.Rows) (mx my : Nat) : Swar.Rows :=
  let r := g r mx my
  let r := g r mx my
  let r := g r mx my
  let r := g r mx my
  let r := g r mx my
  let r := g r mx my
  let r := g r mx my
  let r := g r mx my
  let r := g r mx my
  g r mx my
def chainG (g : Swar.Rows → Nat → Nat → Swar.Rows) (mx my : Nat) : Nat → Swar.Rows → Swar.Rows
  | 0, r => r
  | n+1, r => chainG g mx my n (g10 g r mx my)
"""


def g_ref(t, mx, my, L, mul):
    def rotr(x, n):
        return ((x * 4294967297 if mul else x + (x << 32)) >> n) & L
    a, b, c, d = t
    a = (a + b + mx) & L; d = rotr(d ^ a, 16); c = (c + d) & L; b = rotr(b ^ c, 12)
    a = (a + b + my) & L; d = rotr(d ^ a, 8); c = (c + d) & L; b = rotr(b ^ c, 7)
    return (a, b, c, d)


def cases(runs):
    out = []
    x0 = 0xDEADBEEF
    for n in (100, 1000):
        x = x0
        for _ in range(n):
            x ^= 0x123456789
        for f in ("xchain", "xrec", "xrep"):
            out.append((f"chain\t{f} {n} steps", f"{f} {n} {x0} = {x}"))
    acc = 0
    for i in range(1000):
        acc ^= i
    lit = "[" + ",".join(str(i) for i in range(1000)) + "]"
    for f in ("lsum", "lrec", "lfold", "lfoldr"):
        out.append((f"chain\t{f} 1000-element literal list", f"{f} {lit} 0 = {acc}"))
    rnd = random.Random(3)
    for k in (1, 4, 16, 64, 256, 1024):
        S = 4 * k
        L = sum(0xFFFFFFFF << (64 * i) for i in range(S))
        a, b, c, d, mx, my = [sum(rnd.getrandbits(32) << (64 * i) for i in range(S)) for _ in range(6)]
        t = (a, b, c, d)
        for _ in range(100):
            t = g_ref(t, mx, my, L, True)
        out.append((f"width\tG x100, k = {k} ({256 * k}-bit rows)",
                    f"(chainG (gW {L}) {mx} {my} 10 ⟨{a}, {b}, {c}, {d}⟩).a = {t[0]}"))
    a, b, c, d, mx, my = [sum(rnd.getrandbits(32) << (64 * i) for i in range(4)) for _ in range(6)]
    t = (a, b, c, d)
    for _ in range(100):
        t = g_ref(t, mx, my, L1, False)
    row = f"⟨{a}, {b}, {c}, {d}⟩"
    out += [(f"inline\tG x100, library Swar.g (helpers)", f"(chainG Swar.g {mx} {my} 10 {row}).a = {t[0]}"),
            (f"inline\tG x100, inlined", f"(chainG gB {mx} {my} 10 {row}).a = {t[0]}"),
            (f"inline\tG x100, inlined, multiply rotation", f"(chainG (gW Swar.laneMask) {mx} {my} 10 {row}).a = {t[0]}")]
    return out


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("--runs", type=int, default=5)
    args = p.parse_args()
    harness = open(HARNESS).read().replace("import Lean\n", "")
    src = "import Lean\nimport Silmaril.Crypto.Blake3.Swar.Defs\n" + harness + DEFS
    for label, stmt in cases(args.runs):
        src += f'#kbench "{label}" decide {args.runs} : {stmt}\n'
    with tempfile.TemporaryDirectory() as tmp:
        path = os.path.join(tmp, "Blake3Micro.lean")
        open(path, "w").write(src)
        res = subprocess.run(["lake", "env", "lean", path], cwd=REPO, capture_output=True, text=True)
    print("group\tcase\tmode\tmedian_ms\tmin_ms\theartbeats_k\truns_ms")
    for line in res.stdout.splitlines():
        if "KBENCH\t" in line:
            print(line.split("KBENCH\t", 1)[1])
    if res.returncode != 0:
        print(res.stdout[-3000:] + res.stderr[-2000:], file=sys.stderr)
        sys.exit(1)


if __name__ == "__main__":
    main()
