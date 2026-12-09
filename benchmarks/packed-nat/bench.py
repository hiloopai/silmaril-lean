#!/usr/bin/env python3
"""Kernel time of fixed-width bounded-number workloads: single `Nat` vs split, shift vs division.

Every claim is `Nat.beq lhs rhs = true` (or `T.beq` for trees), proved by `Eq.refl true`, so the
kernel must evaluate `lhs` to a numeral (or a tree of numerals) and compare it with `rhs`. The
expected `rhs` comes from the Python model below, never from Lean. Each claim is elaborated once
and then added `--reps` times under fresh names; only the `addDecl` call (kernel type checking)
is timed, per check. Elaboration, imports, process start-up and the definitions of the data are
excluded. The `control` row (`Nat.beq 0 0 = true`) is the fixed cost of one `addDecl`.

The data for width `W` is one dense pseudo-random `W`-bit number `X` (SHA-256 in counter mode,
top bit set), the same for every workload of that width. Split representations hold the same
bits as a perfect binary tree of `L`-bit leaves (`L = 512` or `4096`), written as a literal
tree, so their rows measure access only; `promote_*`/`demote_*` rows measure the conversion.

Usage, from the repository root, after `lake build Silmaril.Prelude.PackedNat.Sector.Thms Silmaril.Prelude.PackedNat.Named.Thms`:

    python3 -I benchmarks/packed-nat/bench.py [--widths 128,256,...] [--runs 3] [--reps 5]
        [--cap-s 600] [--only REGEX] [--raw raw.tsv] > summary.tsv
"""
import argparse
import hashlib
import os
import random
import re
import statistics
import subprocess
import sys
import tempfile
import time
from pathlib import Path

WIDTHS = [128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536]
LEAVES = [512, 4096]
NAMED = [128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768]
M64 = (1 << 64) - 1
sys.set_int_max_str_digits(0)

HEADER = r"""import Lean.Elab.Command
import Silmaril.Prelude.PackedNat.Sector.Thms
import Silmaril.Prelude.PackedNat.Named.Thms
import Silmaril.Prelude.PackedNat.Bytes.Thms
open Lean Elab Command Term Meta
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 140000

/-- Elaborate `claim` once, then add it `reps` times as a theorem proved by `Eq.refl true`,
timing only `addDecl`. Prints one line per check. -/
elab "#kb " tag:ident reps:num claim:term : command => do
  let proposition ← liftTermElabM do
    let p ← elabType claim
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars p
  let proof := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
  for r in [0:reps.getNat] do
    let name ← liftTermElabM (mkFreshUserName `kb)
    let start ← IO.monoNanosNow
    liftCoreM <| addDecl (.thmDecl { name, levelParams := [], type := proposition, value := proof })
    let elapsed := (← IO.monoNanosNow) - start
    IO.println s!"KB\t{tag.getId}\t{r}\t{elapsed}"
    (← IO.getStdout).flush

namespace PB

/-- xor of `n` 64-bit lanes, consuming `x` by shifts (`x >>> 64` each step). -/
def walkXor : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | n + 1, x, acc =>
    walkXor n (Nat.shiftRight x 64) (Nat.xor acc (Nat.land x 18446744073709551615))

/-- xor of `n` 64-bit lanes from bit `i`, each read as a shift and a mask of the whole `x`. -/
def idxXor (x : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | n + 1, i, acc =>
    idxXor x n (Nat.add i 64) (Nat.xor acc (Silmaril.PackedNat.slice x i 64))

/-- The same lanes read as `x / 2 ^ i % 2 ^ 64` (power computed each step). -/
def idxXorDiv (x : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | n + 1, i, acc =>
    idxXorDiv x n (Nat.add i 64)
      (Nat.xor acc (Nat.mod (Nat.div x (Nat.pow 2 i)) 18446744073709551616))

/-- The same lanes read with `BitVec.extractLsb'`. -/
def idxXorBV {w : Nat} (x : BitVec w) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | n + 1, i, acc =>
    idxXorBV x n (Nat.add i 64) (Nat.xor acc (BitVec.extractLsb' i 64 x).toNat)

/-- `n` steps of the recursion with no big-number work (the loop overhead). -/
def noop : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => noop n (Nat.add acc 1)

/-- A perfect binary tree of `Nat` leaves, little-endian (left = low). -/
inductive T where
  | leaf (n : Nat)
  | node (l r : T)

/-- Byte `i`; `half` is the number of bytes in the left subtree. -/
def T.byte : T → Nat → Nat → Nat
  | .leaf n, _, i => Nat.land (Nat.shiftRight n (Nat.mul 8 i)) 255
  | .node l r, half, i =>
    cond (Nat.blt i half) (T.byte l (Nat.div half 2) i) (T.byte r (Nat.div half 2) (Nat.sub i half))

/-- Bits `[off, off + w)` for a slice inside one leaf; `half` counts bits here. -/
def T.slice : T → Nat → Nat → Nat → Nat
  | .leaf n, _, off, w => Silmaril.PackedNat.slice n off w
  | .node l r, half, off, w =>
    cond (Nat.blt off half) (T.slice l (Nat.div half 2) off w)
      (T.slice r (Nat.div half 2) (Nat.sub off half) w)

/-- Replace byte `i` by `b`. -/
def T.setByte : T → Nat → Nat → Nat → T
  | .leaf n, _, i, b => .leaf (Silmaril.PackedNat.setSlice n (Nat.mul 8 i) 8 b)
  | .node l r, half, i, b =>
    cond (Nat.blt i half) (.node (T.setByte l (Nat.div half 2) i b) r)
      (.node l (T.setByte r (Nat.div half 2) (Nat.sub i half) b))

def T.beq : T → T → Bool
  | .leaf a, .leaf b => Nat.beq a b
  | .node a b, .node c d => and (T.beq a c) (T.beq b d)
  | _, _ => false

/-- xor of all 64-bit lanes, `k` lanes per leaf, each leaf consumed by shifts. -/
def T.walkXor : T → Nat → Nat → Nat
  | .leaf n, k, acc => PB.walkXor k n acc
  | .node l r, k, acc => T.walkXor r k (T.walkXor l k acc)

/-- Promote: split `x` into a tree of height `h`; `half` is the bit width of a half. -/
def T.ofNat : Nat → Nat → Nat → T
  | 0, _, x => .leaf x
  | h + 1, half, x =>
    .node (T.ofNat h (Nat.div half 2) (Nat.land x (Silmaril.PackedNat.mask half)))
      (T.ofNat h (Nat.div half 2) (Nat.shiftRight x half))

/-- Demote: join a tree back into one number; `half` is the bit width of a half. -/
def T.toNat : T → Nat → Nat
  | .leaf n, _ => n
  | .node l r, half =>
    Nat.lor (T.toNat l (Nat.div half 2)) (Nat.shiftLeft (T.toNat r (Nat.div half 2)) half)

end PB
open PB Silmaril
"""


def data(width):
    """Dense pseudo-random `width`-bit number with the top bit set (same for every workload)."""
    out = b""
    k = 0
    while len(out) * 8 < width:
        out += hashlib.sha256(f"packed-nat/{width}/{k}".encode()).digest()
        k += 1
    x = int.from_bytes(out, "little") % (1 << width)
    return x | (1 << (width - 1))


def tree_lit(x, width, leaf):
    """Literal tree of `leaf`-bit leaves for the `width`-bit number `x`."""
    def go(lo, n):
        if n == leaf:
            return f"(.leaf {(x >> lo) & ((1 << leaf) - 1)})"
        h = n // 2
        return f"(.node {go(lo, h)} {go(lo + h, h)})"
    return f"({go(0, width)} : T)"


def sector_lit(v):
    return f"(⟨{v}, by decide +kernel⟩ : Sector)"


def page_lit(v):
    m = (1 << 4096) - 1
    return f"(⟨{sector_lit(v & m)}, {sector_lit(v >> 4096)}⟩ : Blake3Page)"


def chunkpage_lit(v):
    m = (1 << 8192) - 1
    return "(⟨" + ", ".join(page_lit((v >> (8192 * q)) & m) for q in range(4)) + "⟩ : ChunkPage)"


# Width -> (type, literal builder); the literals are checked when defined, not when timed.
REPO = {4096: ("Sector", sector_lit), 8192: ("Blake3Page", page_lit),
        32768: ("ChunkPage", chunkpage_lit)}
REPO_SET = {w: (lambda x, i, b: setslice(x, 8 * i, 8, b)) for w in REPO}


def setslice(v, off, w, y):
    m = ((1 << w) - 1) << off
    return (v & ~m) | ((y & ((1 << w) - 1)) << off)


def cases(width):
    """(tag, defs, claim) for one width. `defs` are extra definitions (not timed)."""
    x = data(width)
    nbytes = width // 8
    lanes = width // 64
    byte_ix = {"lo": 1, "mid": nbytes // 2 + 3, "hi": nbytes - 2}
    out = []
    defs = [f"def X : Nat := {x}", f"def X2 : Nat := {x}",
            f"def BX : BitVec {width} := BitVec.ofNat {width} X"]
    out.append(("control", "Nat.beq 0 0 = true"))
    out.append(("eq_only", "Nat.beq X X2 = true"))
    # Construction of the bounded wrappers from the raw number (separate from access).
    out.append(("construct_packed", f"Nat.beq (PackedNat.ofNatWrap X : PackedNat {width}).val X = true"))
    out.append(("construct_bitvec", f"Nat.beq (BitVec.ofNat {width} X).toNat X = true"))
    # Byte reads at low/mid/high offsets.
    for pos, i in byte_ix.items():
        off = 8 * i
        exp = (x >> off) & 255
        out.append((f"byte_{pos}/shift", f"Nat.beq (PackedNat.slice X {off} 8) {exp} = true"))
        out.append((f"byte_{pos}/shift_raw", f"Nat.beq (Nat.land (Nat.shiftRight X {off}) 255) {exp} = true"))
        out.append((f"byte_{pos}/div_pow2", f"Nat.beq (Nat.mod (Nat.div X (Nat.pow 2 {off})) 256) {exp} = true"))
        out.append((f"byte_{pos}/div_pow256", f"Nat.beq (Nat.mod (Nat.div X (Nat.pow 256 {i})) 256) {exp} = true"))
        out.append((f"byte_{pos}/div_lit", f"Nat.beq (Nat.mod (Nat.div X {1 << off}) 256) {exp} = true"))
        out.append((f"byte_{pos}/div_inst", f"Nat.beq (X / 256 ^ {i} % 256) {exp} = true"))
        out.append((f"byte_{pos}/api_getByte", f"Nat.beq (PackedNat.byte X {i}).toNat {exp} = true"))
        out.append((f"byte_{pos}/base256_digit", f"Nat.beq (Base256.digit X {i}).toNat {exp} = true"))
        out.append((f"byte_{pos}/bitvec", f"Nat.beq (BitVec.extractLsb' {off} 8 BX).toNat {exp} = true"))
        for leaf in LEAVES:
            if leaf < width:
                out.append((f"byte_{pos}/tree{leaf}", f"Nat.beq (T.byte TR{leaf} {nbytes // 2} {i}) {exp} = true"))
    # Unaligned 61-bit slice crossing the middle.
    off, w = width // 2 - 29, 61
    exp = (x >> off) & ((1 << w) - 1)
    out.append(("slice61_mid/shift", f"Nat.beq (PackedNat.slice X {off} {w}) {exp} = true"))
    out.append(("slice61_mid/div_pow2", f"Nat.beq (Nat.mod (Nat.div X (Nat.pow 2 {off})) (Nat.pow 2 {w})) {exp} = true"))
    out.append(("slice61_mid/bitvec", f"Nat.beq (BitVec.extractLsb' {off} {w} BX).toNat {exp} = true"))
    # Byte updates (full result compared).
    for pos, i in byte_ix.items():
        off = 8 * i
        b = 0xA5 ^ ((x >> off) & 255)
        exp = setslice(x, off, 8, b)
        defs.append(f"def EXP_{pos} : Nat := {exp}")
        out.append((f"set_{pos}/xor_shift", f"Nat.beq (PackedNat.setSlice X {off} 8 {b}) EXP_{pos} = true"))
        out.append((f"set_{pos}/arith_divmod", f"Nat.beq (Nat.add (Nat.mod X (Nat.pow 2 {off})) (Nat.mul (Nat.pow 2 {off}) (Nat.add {b} (Nat.mul 256 (Nat.div X (Nat.pow 2 {off + 8})))))) EXP_{pos} = true"))
        out.append((f"set_{pos}/base256_setDigit", f"Nat.beq (Base256.setDigit X {i} {b}) EXP_{pos} = true"))
        out.append((f"set_{pos}/bitvec", f"Nat.beq ((BX &&& ~~~(BitVec.ofNat {width} {255 << off})) ||| (BitVec.ofNat {width} {b} <<< {off})).toNat EXP_{pos} = true"))
        for leaf in LEAVES:
            if leaf < width:
                defs.append(f"def TEXP{leaf}_{pos} : T := {tree_lit(exp, width, leaf)}")
                out.append((f"set_{pos}/tree{leaf}", f"T.beq (T.setByte TR{leaf} {nbytes // 2} {i} {b}) TEXP{leaf}_{pos} = true"))
    # Update then read the written byte back: no full comparison of the result.
    i = byte_ix["mid"]
    off = 8 * i
    b = 0xA5 ^ ((x >> off) & 255)
    out.append(("setget_mid/xor_shift", f"Nat.beq (PackedNat.slice (PackedNat.setSlice X {off} 8 {b}) {off} 8) {b} = true"))
    for leaf in LEAVES:
        if leaf < width:
            out.append((f"setget_mid/tree{leaf}", f"Nat.beq (T.byte (T.setByte TR{leaf} {nbytes // 2} {i} {b}) {nbytes // 2} {i}) {b} = true"))
    # The repository's split types at their widths, against `PackedNat` at the same width.
    defs.append(f"def PX : PackedNat {width} := ⟨X, by decide +kernel⟩")
    if width in REPO:
        rep, build = REPO[width]
        defs.append(f"def RX : {rep} := {build(x)}")
        exp_split = REPO_SET[width](x, i, b)
        defs.append(f"def REXP : {rep} := {build(exp_split)}")
        for pos, j in byte_ix.items():
            exp = (x >> (8 * j)) & 255
            out.append((f"repo_byte_{pos}/split_{rep}", f"Nat.beq ({rep}.getByte RX {j}).toNat {exp} = true"))
            out.append((f"repo_byte_{pos}/packed", f"Nat.beq (PackedNat.getByte PX {j}).toNat {exp} = true"))
        out.append((f"repo_set_mid/split_{rep}", f"decide ({rep}.setByte RX {i} {b} = REXP) = true"))
        out.append(("repo_set_mid/packed", f"Nat.beq (PackedNat.setByte PX {i} {b}).val {exp_split} = true"))
        if rep == "ChunkPage":
            exp = (x >> (8192 * 2)) & ((1 << 8192) - 1)
            out.append(("repo_chunk2/split_ChunkPage", f"Nat.beq (ChunkPage.chunk RX 2).toNat {exp} = true"))
            out.append(("repo_chunk2/packed", f"Nat.beq (PackedNat.getLane 8192 PX 2).val {exp} = true"))
    # Splitting into halves and joining them back.
    half = width // 2
    lo, hi = x & ((1 << half) - 1), x >> half
    defs += [f"def LO : Nat := {lo}", f"def HI : Nat := {hi}", f"def MASKH : Nat := {(1 << half) - 1}",
             f"def POWH : Nat := {1 << half}",
             f"def PLO : PackedNat {half} := ⟨LO, by decide +kernel⟩",
             f"def PHI : PackedNat {half} := ⟨HI, by decide +kernel⟩"]
    out.append(("split_lo/mask", f"Nat.beq (Nat.land X (PackedNat.mask {half})) LO = true"))
    out.append(("split_lo/mask_lit", f"Nat.beq (Nat.land X MASKH) LO = true"))
    out.append(("split_lo/mod_pow2", f"Nat.beq (Nat.mod X (Nat.pow 2 {half})) LO = true"))
    out.append(("split_lo/mod_lit", f"Nat.beq (Nat.mod X POWH) LO = true"))
    out.append(("split_lo/mod_inst", f"Nat.beq (X % 2 ^ {half}) LO = true"))
    out.append(("split_lo/api_low", f"Nat.beq (PackedNat.low {half} {half} PX).val LO = true"))
    out.append(("split_hi/shift", f"Nat.beq (Nat.shiftRight X {half}) HI = true"))
    out.append(("split_hi/div_pow2", f"Nat.beq (Nat.div X (Nat.pow 2 {half})) HI = true"))
    out.append(("split_hi/div_lit", f"Nat.beq (Nat.div X POWH) HI = true"))
    out.append(("split_hi/div_inst", f"Nat.beq (X / 2 ^ {half}) HI = true"))
    out.append(("split_hi/api_high", f"Nat.beq (PackedNat.high {half} {half} PX).val HI = true"))
    out.append(("join_halves/lor_shift", f"Nat.beq (Nat.lor LO (Nat.shiftLeft HI {half})) X = true"))
    out.append(("join_halves/add_mul_pow2", f"Nat.beq (Nat.add LO (Nat.mul (Nat.pow 2 {half}) HI)) X = true"))
    out.append(("join_halves/add_mul_lit", f"Nat.beq (Nat.add LO (Nat.mul POWH HI)) X = true"))
    out.append(("join_halves/add_mul_inst", f"Nat.beq (LO + 2 ^ {half} * HI) X = true"))
    out.append(("join_halves/api_join", f"Nat.beq (PackedNat.join PLO PHI).val X = true"))
    # The public named API (`PackedW.lowHalf`/`highHalf`/`ofHalves`, `getByte`, `setByte`, bytes).
    if width in NAMED:
        nm = f"Packed{width}"
        out.append(("named_lowHalf/api", f"Nat.beq ({nm}.lowHalf PX).val LO = true"))
        out.append(("named_highHalf/api", f"Nat.beq ({nm}.highHalf PX).val HI = true"))
        out.append(("named_ofHalves/api", f"Nat.beq ({nm}.ofHalves PLO PHI).val X = true"))
        j = byte_ix["mid"]
        out.append(("named_getByte_mid/api", f"Nat.beq ((PX : {nm}).getByte {j}).toNat {(x >> (8 * j)) & 255} = true"))
        bj = 0xA5 ^ ((x >> (8 * j)) & 255)
        out.append(("named_setByte_mid/api", f"Nat.beq ((PX : {nm}).setByte {j} {bj}).val {setslice(x, 8 * j, 8, bj)} = true"))
        out.append(("named_bytes/toListLE_leVal", f"Nat.beq (KBytes.leVal (PX : {nm}).toListLE) X = true"))
        out.append(("named_bytes/ofListLE?_roundtrip", f"decide ((PackedNat.ofListLE? (PX : {nm}).toListLE : Option {nm}) = some PX) = true"))
    # 64-bit lane update in the middle.
    lane = lanes // 2 if lanes > 1 else 0
    y = 0x0123456789ABCDEF
    exp = setslice(x, 64 * lane, 64, y)
    defs.append(f"def EXP_lane : Nat := {exp}")
    out.append(("setlane64_mid/xor_shift", f"Nat.beq (PackedNat.setSlice X {64 * lane} 64 {y}) EXP_lane = true"))
    out.append(("setlane64_mid/arith_divmod", f"Nat.beq (Nat.add (Nat.mod X (Nat.pow 2 {64 * lane})) (Nat.mul (Nat.pow 2 {64 * lane}) (Nat.add {y} (Nat.mul 18446744073709551616 (Nat.div X (Nat.pow 2 {64 * lane + 64})))))) EXP_lane = true"))
    # Scans: xor of all 64-bit lanes.
    acc = 0
    for k in range(lanes):
        acc ^= (x >> (64 * k)) & M64
    out.append(("scan64/loop_overhead", f"Nat.beq (noop {lanes} 0) {lanes} = true"))
    out.append(("scan64/shift_walk", f"Nat.beq (walkXor {lanes} X 0) {acc} = true"))
    out.append(("scan64/indexed_shift", f"Nat.beq (idxXor X {lanes} 0 0) {acc} = true"))
    out.append(("scan64/indexed_div", f"Nat.beq (idxXorDiv X {lanes} 0 0) {acc} = true"))
    out.append(("scan64/indexed_bitvec", f"Nat.beq (idxXorBV BX {lanes} 0 0) {acc} = true"))
    for leaf in LEAVES:
        if leaf < width:
            out.append((f"scan64/tree{leaf}_walk", f"Nat.beq (T.walkXor TR{leaf} {leaf // 64} 0) {acc} = true"))
    # Promotion (single -> tree) and demotion (tree -> single), compared in full.
    for leaf in LEAVES:
        if leaf < width:
            h = (width // leaf).bit_length() - 1
            defs.append(f"def TR{leaf} : T := {tree_lit(x, width, leaf)}")
            defs.append(f"def TR{leaf}b : T := {tree_lit(x, width, leaf)}")
            out.append((f"promote/tree{leaf}", f"T.beq (T.ofNat {h} {width // 2} X) TR{leaf}b = true"))
            out.append((f"promote/tree{leaf}_eq_only", f"T.beq TR{leaf} TR{leaf}b = true"))
            out.append((f"demote/tree{leaf}", f"Nat.beq (T.toNat TR{leaf} {width // 2}) X = true"))
    # Trees must be defined before the cases that use them.
    defs.sort(key=lambda d: 0 if d.startswith(("def X", "def BX", "def TR", "def LO", "def HI")) else 1)
    return defs, out


def run_file(width, defs, cs, reps, cap_s, order_seed):
    order = list(cs)
    random.Random(order_seed).shuffle(order)
    # `control` and `eq_only` first, so every file measures them.
    order.sort(key=lambda c: 0 if c[0] in ("control", "eq_only") else 1)
    text = HEADER + "\n".join(defs) + "\n\n" + "\n".join(
        f"#kb {tag.replace('/', '.')} {reps} ({claim})" for tag, claim in order) + "\n"
    results = []
    with tempfile.TemporaryDirectory() as scratch:
        src = Path(scratch, f"PackedNatBench{width}.lean")
        src.write_text(text)
        start = time.monotonic()
        proc = subprocess.Popen(["lake", "env", "lean", str(src)], stdout=subprocess.PIPE,
                                stderr=subprocess.PIPE, text=True)
        timed_out = False
        try:
            stdout, stderr = proc.communicate(timeout=cap_s)
        except subprocess.TimeoutExpired:
            proc.kill()
            stdout, stderr = proc.communicate()
            timed_out = True
        wall = time.monotonic() - start
        for line in stdout.splitlines():
            parts = line.split("\t")
            if len(parts) == 4 and parts[0] == "KB":
                results.append((parts[1].replace(".", "/", 1) if "." in parts[1] else parts[1],
                                int(parts[2]), int(parts[3]) / 1e6))
        if proc.returncode != 0 and not timed_out:
            sys.stderr.write(f"width {width}: lean exited {proc.returncode}\n{stdout[-3000:]}\n{stderr[-3000:]}\n")
    return results, timed_out, wall


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--widths", default=",".join(map(str, WIDTHS)))
    ap.add_argument("--runs", type=int, default=3, help="separate Lean processes per width")
    ap.add_argument("--reps", type=int, default=5, help="checks per case per process")
    ap.add_argument("--cap-s", type=float, default=900, help="wall-clock cap per process")
    ap.add_argument("--only", default="")
    ap.add_argument("--raw", default="", help="write every sample here (TSV)")
    o = ap.parse_args()
    raw = []
    capped = []
    for width in map(int, o.widths.split(",")):
        defs, cs = cases(width)
        cs = [c for c in cs if not o.only or c[0] in ("control",) or re.search(o.only, c[0])]
        for run in range(o.runs):
            res, timed_out, wall = run_file(width, defs, cs, o.reps, o.cap_s, 1000 * width + run)
            done = {t for t, _, _ in res}
            for tag, _ in cs:
                if tag not in done:
                    capped.append((width, run, tag, "timeout" if timed_out else "missing"))
            raw += [(width, run, t, r, ms) for t, r, ms in res]
            sys.stderr.write(f"width {width} run {run}: {len(res)} samples, {wall:.1f}s"
                             f"{' (CAPPED)' if timed_out else ''}\n")
    if o.raw:
        # One line per (width, run, case): the per-check times of its reps, in order, in µs.
        grouped = {}
        for w, run, t, r, ms in raw:
            grouped.setdefault((w, run, t), []).append((r, ms))
        with open(o.raw, "w") as f:
            f.write("width\trun\tcase\tus_per_rep\n")
            for (w, run, t), xs in grouped.items():
                f.write(f"{w}\t{run}\t{t}\t{','.join(f'{ms * 1000:.1f}' for _, ms in sorted(xs))}\n")
    by = {}
    for w, run, t, r, ms in raw:
        by.setdefault((w, t), []).append(ms)
    print("width\tcase\tn\tmedian_ms\tmin_ms\tmax_ms\tnet_median_ms")
    for (w, t), xs in sorted(by.items(), key=lambda kv: (kv[0][0], kv[0][1])):
        ctrl = statistics.median(by.get((w, "control"), [0.0]))
        med = statistics.median(xs)
        print(f"{w}\t{t}\t{len(xs)}\t{med:.4f}\t{min(xs):.4f}\t{max(xs):.4f}\t{med - ctrl:.4f}")
    for w, run, t, why in capped:
        print(f"{w}\t{t}\tCAPPED\trun={run}\t{why}\t\t")


if __name__ == "__main__":
    main()
