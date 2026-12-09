/-! Kernel hot-path candidates for full 1024-byte BLAKE3 chunks and chaining-value trees.

Prepended to the file `bench.py` generates; not a library module and **not proved** (benchmark
only). The proved version of the `V2` path is `Silmaril.Crypto.Blake3.Wide`; see `README.md` for
the order in which these were tried. Every candidate
is checked by the kernel against the same expected value as the library baseline
(`Silmaril.Crypto.Blake3.Swar`), which comes from the independent Python reference.

**Lane-major wide rows.** A row holds `4 k` slots of 64 bits; lane `l` of instance `j` sits in
slot `l * k + j`. With `k = 1` this is the library's row layout. A lane rotation by `s` lanes is a
rotation of the whole row by `64 k s` bits, and a message vector is four *planes* (one word of
every instance, `k` slots each) placed `64 k` bits apart, so every step of `G` costs the same
number of `Nat` operations for any `k`. Only the numbers get wider.
-/

namespace ChunkPerf

open Silmaril.Crypto.Blake3

/-- `pat` repeated `n` times with the given period (in bits). -/
def rep (pat period n : Nat) : Nat := Nat.mul pat (Nat.div (Nat.sub (2 ^ (period * n)) 1) (Nat.sub (2 ^ period) 1))

/-- Width parameters for `k` instances: lane mask `L`, rotation multiplier `R = 2^(256k) + 1`, row
mask `W`, lane width `u = 64 k` (and `2u`, `3u`), and the IV rows. -/
structure P where
  L : Nat
  R : Nat
  W : Nat
  u : Nat
  u2 : Nat
  u3 : Nat
  ones : Nat
  ivA : Nat
  ivB : Nat
  ivC : Nat

def iv32 (i : Nat) : Nat := Swar.word Swar.ivNat i

/-- Lanes `w x y z` given as planes of width `u`. -/
def gatherU (u w x y z : Nat) : Nat :=
  Nat.add w (Nat.shiftLeft (Nat.add x (Nat.shiftLeft (Nat.add y (Nat.shiftLeft z u)) u)) u)

def mkP (k : Nat) : P :=
  let ones := rep 1 64 k
  let u := 64 * k
  ⟨rep 0xFFFFFFFF 64 (4 * k), 2 ^ (256 * k) + 1, 2 ^ (256 * k) - 1, u, 2 * u, 3 * u, ones,
    gatherU u (iv32 0 * ones) (iv32 1 * ones) (iv32 2 * ones) (iv32 3 * ones),
    gatherU u (iv32 4 * ones) (iv32 5 * ones) (iv32 6 * ones) (iv32 7 * ones),
    gatherU u (iv32 0 * ones) (iv32 1 * ones) (iv32 2 * ones) (iv32 3 * ones)⟩

/-! ## Lane operations (multiplication replaces `x + x <<< n`) -/

def add2 (L x y : Nat) : Nat := Nat.land (Nat.add x y) L
def add3 (L x y z : Nat) : Nat := Nat.land (Nat.add (Nat.add x y) z) L
/-- Lane-wise rotate right by `n`: `x * (2^32 + 1)` duplicates each lane into its slot. -/
def rotr (L x n : Nat) : Nat := Nat.land (Nat.shiftRight (Nat.mul x 4294967297) n) L
/-- Rotate the lanes of a row by `s` bits (`s = 64 k * lanes`). -/
def lrot (R W x s : Nat) : Nat := Nat.land (Nat.shiftRight (Nat.mul x R) s) W

def g (L : Nat) (r : Swar.Rows) (mx my : Nat) : Swar.Rows :=
  let a := add3 L r.a r.b mx
  let d := rotr L (Nat.xor r.d a) 16
  let c := add2 L r.c d
  let b := rotr L (Nat.xor r.b c) 12
  let a := add3 L a b my
  let d := rotr L (Nat.xor d a) 8
  let c := add2 L c d
  let b := rotr L (Nat.xor b c) 7
  ⟨a, b, c, d⟩

def round (p : P) (r : Swar.Rows) (m : Swar.Msg) : Swar.Rows :=
  let r := g p.L r (gatherU p.u m.m0 m.m2 m.m4 m.m6) (gatherU p.u m.m1 m.m3 m.m5 m.m7)
  let r := g p.L ⟨r.a, lrot p.R p.W r.b p.u, lrot p.R p.W r.c p.u2, lrot p.R p.W r.d p.u3⟩
    (gatherU p.u m.m8 m.m10 m.m12 m.m14) (gatherU p.u m.m9 m.m11 m.m13 m.m15)
  ⟨r.a, lrot p.R p.W r.b p.u3, lrot p.R p.W r.c p.u2, lrot p.R p.W r.d p.u⟩

def rounds (p : P) (r : Swar.Rows) (m : Swar.Msg) : Swar.Rows :=
  let r := round p r m
  let m := m.permute
  let r := round p r m
  let m := m.permute
  let r := round p r m
  let m := m.permute
  let r := round p r m
  let m := m.permute
  let r := round p r m
  let m := m.permute
  let r := round p r m
  round p r m.permute

/-- One compression on rows: chaining value rows `a b`, `d` row, message planes; returns the
output chaining value rows `(a ^^^ c, b ^^^ d)` in `a b`. -/
def step (p : P) (a b d : Nat) (m : Swar.Msg) : Swar.Rows :=
  let r := rounds p ⟨a, b, p.ivC, d⟩ m
  ⟨Nat.xor r.a r.c, Nat.xor r.b r.d, 0, 0⟩

/-- Two rows of one instance (`k = 1`) to the packed 256-bit chaining value: three
shift/or/mask halvings instead of eight lane extractions. -/
def pack1 (lo hi : Nat) : Nat :=
  let z := Nat.lor lo (Nat.shiftLeft hi 256)
  let z := Nat.land (Nat.lor z (Nat.shiftRight z 32)) 0x0000000000000000FFFFFFFFFFFFFFFF0000000000000000FFFFFFFFFFFFFFFF0000000000000000FFFFFFFFFFFFFFFF0000000000000000FFFFFFFFFFFFFFFF
  let z := Nat.land (Nat.lor z (Nat.shiftRight z 64)) 0x00000000000000000000000000000000FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF00000000000000000000000000000000FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF
  Nat.land (Nat.lor z (Nat.shiftRight z 128)) 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF

/-! ## One instance (`k = 1`) -/

def P1 : P := mkP 1

/-- One compression with the library's calling convention (packed `cv`, `block`). -/
def compress1 (cv block counter blockLen flags : Nat) : Nat :=
  let r := step P1 (Swar.spread cv) (Swar.spread (Nat.shiftRight cv 128))
    (Swar.gather (Swar.word counter 0) (Swar.word counter 1) (Swar.word blockLen 0) (Swar.word flags 0))
    (Swar.Msg.ofNat block)
  pack1 r.a r.b

/-- Block `t` of a chunk value (any width: higher bits are ignored by `Msg.ofNat`). -/
def msgAt (v t : Nat) : Swar.Msg := Swar.Msg.ofNat (Nat.shiftRight v (Nat.mul 512 t))

/-- Middle blocks `t .. t + n` (flags 0), chaining value kept in row form. -/
def mid1 (v d : Nat) : Nat → Nat → Swar.Rows → Swar.Rows
  | 0, _, r => r
  | n + 1, t, r => mid1 v d n (Nat.succ t) (step P1 r.a r.b d (msgAt v t))

/-- The chaining value of a full 1024-byte chunk (`v < 2 ^ 8192`, little-endian), chunk counter
`idx`; the chaining value stays in row form between blocks. -/
def chunk1 (idx v : Nat) : Nat :=
  let d := Swar.gather (Swar.word idx 0) (Swar.word idx 1) 64 0
  let r := step P1 P1.ivA P1.ivB (Nat.add d 0x1000000000000000000000000000000000000000000000000) (msgAt v 0)
  let r := mid1 v d 14 1 r
  let r := step P1 r.a r.b (Nat.add d 0x2000000000000000000000000000000000000000000000000) (msgAt v 15)
  pack1 r.a r.b

/-- Same, from two 4096-bit sectors (bytes `0..512` and `512..1024`) without joining them. -/
def chunk1Sectors (idx s0 s1 : Nat) : Nat :=
  let d := Swar.gather (Swar.word idx 0) (Swar.word idx 1) 64 0
  let r := step P1 P1.ivA P1.ivB (Nat.add d 0x1000000000000000000000000000000000000000000000000) (msgAt s0 0)
  let r := mid1 s0 d 7 1 r
  let r := mid1 s1 d 7 0 r
  let r := step P1 r.a r.b (Nat.add d 0x2000000000000000000000000000000000000000000000000) (msgAt s1 7)
  pack1 r.a r.b

/-- Middle blocks from a list of sixteen 512-bit blocks. -/
def midList (d : Nat) : List Nat → Swar.Rows → Swar.Rows
  | [], r => r
  | [_], r => r
  | m :: ms, r => midList d ms (step P1 r.a r.b d (Swar.Msg.ofNat m))

/-- Same, from sixteen 512-bit blocks in a list. -/
def chunk1Blocks (idx : Nat) (blocks : List Nat) : Nat :=
  let d := Swar.gather (Swar.word idx 0) (Swar.word idx 1) 64 0
  match blocks with
  | b0 :: rest =>
    let r := step P1 P1.ivA P1.ivB (Nat.add d 0x1000000000000000000000000000000000000000000000000) (Swar.Msg.ofNat b0)
    let r := midList d rest r
    let r := step P1 r.a r.b (Nat.add d 0x2000000000000000000000000000000000000000000000000) (Swar.Msg.ofNat (rest.getLastD 0))
    pack1 r.a r.b
  | [] => 0

/-- Parent of two packed chaining values, `k = 1`; the initial rows are constants. -/
def parent1 (root : Bool) (l r : Nat) : Nat :=
  let o := step P1 P1.ivA P1.ivB (Swar.gather 0 0 64 (if root then 12 else 4))
    (Swar.Msg.ofNat (Nat.add l (Nat.shiftLeft r 256)))
  pack1 o.a o.b

/-! ## `k` instances at once -/

/-- Bit-reversal order of `2 ^ p` instances: slot `j` holds instance `ord p j`. With this order the
left children of a level are its low half of slots and the right children its high half. -/
def ord : Nat → List Nat
  | 0 => [0]
  | p + 1 => (ord p).map (2 * ·) ++ (ord p).map (2 * · + 1)

/-- Plane of word `w` of each value, slot `j` holding value `vals[j]`. -/
def plane (w : Nat) (vals : List Nat) : Nat :=
  vals.foldr (fun v acc => Nat.add (Swar.word v w) (Nat.shiftLeft acc 64)) 0

/-- Message planes of block `t` of every chunk (chunks already in slot order). -/
def msgPlanes (vals : List Nat) (t : Nat) : Swar.Msg :=
  let vs := vals.map fun v => Nat.shiftRight v (Nat.mul 512 t)
  ⟨plane 0 vs, plane 1 vs, plane 2 vs, plane 3 vs, plane 4 vs, plane 5 vs, plane 6 vs, plane 7 vs,
    plane 8 vs, plane 9 vs, plane 10 vs, plane 11 vs, plane 12 vs, plane 13 vs, plane 14 vs, plane 15 vs⟩

/-- The `d` row of `k` chunks with counters `ctrs` (slot order), block length 64. -/
def dRowW (p : P) (ctrs : List Nat) : Nat :=
  gatherU p.u (plane 0 ctrs) (plane 1 ctrs) (Nat.mul 64 p.ones) 0

def midW (p : P) (vals : List Nat) (d : Nat) : Nat → Nat → Swar.Rows → Swar.Rows
  | 0, _, r => r
  | n + 1, t, r => midW p vals d n (Nat.succ t) (step p r.a r.b d (msgPlanes vals t))

/-- Chaining values of `k` full chunks in row form (slot `j` = `vals[j]`, counter `ctrs[j]`). -/
def chunksW (p : P) (ctrs vals : List Nat) : Swar.Rows :=
  let d := dRowW p ctrs
  let r := step p p.ivA p.ivB (Nat.add d (Nat.shiftLeft p.ones p.u3)) (msgPlanes vals 0)
  let r := midW p vals d 14 1 r
  step p r.a r.b (Nat.add d (Nat.shiftLeft (Nat.mul 2 p.ones) p.u3)) (msgPlanes vals 15)

/-- Lane `l` plane (width `k` slots) of a row of width `k`. -/
def lanePlane (u x l : Nat) : Nat := Nat.land (Nat.shiftRight x (Nat.mul u l)) (Nat.sub (Nat.shiftLeft 1 u) 1)

/-- One parent level: `2m` chaining values in rows of width `2m` (left children in slots
`0..m`, right children in `m..2m`) to `m` parents in rows of width `m`. -/
def parentsW (p : P) (root : Bool) (u2 : Nat) (cv : Swar.Rows) : Swar.Rows :=
  let half := fun x l => Nat.land (Nat.shiftRight x (Nat.mul u2 l)) (Nat.sub (Nat.shiftLeft 1 p.u) 1)
  let high := fun x l => Nat.land (Nat.shiftRight x (Nat.add (Nat.mul u2 l) p.u)) (Nat.sub (Nat.shiftLeft 1 p.u) 1)
  let m : Swar.Msg := ⟨half cv.a 0, half cv.a 1, half cv.a 2, half cv.a 3, half cv.b 0, half cv.b 1,
    half cv.b 2, half cv.b 3, high cv.a 0, high cv.a 1, high cv.a 2, high cv.a 3, high cv.b 0,
    high cv.b 1, high cv.b 2, high cv.b 3⟩
  step p p.ivA p.ivB (gatherU p.u 0 0 (Nat.mul 64 p.ones) (Nat.mul (if root then 12 else 4) p.ones)) m

/-- Reduce rows of width `2 ^ q` to one chaining value (root-flagged at the top if `root`). -/
def reduceW (root : Bool) : Nat → Swar.Rows → Swar.Rows
  | 0, r => r
  | q + 1, r => reduceW root q (parentsW (mkP (2 ^ q)) (root && q == 0) (64 * 2 ^ (q + 1)) r)

/-- Rows of width `2 ^ q` from packed chaining values (slot order). -/
def cvRowsW (p : P) (cvs : List Nat) : Swar.Rows :=
  ⟨gatherU p.u (plane 0 cvs) (plane 1 cvs) (plane 2 cvs) (plane 3 cvs),
    gatherU p.u (plane 4 cvs) (plane 5 cvs) (plane 6 cvs) (plane 7 cvs), 0, 0⟩

/-- `2 ^ q` full chunks (chunk counters `first ..`) to their subtree chaining value or, if `root`
and `q > 0`, the root output. -/
def treeW (root : Bool) (q first : Nat) (vals : List Nat) : Nat :=
  let o := ord q
  let p := mkP (2 ^ q)
  let r := chunksW p (o.map (first + ·)) (o.map fun j => vals.getD j 0)
  let r := reduceW root q r
  pack1 r.a r.b

/-- `2 ^ q` precomputed chaining values to the subtree chaining value or root output. -/
def cvTreeW (root : Bool) (q : Nat) (cvs : List Nat) : Nat :=
  let o := ord q
  let r := reduceW root q (cvRowsW (mkP (2 ^ q)) (o.map fun j => cvs.getD j 0))
  pack1 r.a r.b

/-- Two-level combiner: four chaining values to their subtree chaining value (or root output):
one 2-wide parent level, then one parent. -/
def fuse4 (root : Bool) (c0 c1 c2 c3 : Nat) : Nat := cvTreeW root 2 [c0, c1, c2, c3]

/-! ## Baselines built from the library -/

/-- Left-balanced tree of `parentNat` over packed chaining values (the library path). -/
def cvTreeLib (root : Bool) : Nat → List Nat → Nat
  | 0, cvs => cvs.headD 0
  | q + 1, cvs =>
    Swar.parentNat root (cvTreeLib false q (cvs.take (2 ^ q))) (cvTreeLib false q (cvs.drop (2 ^ q)))

/-- Left-balanced tree of `parentNat` over any number `≥ 1` of chaining values. -/
def cvTreeLibN (root : Bool) (cvs : List Nat) : Nat :=
  go root cvs.length cvs
where
  go (root : Bool) : Nat → List Nat → Nat
    | 0, cvs => cvs.headD 0
    | fuel + 1, cvs =>
      if cvs.length ≤ 1 then cvs.headD 0 else
      let k := 2 ^ (Nat.log2 (cvs.length - 1))
      Swar.parentNat root (go false fuel (cvs.take k)) (go false fuel (cvs.drop k))

/-- Any number of full chunks with the library. -/
def treeLibN (root : Bool) (first : Nat) (vals : List Nat) : Nat :=
  cvTreeLibN root (vals.zipIdx.map fun (v, j) => Swar.chunkOutputNat false (first + j) 1024 v)

/-- `2 ^ q` full chunks with the library: `chunkOutputNat` per chunk, then `parentNat`. -/
def treeLib (root : Bool) (q first : Nat) (vals : List Nat) : Nat :=
  cvTreeLib root q (vals.zipIdx.map fun (v, j) => Swar.chunkOutputNat false (first + j) 1024 v)

/-! ## Fast transposition: SWAR spread instead of per-word extraction -/

def spreadStep (x sh M : Nat) : Nat := Nat.land (Nat.lor x (Nat.shiftLeft x sh)) M

/-- Mask of the blocks of `2^e` words at stride `2^e S`, for `2^n` words in total. -/
def spreadMask (n S e : Nat) : Nat := rep (2 ^ (32 * 2 ^ e) - 1) (2 ^ e * S) (2 ^ (n - e))

/-- Words of `v` (`2^n` of them) moved from stride 32 to stride `S ≥ 64`: `n` mask steps. -/
def spreadW (n S v : Nat) : Nat :=
  let rec go : Nat → Nat → Nat
    | 0, x => x
    | e + 1, x => go e (spreadStep x (2 ^ e * (S - 32)) (spreadMask n S e))
  go n (Nat.mod v (2 ^ (32 * 2 ^ n)))

/-- All chunks (slot order) interleaved: word `i` of chunk `j` at bit `S i + 64 j`, `S = 64 k`. -/
def interleave (n S : Nat) (vals : List Nat) : Nat :=
  vals.foldr (fun v acc => Nat.add (spreadW n S v) (Nat.shiftLeft acc 64)) 0

/-- Message planes of block `t` from the interleaved chunks. -/
def msgZ (S Z t : Nat) : Swar.Msg :=
  let z := Nat.land (Nat.shiftRight Z (Nat.mul (Nat.mul 16 S) t)) (Nat.sub (2 ^ (Nat.mul 16 S)) 1)
  let M := Nat.sub (2 ^ S) 1
  let w := fun i => Nat.land (Nat.shiftRight z (Nat.mul S i)) M
  ⟨w 0, w 1, w 2, w 3, w 4, w 5, w 6, w 7, w 8, w 9, w 10, w 11, w 12, w 13, w 14, w 15⟩

def midZ (p : P) (Z d : Nat) : Nat → Nat → Swar.Rows → Swar.Rows
  | 0, _, r => r
  | n + 1, t, r => midZ p Z d n (Nat.succ t) (step p r.a r.b d (msgZ p.u Z t))

/-- Chaining values of `k` full chunks in row form, transposed by `interleave`. -/
def chunksZ (p : P) (ctrs vals : List Nat) : Swar.Rows :=
  let Z := interleave 8 p.u vals
  let d := dRowW p ctrs
  let r := step p p.ivA p.ivB (Nat.add d (Nat.shiftLeft p.ones p.u3)) (msgZ p.u Z 0)
  let r := midZ p Z d 14 1 r
  step p r.a r.b (Nat.add d (Nat.shiftLeft (Nat.mul 2 p.ones) p.u3)) (msgZ p.u Z 15)

/-- `2 ^ q` full chunks to the subtree chaining value / root output, fast transposition. -/
def treeZ (root : Bool) (q first : Nat) (vals : List Nat) : Nat :=
  let o := ord q
  let p := mkP (2 ^ q)
  let r := chunksZ p (o.map (first + ·)) (o.map fun j => vals.getD j 0)
  let r := reduceW root q r
  pack1 r.a r.b

/-- Rows of width `k = 2^q` straight from packed chaining values (slot order), by spreading the
eight words of each to stride `64 k`: the low four planes are row `a`, the high four row `b`. -/
def cvRowsZ (S : Nat) (cvs : List Nat) : Swar.Rows :=
  let Z := cvs.foldr (fun v acc => Nat.add (spreadW 3 S v) (Nat.shiftLeft acc 64)) 0
  ⟨Nat.land Z (Nat.sub (2 ^ (Nat.mul 4 S)) 1), Nat.shiftRight Z (Nat.mul 4 S), 0, 0⟩

def cvTreeZ (root : Bool) (q : Nat) (cvs : List Nat) : Nat :=
  let o := ord q
  let r := reduceW root q (cvRowsZ (64 * 2 ^ q) (o.map fun j => cvs.getD j 0))
  pack1 r.a r.b

/-- Chaining values of `2^q` chunks only (no parents): the leaf stage, packed and concatenated
in chunk order (`cv_0 + 2^256 cv_1 + ...`). -/
def leavesZ (q first : Nat) (vals : List Nat) : Nat :=
  let o := ord q
  let k := 2 ^ q
  let p := mkP k
  let r := chunksZ p (o.map (first + ·)) (o.map fun j => vals.getD j 0)
  (o.zipIdx).foldl (fun acc (j, s) =>
    Nat.add acc (Nat.shiftLeft (pack1 (gatherU 64 (lanePlane p.u r.a 0 |> (Nat.shiftRight · (64 * s)) |> (Nat.land · 0xFFFFFFFF))
        (Nat.land (Nat.shiftRight (lanePlane p.u r.a 1) (64 * s)) 0xFFFFFFFF)
        (Nat.land (Nat.shiftRight (lanePlane p.u r.a 2) (64 * s)) 0xFFFFFFFF)
        (Nat.land (Nat.shiftRight (lanePlane p.u r.a 3) (64 * s)) 0xFFFFFFFF))
      (gatherU 64 (Nat.land (Nat.shiftRight (lanePlane p.u r.b 0) (64 * s)) 0xFFFFFFFF)
        (Nat.land (Nat.shiftRight (lanePlane p.u r.b 1) (64 * s)) 0xFFFFFFFF)
        (Nat.land (Nat.shiftRight (lanePlane p.u r.b 2) (64 * s)) 0xFFFFFFFF)
        (Nat.land (Nat.shiftRight (lanePlane p.u r.b 3) (64 * s)) 0xFFFFFFFF))) (256 * j))) 0

/-- Library leaf stage for comparison: `2^q` chunk chaining values, concatenated. -/
def leavesLib (first : Nat) (vals : List Nat) : Nat :=
  vals.zipIdx.foldr (fun (v, j) acc => Nat.add (Swar.chunkOutputNat false (first + j) 1024 v) (Nat.shiftLeft acc 256)) 0

/-! ## Version 2: inlined `G`, `Nat.rec` loops, bit-reversed slots without list indexing -/

namespace V2

/-- `G` with every operation inlined (no helper unfolding); `x * (2^32 + 1)` duplicates lanes. -/
def g (L : Nat) (r : Swar.Rows) (mx my : Nat) : Swar.Rows :=
  let a := Nat.land (Nat.add (Nat.add r.a r.b) mx) L
  let d := Nat.land (Nat.shiftRight (Nat.mul (Nat.xor r.d a) 4294967297) 16) L
  let c := Nat.land (Nat.add r.c d) L
  let b := Nat.land (Nat.shiftRight (Nat.mul (Nat.xor r.b c) 4294967297) 12) L
  let a := Nat.land (Nat.add (Nat.add a b) my) L
  let d := Nat.land (Nat.shiftRight (Nat.mul (Nat.xor d a) 4294967297) 8) L
  let c := Nat.land (Nat.add c d) L
  let b := Nat.land (Nat.shiftRight (Nat.mul (Nat.xor b c) 4294967297) 7) L
  ⟨a, b, c, d⟩

def round (p : P) (r : Swar.Rows) (m : Swar.Msg) : Swar.Rows :=
  let r := g p.L r (gatherU p.u m.m0 m.m2 m.m4 m.m6) (gatherU p.u m.m1 m.m3 m.m5 m.m7)
  let r := g p.L ⟨r.a, lrot p.R p.W r.b p.u, lrot p.R p.W r.c p.u2, lrot p.R p.W r.d p.u3⟩
    (gatherU p.u m.m8 m.m10 m.m12 m.m14) (gatherU p.u m.m9 m.m11 m.m13 m.m15)
  ⟨r.a, lrot p.R p.W r.b p.u3, lrot p.R p.W r.c p.u2, lrot p.R p.W r.d p.u⟩

def rounds (p : P) (r : Swar.Rows) (m : Swar.Msg) : Swar.Rows :=
  let r := round p r m
  let m := m.permute
  let r := round p r m
  let m := m.permute
  let r := round p r m
  let m := m.permute
  let r := round p r m
  let m := m.permute
  let r := round p r m
  let m := m.permute
  let r := round p r m
  round p r m.permute

def step (p : P) (a b d : Nat) (m : Swar.Msg) : Swar.Rows :=
  let r := rounds p ⟨a, b, p.ivC, d⟩ m
  ⟨Nat.xor r.a r.c, Nat.xor r.b r.d, 0, 0⟩

/-- Bit reversal of the low `q` bits of `j`. -/
def brev (q j : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun _ acc => acc)
    (fun _ ih j acc => ih (Nat.shiftRight j 1) (Nat.add (Nat.add acc acc) (Nat.land j 1))) q j 0

/-- `Σ_j f(vals[j]) <<< 64 (brev q j)`: one pass over the list, no indexing. -/
def scatter (q : Nat) (f : Nat → Nat) (vals : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat → Nat → Nat) (fun _ acc => acc)
    (fun v _ ih j acc => ih (Nat.succ j) (Nat.add acc (Nat.shiftLeft (f v) (Nat.mul 64 (brev q j)))))
    vals 0 0

/-- `Σ_j g(j) <<< 64 (brev q j)` for `j < 2^q`. -/
def scatterIdx (q : Nat) (f : Nat → Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun acc => acc)
    (fun j ih acc => ih (Nat.add acc (Nat.shiftLeft (f j) (Nat.mul 64 (brev q j))))) (2 ^ q) 0

/-- Sixteen message planes of block `t`. -/
def msgZ (S Z t : Nat) : Swar.Msg :=
  let z := Nat.shiftRight Z (Nat.mul (Nat.mul 16 S) t)
  let M := Nat.sub (2 ^ S) 1
  let w := fun i => Nat.land (Nat.shiftRight z (Nat.mul S i)) M
  ⟨w 0, w 1, w 2, w 3, w 4, w 5, w 6, w 7, w 8, w 9, w 10, w 11, w 12, w 13, w 14, w 15⟩

/-- The sixteen blocks of `k` chunks (blocks `0` and `15` flagged), middle blocks `1 … 14` by
`Nat.rec` with an explicit block counter. -/
def chainOrdered (p : P) (Z d : Nat) : Swar.Rows :=
  let r := step p p.ivA p.ivB (Nat.add d (Nat.shiftLeft p.ones p.u3)) (msgZ p.u Z 0)
  let r := Nat.rec (motive := fun _ => Nat → Swar.Rows → Swar.Rows) (fun _ r => r)
    (fun _ ih t r => ih (Nat.succ t) (step p r.a r.b d (msgZ p.u Z t))) 14 1 r
  step p r.a r.b (Nat.add d (Nat.shiftLeft (Nat.mul 2 p.ones) p.u3)) (msgZ p.u Z 15)

/-- Leaf stage for `2^q` full chunks (natural order, counters `first + j`), in rows with chunk
`j` in slot `brev q j`. -/
def leafRows (q first : Nat) (vals : List Nat) : P × Swar.Rows :=
  let k := 2 ^ q
  let p := mkP k
  let S := p.u
  let Z := scatter q (spreadW 8 S) vals
  let c0 := scatterIdx q fun j => Nat.land (Nat.add first j) 0xFFFFFFFF
  let c1 := scatterIdx q fun j => Nat.land (Nat.shiftRight (Nat.add first j) 32) 0xFFFFFFFF
  let d := gatherU S c0 c1 (Nat.mul 64 p.ones) 0
  (p, chainOrdered p Z d)

/-- One parent level on rows of width `2m` (lane width `u2`), output width `m`. -/
def parents (p : P) (root : Bool) (u2 : Nat) (cv : Swar.Rows) : Swar.Rows :=
  let M := Nat.sub (Nat.shiftLeft 1 p.u) 1
  let lo := fun x l => Nat.land (Nat.shiftRight x (Nat.mul u2 l)) M
  let hi := fun x l => Nat.land (Nat.shiftRight x (Nat.add (Nat.mul u2 l) p.u)) M
  step p p.ivA p.ivB (gatherU p.u 0 0 (Nat.mul 64 p.ones) (Nat.mul (if root then 12 else 4) p.ones))
    ⟨lo cv.a 0, lo cv.a 1, lo cv.a 2, lo cv.a 3, lo cv.b 0, lo cv.b 1, lo cv.b 2, lo cv.b 3,
      hi cv.a 0, hi cv.a 1, hi cv.a 2, hi cv.a 3, hi cv.b 0, hi cv.b 1, hi cv.b 2, hi cv.b 3⟩

/-- The `q` parent levels, input width `w = 2^q` halving each level; the last is root-flagged
if `root`. -/
def reduceOrdered (root : Bool) (q : Nat) (r : Swar.Rows) : Swar.Rows :=
  Nat.rec (motive := fun _ => Nat → Swar.Rows → Swar.Rows) (fun _ r => r)
    (fun _ ih w r => ih (Nat.shiftRight w 1)
      (parents (mkP (Nat.shiftRight w 1)) (root && w == 2) (Nat.mul 64 w) r)) q (2 ^ q) r

def treeZ (root : Bool) (q first : Nat) (vals : List Nat) : Nat :=
  let (_, r) := leafRows q first vals
  let r := reduceOrdered root q r
  pack1 r.a r.b

def cvTreeZ (root : Bool) (q : Nat) (cvs : List Nat) : Nat :=
  let S := 64 * 2 ^ q
  let Z := scatter q (spreadW 3 S) cvs
  let r := reduceOrdered root q ⟨Nat.land Z (Nat.sub (2 ^ (Nat.mul 4 S)) 1), Nat.shiftRight Z (Nat.mul 4 S), 0, 0⟩
  pack1 r.a r.b

/-- Leaf chaining values of `2^q` chunks, packed and concatenated in chunk order. -/
def leavesZ (q first : Nat) (vals : List Nat) : Nat :=
  let (p, r) := leafRows q first vals
  let S := p.u
  let Z := Nat.add r.a (Nat.shiftLeft r.b (Nat.mul 4 S))
  let pat := rep 0xFFFFFFFF S 8
  Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun _ acc => acc)
    (fun _ ih j acc =>
      let x := Nat.land (Nat.shiftRight Z (Nat.mul 64 (brev q j))) pat
      ih (Nat.succ j) (Nat.add acc (Nat.shiftLeft (unspread3 S x) (Nat.mul 256 j)))) (2 ^ q) 0 0
where
  /-- Eight words at stride `S` back to stride 32 (three halvings). -/
  unspread3 (S x : Nat) : Nat :=
    let x := Nat.land (Nat.lor x (Nat.shiftRight x (S - 32))) (rep 0xFFFFFFFFFFFFFFFF (2 * S) 4)
    let x := Nat.land (Nat.lor x (Nat.shiftRight x (2 * S - 64))) (rep (2 ^ 128 - 1) (4 * S) 2)
    Nat.land (Nat.lor x (Nat.shiftRight x (4 * S - 128))) (2 ^ 256 - 1)

/-! ### Any number of leaves: padded lanes, and the unpaired node carried up -/

/-- `⌈log2 n⌉`. -/
def clog2 (n : Nat) : Nat := Nat.log2 (2 * n - 1)

/-- One level with `n` nodes (rows of width `2m`, `m = 2^(q'-1)`): `n / 2` parents; if `n` is odd
the last node (left input of slot `brev (n / 2)`) is carried up unchanged. -/
def levelN (p : P) (root : Bool) (u2 q' n : Nat) (cv : Swar.Rows) : Swar.Rows :=
  let o := parents p root u2 cv
  if n % 2 == 0 then o else
    let M := Nat.sub (Nat.shiftLeft 1 p.u) 1
    let lo := fun x l => Nat.land (Nat.shiftRight x (Nat.mul u2 l)) M
    let sel := Nat.mul (rep 0xFFFFFFFFFFFFFFFF p.u 4) (Nat.shiftLeft 1 (Nat.mul 64 (brev (q' - 1) (n / 2))))
    let keep := Nat.xor (Nat.sub (2 ^ (Nat.mul 4 p.u)) 1) sel
    let la := gatherU p.u (lo cv.a 0) (lo cv.a 1) (lo cv.a 2) (lo cv.a 3)
    let lb := gatherU p.u (lo cv.b 0) (lo cv.b 1) (lo cv.b 2) (lo cv.b 3)
    ⟨Nat.lor (Nat.land o.a keep) (Nat.land la sel), Nat.lor (Nat.land o.b keep) (Nat.land lb sel), 0, 0⟩

/-- All parent levels for `n ≥ 1` nodes in rows of width `2^q`. -/
def reduceN (root : Bool) (q n : Nat) (r : Swar.Rows) : Swar.Rows :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Swar.Rows → Swar.Rows) (fun _ _ _ r => r)
    (fun _ ih q' w n r => ih (q' - 1) (Nat.shiftRight w 1) ((n + 1) / 2)
      (levelN (mkP (Nat.shiftRight w 1)) (root && n == 2) (Nat.mul 64 w) q' n r)) q q (2 ^ q) n r

/-- `N ≥ 2` precomputed chaining values (natural order) to the subtree CV or root output. -/
def cvTreeN (root : Bool) (cvs : List Nat) : Nat :=
  let q := clog2 cvs.length
  let S := 64 * 2 ^ q
  let Z := scatter q (spreadW 3 S) cvs
  let r := reduceN root q cvs.length ⟨Nat.land Z (Nat.sub (2 ^ (Nat.mul 4 S)) 1), Nat.shiftRight Z (Nat.mul 4 S), 0, 0⟩
  pack1 r.a r.b

/-- `N ≥ 2` full chunks (counters `first …`) to the subtree CV or root output. -/
def treeN (root : Bool) (first : Nat) (vals : List Nat) : Nat :=
  let q := clog2 vals.length
  let (_, r) := leafRows q first vals
  let r := reduceN root q vals.length r
  pack1 r.a r.b

/-! ### One chunk, `k = 1`, inlined -/

def chunk1 (idx v : Nat) : Nat :=
  let d := Swar.gather (Swar.word idx 0) (Swar.word idx 1) 64 0
  let r := step P1 P1.ivA P1.ivB (Nat.add d (Nat.shiftLeft 1 192)) (Swar.Msg.ofNat v)
  let r := Nat.rec (motive := fun _ => Nat → Swar.Rows → Swar.Rows) (fun _ r => r)
    (fun _ ih t r => ih (Nat.succ t) (step P1 r.a r.b d (Swar.Msg.ofNat (Nat.shiftRight v (Nat.mul 512 t))))) 14 1 r
  let r := step P1 r.a r.b (Nat.add d (Nat.shiftLeft 2 192)) (Swar.Msg.ofNat (Nat.shiftRight v 7680))
  pack1 r.a r.b

def parent1 (root : Bool) (l r : Nat) : Nat :=
  let o := step P1 P1.ivA P1.ivB (Swar.gather 0 0 64 (if root then 12 else 4))
    (Swar.Msg.ofNat (Nat.add l (Nat.shiftLeft r 256)))
  pack1 o.a o.b

end V2

end ChunkPerf
