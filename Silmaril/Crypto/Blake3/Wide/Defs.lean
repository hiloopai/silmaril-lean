module

public import Silmaril.Crypto.Blake3.Swar.Defs

/-! # Lane-major wide SWAR: many independent BLAKE3 compressions per kernel `Nat` operation

The Lean kernel spends about a microsecond on each GMP-accelerated `Nat` operation it reduces, and
up to about 4096-bit operands the cost hardly depends on the width
(`benchmarks/blake3-chunk-perf`). `Silmaril.Crypto.Blake3.Swar` already runs the four columns of a
compression in one operation. This module also runs `k` **independent** compressions side by side:

* A **row** of width `k` has `4 k` slots of 64 bits. Lane `l` (`0 ≤ l < 4`) of instance `j`
  (`0 ≤ j < k`) is the low 32 bits of slot `l * k + j`, so the row is four **planes** of `k`
  slots each, `64 k` bits apart. With `k = 1` this is the `Swar` row layout.
* Lane-wise addition, `xor` and rotation are the `Swar` operations with a wider mask. A lane
  rotation of the row (the diagonal step) is one rotation of the whole row by `64 k` bits per lane
  (`lrot`). A message vector is four message-word planes `64 k` bits apart (`gather`). One
  compression therefore costs the same number of `Nat` operations for every `k`.

Independent compressions are: the same block of different chunks (the leaf stage, `leafRows`),
and the parents of one tree level (`parents`). Sixteen dependent block compressions per chunk and
one dependent compression per tree level remain; only their width grows.

**Ordering.** Leaf `j` of `2^q` leaves sits in slot `brev q j` (bit reversal). Then at every
level the left children are the low half of the slots and the right children the high half,
so a parent level only splits planes in two (`parents`), and its output is again in
bit-reversed order for the next level.

**Transposition.** `spread n S v` moves the `2^n` words of `v` from stride 32 to stride `S` in
`n` shift/or/mask steps; `scatter` adds the spread values of all instances, shifted to their
slots.

**Theorems** (`Silmaril.Crypto.Blake3.Wide.Thms`): one wide compression is the `k` specification
compressions (`stepW_eq`); `cvTree` over `2^q` chaining values is the perfect `Swar.parentNat`
tree, root-flagged at the top (`cvTree_eq`, `cvTree_root_eq`); `tree` over `2^q` full chunks is
`Swar.chunkOutputNat` on every chunk followed by that tree (`tree_eq`, `tree_root_eq`).
-/

@[expose] public section

namespace Silmaril.Crypto.Blake3.Wide

open Swar (Rows Msg)

/-! ## Constants -/

/-- `pat` repeated `n` times with period `w` bits: `Σ_{i<n} pat * 2^(w i)` in five `Nat`
operations. -/
def rep (pat w n : Nat) : Nat :=
  Nat.mul pat (Nat.div (Nat.sub (2 ^ Nat.mul w n) 1) (Nat.sub (2 ^ w) 1))

/-- Four planes of width `u` bits as one row: `w + 2^u x + 2^(2u) y + 2^(3u) z`. -/
def gather (u w x y z : Nat) : Nat :=
  Nat.add w (Nat.shiftLeft (Nat.add x (Nat.shiftLeft (Nat.add y (Nat.shiftLeft z u)) u)) u)

/-- The constants of width `k`. -/
structure Width where
  /-- The low 32 bits of each of the `4 k` slots. -/
  L : Nat
  /-- `2 ^ (256 k) + 1`: multiplying by it doubles a row for rotation. -/
  R : Nat
  /-- `2 ^ (256 k) - 1`. -/
  W : Nat
  /-- One lane: `64 k` bits. -/
  u : Nat
  u2 : Nat
  u3 : Nat
  /-- `1` in each of the `k` slots of a plane. -/
  ones : Nat
  /-- The IV words `0..4` as a row (every instance). -/
  ivA : Nat
  /-- The IV words `4..8` as a row. -/
  ivB : Nat

/-- IV word `i`. -/
def iv32 (i : Nat) : Nat := Swar.word Swar.ivNat i

def width (k : Nat) : Width :=
  let ones := rep 1 64 k
  let u := Nat.mul 64 k
  ⟨rep 0xFFFFFFFF 64 (Nat.mul 4 k), Nat.add (2 ^ Nat.mul 256 k) 1, Nat.sub (2 ^ Nat.mul 256 k) 1,
    u, Nat.mul 2 u, Nat.mul 3 u, ones,
    gather u (Nat.mul (iv32 0) ones) (Nat.mul (iv32 1) ones) (Nat.mul (iv32 2) ones)
      (Nat.mul (iv32 3) ones),
    gather u (Nat.mul (iv32 4) ones) (Nat.mul (iv32 5) ones) (Nat.mul (iv32 6) ones)
      (Nat.mul (iv32 7) ones)⟩

/-! ## Compression -/

/-- Rotate the lanes of a row: `s = 64 k t` rotates by `t` lanes. -/
def lrot (R W x s : Nat) : Nat := Nat.land (Nat.shiftRight (Nat.mul x R) s) W

/-- `G` on every lane, all operations inlined. A lane rotation right by `n` is
`((x * (2^32 + 1)) >>> n) &&& L`: the product holds two copies of each lane in its slot. -/
def g (L : Nat) (r : Rows) (mx my : Nat) : Rows :=
  let a := Nat.land (Nat.add (Nat.add r.a r.b) mx) L
  let d := Nat.land (Nat.shiftRight (Nat.mul (Nat.xor r.d a) 4294967297) 16) L
  let c := Nat.land (Nat.add r.c d) L
  let b := Nat.land (Nat.shiftRight (Nat.mul (Nat.xor r.b c) 4294967297) 12) L
  let a := Nat.land (Nat.add (Nat.add a b) my) L
  let d := Nat.land (Nat.shiftRight (Nat.mul (Nat.xor d a) 4294967297) 8) L
  let c := Nat.land (Nat.add c d) L
  let b := Nat.land (Nat.shiftRight (Nat.mul (Nat.xor b c) 4294967297) 7) L
  ⟨a, b, c, d⟩

/-- One round: columns, then diagonals between lane rotations. The message holds sixteen
planes. -/
def round (p : Width) (r : Rows) (m : Msg) : Rows :=
  let r := g p.L r (gather p.u m.m0 m.m2 m.m4 m.m6) (gather p.u m.m1 m.m3 m.m5 m.m7)
  let r := g p.L ⟨r.a, lrot p.R p.W r.b p.u, lrot p.R p.W r.c p.u2, lrot p.R p.W r.d p.u3⟩
    (gather p.u m.m8 m.m10 m.m12 m.m14) (gather p.u m.m9 m.m11 m.m13 m.m15)
  ⟨r.a, lrot p.R p.W r.b p.u3, lrot p.R p.W r.c p.u2, lrot p.R p.W r.d p.u⟩

def rounds (p : Width) (r : Rows) (m : Msg) : Rows :=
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

/-- `k` compressions: chaining-value rows `a b`, the `d` row (counter, length, flags) and the
message planes. Returns the output chaining-value rows `(a ^^^ c, b ^^^ d)` in `a b`. -/
def stepW (p : Width) (a b d : Nat) (m : Msg) : Rows :=
  let r := rounds p ⟨a, b, p.ivA, d⟩ m
  ⟨Nat.xor r.a r.c, Nat.xor r.b r.d, 0, 0⟩

/-! ## Transposition -/

/-- The `2 ^ n` words of `v` (word `i` at bits `[32 i, 32 i + 32)`) moved to stride `S` (word
`i` at bits `[S i, S i + 32)`), for `S ≥ 64`, in `n` shift/or/mask steps. -/
def spread (n S v : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun x => x)
    (fun e ih x => ih (Nat.land (Nat.lor x (Nat.shiftLeft x (Nat.mul (2 ^ e) (Nat.sub S 32))))
      (rep (Nat.sub (2 ^ Nat.mul 32 (2 ^ e)) 1) (Nat.mul (2 ^ e) S) (2 ^ Nat.sub n e))))
    n (Nat.mod v (2 ^ Nat.mul 32 (2 ^ n)))

/-- Bit reversal of the low `q` bits of `j`. -/
def brev (q j : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun _ acc => acc)
    (fun _ ih j acc => ih (Nat.shiftRight j 1) (Nat.add (Nat.add acc acc) (Nat.land j 1))) q j 0

/-- `Σ_j f vals[j] * 2^(64 brev q j)`: each value shifted to slot `brev q j` (one pass, no
indexing). -/
def scatter (q : Nat) (f : Nat → Nat) (vals : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat → Nat → Nat) (fun _ acc => acc)
    (fun v _ ih j acc => ih (Nat.succ j) (Nat.add acc (Nat.shiftLeft (f v) (Nat.mul 64 (brev q j)))))
    vals 0 0

/-- Rows of width `2 ^ q` from packed chaining values: word `w` of chaining value `j` in slot
`brev q j` of plane `w`; planes `0..4` are row `a`, planes `4..8` row `b`. -/
def cvRows (q : Nat) (cvs : List Nat) : Rows :=
  let S := Nat.mul 64 (2 ^ q)
  let Z := scatter q (spread 3 S) cvs
  ⟨Nat.land Z (Nat.sub (2 ^ Nat.mul 4 S) 1), Nat.shiftRight Z (Nat.mul 4 S), 0, 0⟩

/-! ## Parents and the tree -/

/-- One parent level: rows of width `2 m` (lane width `u2 = 128 m`), left children in slots
`0..m`, right children in slots `m..2m`, to `m` parents in rows of width `m`. -/
def parents (p : Width) (root : Bool) (u2 : Nat) (cv : Rows) : Rows :=
  let M := Nat.sub (2 ^ p.u) 1
  let lo := fun x l => Nat.land (Nat.shiftRight x (Nat.mul u2 l)) M
  let hi := fun x l => Nat.land (Nat.shiftRight x (Nat.add (Nat.mul u2 l) p.u)) M
  stepW p p.ivA p.ivB (gather p.u 0 0 (Nat.mul 64 p.ones) (Nat.mul (if root then 12 else 4) p.ones))
    ⟨lo cv.a 0, lo cv.a 1, lo cv.a 2, lo cv.a 3, lo cv.b 0, lo cv.b 1, lo cv.b 2, lo cv.b 3,
      hi cv.a 0, hi cv.a 1, hi cv.a 2, hi cv.a 3, hi cv.b 0, hi cv.b 1, hi cv.b 2, hi cv.b 3⟩

/-- The `q` parent levels of rows of width `2 ^ q`; the last one is root-flagged if `root`. -/
def reduce (root : Bool) (q : Nat) (r : Rows) : Rows :=
  Nat.rec (motive := fun _ => Nat → Rows → Rows) (fun _ r => r)
    (fun i ih w r => ih (Nat.shiftRight w 1)
      (parents (width (Nat.shiftRight w 1)) (root && i == 0) (Nat.mul 64 w) r)) q (2 ^ q) r

/-- Two rows of one instance (`k = 1`) to the packed 256-bit chaining value. -/
def pack (lo hi : Nat) : Nat :=
  Swar.pack8 (Swar.lane lo 0) (Swar.lane lo 1) (Swar.lane lo 2) (Swar.lane lo 3) (Swar.lane hi 0)
    (Swar.lane hi 1) (Swar.lane hi 2) (Swar.lane hi 3)

/-- `2 ^ q` packed chaining values (in order) to their subtree chaining value, or to the root
output if `root` (for `q ≥ 1`): `q` wide parent levels instead of `2 ^ q - 1` parents. -/
def cvTree (root : Bool) (q : Nat) (cvs : List Nat) : Nat :=
  let r := reduce root q (cvRows q cvs)
  pack r.a r.b

/-! ## Leaves: `2^q` full chunks at once -/

/-- `Σ_{j<2^q} f j * 2^(64 brev q j)`: `f j` in slot `brev q j`. -/
def scatterIdx (q : Nat) (f : Nat → Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun acc => acc)
    (fun j ih acc => ih (Nat.add acc (Nat.shiftLeft (f j) (Nat.mul 64 (brev q j))))) (2 ^ q) 0

/-- The sixteen message planes of block `t` of the interleaved chunks `Z` (word `i` of the chunk
in slot `s` at bit `S i + 64 s`). -/
def msgPlanes (S Z t : Nat) : Msg :=
  let z := Nat.shiftRight Z (Nat.mul (Nat.mul 16 S) t)
  let M := Nat.sub (2 ^ S) 1
  let w := fun i => Nat.land (Nat.shiftRight z (Nat.mul S i)) M
  ⟨w 0, w 1, w 2, w 3, w 4, w 5, w 6, w 7, w 8, w 9, w 10, w 11, w 12, w 13, w 14, w 15⟩

/-- The leaf stage: `2^q` full 1024-byte chunks (`vals[j]` little-endian, chunk counter
`first + j`) to their chaining values in rows of width `2^q`, chunk `j` in slot `brev q j`.
Sixteen dependent wide compressions (flags `1`, then `0`, then `2`). -/
def leafRows (q first : Nat) (vals : List Nat) : Rows :=
  let p := width (2 ^ q)
  let S := p.u
  let Z := scatter q (spread 8 S) vals
  let c0 := scatterIdx q fun j => Nat.land (Nat.add first j) 0xFFFFFFFF
  let c1 := scatterIdx q fun j => Nat.land (Nat.shiftRight (Nat.add first j) 32) 0xFFFFFFFF
  let d := gather S c0 c1 (Nat.mul 64 p.ones) 0
  let r := stepW p p.ivA p.ivB (Nat.add d (Nat.shiftLeft p.ones p.u3)) (msgPlanes S Z 0)
  let r := Nat.rec (motive := fun _ => Nat → Rows → Rows) (fun _ r => r)
    (fun _ ih t r => ih (Nat.succ t) (stepW p r.a r.b d (msgPlanes S Z t))) 14 1 r
  stepW p r.a r.b (Nat.add d (Nat.shiftLeft (Nat.mul 2 p.ones) p.u3)) (msgPlanes S Z 15)

/-- `2^q` full chunks to their subtree chaining value, or to the root output if `root` (for
`q ≥ 1`): one leaf stage and `q` wide parent levels. -/
def tree (root : Bool) (q first : Nat) (vals : List Nat) : Nat :=
  let r := reduce root q (leafRows q first vals)
  pack r.a r.b

/-! ## Layout (specification of the packing)

These definitions say where each value sits; the fast functions above never build them. -/

/-- `Σ_{i<n} f i * 2^(w i)`: `n` values in slots of `w` bits. -/
def planeP (w : Nat) : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => planeP w n f + 2 ^ (w * n) * f n

/-- `n` `UInt32` values in 64-bit slots. -/
def slots (n : Nat) (f : Nat → UInt32) : Nat := planeP 64 n (fun i => (f i).toNat)

/-- A row of width `k`: lane `l < 4` of instance `j < k` is `f l j`, in slot `l * k + j`. -/
def wrow (k : Nat) (f : Nat → Nat → UInt32) : Nat :=
  gather (64 * k) (slots k (f 0)) (slots k (f 1)) (slots k (f 2)) (slots k (f 3))

/-- The sixteen message planes of `k` blocks. -/
def msgW (k : Nat) (M : Nat → Block) : Msg :=
  ⟨slots k (fun j => (M j)[0]), slots k (fun j => (M j)[1]), slots k (fun j => (M j)[2]),
    slots k (fun j => (M j)[3]), slots k (fun j => (M j)[4]), slots k (fun j => (M j)[5]),
    slots k (fun j => (M j)[6]), slots k (fun j => (M j)[7]), slots k (fun j => (M j)[8]),
    slots k (fun j => (M j)[9]), slots k (fun j => (M j)[10]), slots k (fun j => (M j)[11]),
    slots k (fun j => (M j)[12]), slots k (fun j => (M j)[13]), slots k (fun j => (M j)[14]),
    slots k (fun j => (M j)[15])⟩

/-- Lane `l` of the `d` row of an input: counter low and high words, block length, flags. -/
def dLane (inp : Input) (l : Nat) : UInt32 :=
  #v[inp.counter.toUInt32, (inp.counter >>> 32).toUInt32, inp.blockLen, inp.flags][l % 4]'(by omega)

/-- Specification: the perfect tree (non-root) of the `2^ℓ` chaining values `C off, …`. -/
def perfect (C : Nat → CV) : Nat → Nat → CV
  | 0, off => C off
  | ℓ + 1, off => parentOutput compress32 false (perfect C ℓ off) (perfect C ℓ (off + 2 ^ ℓ))

/-- Reference: the perfect tree of `Swar.parentNat` (non-root) over the `2^ℓ` packed chaining
values `c off, …, c (off + 2^ℓ - 1)`. -/
def perfectNat (c : Nat → Nat) : Nat → Nat → Nat
  | 0, off => c off
  | ℓ + 1, off => Swar.parentNat false (perfectNat c ℓ off) (perfectNat c ℓ (off + 2 ^ ℓ))

end Silmaril.Crypto.Blake3.Wide
