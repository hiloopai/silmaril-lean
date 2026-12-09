/-! Alternative kernel backends for `bench.py` (prepended to the generated file; not a library
module and not proved). They were the prototypes for `Silmaril.Crypto.Blake3.Swar.compressNat` and
share its packed calling convention (`cv`, `block` as packed words), so each is checked against the
same expected value.

* `Scalar`: sixteen `Nat` state words, `G` one word at a time, operators through instances
  (`+`, `%`, `^^^`, `|||`, `>>>`, `<<<`).
* `ScalarPrim`: the same with the `Nat` primitives named directly (`Nat.add`, `Nat.mod`, ...).
* `SwarInst`: the library's four-lane row layout, operators through instances.
-/

namespace Candidates.Scalar

def add (a b : Nat) : Nat := (a + b) % 4294967296
def rotr (x n : Nat) : Nat := ((x >>> n) ||| (x <<< (32 - n))) % 4294967296

structure Q where
  a : Nat
  b : Nat
  c : Nat
  d : Nat

def g (a b c d mx my : Nat) : Q :=
  let a := add (add a b) mx
  let d := rotr (d ^^^ a) 16
  let c := add c d
  let b := rotr (b ^^^ c) 12
  let a := add (add a b) my
  let d := rotr (d ^^^ a) 8
  let c := add c d
  let b := rotr (b ^^^ c) 7
  ⟨a, b, c, d⟩

structure S where
  s0 : Nat
  s1 : Nat
  s2 : Nat
  s3 : Nat
  s4 : Nat
  s5 : Nat
  s6 : Nat
  s7 : Nat
  s8 : Nat
  s9 : Nat
  s10 : Nat
  s11 : Nat
  s12 : Nat
  s13 : Nat
  s14 : Nat
  s15 : Nat

def round (s m : S) : S :=
  let c0 := g s.s0 s.s4 s.s8 s.s12 m.s0 m.s1
  let c1 := g s.s1 s.s5 s.s9 s.s13 m.s2 m.s3
  let c2 := g s.s2 s.s6 s.s10 s.s14 m.s4 m.s5
  let c3 := g s.s3 s.s7 s.s11 s.s15 m.s6 m.s7
  let d0 := g c0.a c1.b c2.c c3.d m.s8 m.s9
  let d1 := g c1.a c2.b c3.c c0.d m.s10 m.s11
  let d2 := g c2.a c3.b c0.c c1.d m.s12 m.s13
  let d3 := g c3.a c0.b c1.c c2.d m.s14 m.s15
  ⟨d0.a, d1.a, d2.a, d3.a, d3.b, d0.b, d1.b, d2.b, d2.c, d3.c, d0.c, d1.c, d1.d, d2.d, d3.d, d0.d⟩

def permute (m : S) : S :=
  ⟨m.s2, m.s6, m.s3, m.s10, m.s7, m.s0, m.s4, m.s13, m.s1, m.s11, m.s12, m.s5, m.s9, m.s14, m.s15, m.s8⟩

def word (x i : Nat) : Nat := (x >>> (32 * i)) % 4294967296

/-- `h`: 256-bit packed CV, `m`: 512-bit packed block. Result: 256-bit packed. -/
def compress (h m counter len flags : Nat) : Nat :=
  let s : S := ⟨word h 0, word h 1, word h 2, word h 3, word h 4, word h 5, word h 6, word h 7,
    0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A,
    counter % 4294967296, (counter >>> 32) % 4294967296, len, flags⟩
  let m0 : S := ⟨word m 0, word m 1, word m 2, word m 3, word m 4, word m 5, word m 6, word m 7,
    word m 8, word m 9, word m 10, word m 11, word m 12, word m 13, word m 14, word m 15⟩
  let s := round s m0
  let m1 := permute m0
  let s := round s m1
  let m2 := permute m1
  let s := round s m2
  let m3 := permute m2
  let s := round s m3
  let m4 := permute m3
  let s := round s m4
  let m5 := permute m4
  let s := round s m5
  let m6 := permute m5
  let s := round s m6
  (s.s0 ^^^ s.s8) ||| ((s.s1 ^^^ s.s9) <<< 32) ||| ((s.s2 ^^^ s.s10) <<< 64) |||
    ((s.s3 ^^^ s.s11) <<< 96) ||| ((s.s4 ^^^ s.s12) <<< 128) ||| ((s.s5 ^^^ s.s13) <<< 160) |||
    ((s.s6 ^^^ s.s14) <<< 192) ||| ((s.s7 ^^^ s.s15) <<< 224)

end Candidates.Scalar

namespace Candidates.ScalarPrim

def add (a b : Nat) : Nat := Nat.mod (Nat.add a b) 4294967296
def rotr (x n : Nat) : Nat := Nat.mod (Nat.lor (Nat.shiftRight x n) (Nat.shiftLeft x (Nat.sub 32 n))) 4294967296

structure Q where
  a : Nat
  b : Nat
  c : Nat
  d : Nat

def g (a b c d mx my : Nat) : Q :=
  let a := add (add a b) mx
  let d := rotr (Nat.xor d a) 16
  let c := add c d
  let b := rotr (Nat.xor b c) 12
  let a := add (add a b) my
  let d := rotr (Nat.xor d a) 8
  let c := add c d
  let b := rotr (Nat.xor b c) 7
  ⟨a, b, c, d⟩

structure S where
  s0 : Nat
  s1 : Nat
  s2 : Nat
  s3 : Nat
  s4 : Nat
  s5 : Nat
  s6 : Nat
  s7 : Nat
  s8 : Nat
  s9 : Nat
  s10 : Nat
  s11 : Nat
  s12 : Nat
  s13 : Nat
  s14 : Nat
  s15 : Nat

def round (s m : S) : S :=
  let c0 := g s.s0 s.s4 s.s8 s.s12 m.s0 m.s1
  let c1 := g s.s1 s.s5 s.s9 s.s13 m.s2 m.s3
  let c2 := g s.s2 s.s6 s.s10 s.s14 m.s4 m.s5
  let c3 := g s.s3 s.s7 s.s11 s.s15 m.s6 m.s7
  let d0 := g c0.a c1.b c2.c c3.d m.s8 m.s9
  let d1 := g c1.a c2.b c3.c c0.d m.s10 m.s11
  let d2 := g c2.a c3.b c0.c c1.d m.s12 m.s13
  let d3 := g c3.a c0.b c1.c c2.d m.s14 m.s15
  ⟨d0.a, d1.a, d2.a, d3.a, d3.b, d0.b, d1.b, d2.b, d2.c, d3.c, d0.c, d1.c, d1.d, d2.d, d3.d, d0.d⟩

def permute (m : S) : S :=
  ⟨m.s2, m.s6, m.s3, m.s10, m.s7, m.s0, m.s4, m.s13, m.s1, m.s11, m.s12, m.s5, m.s9, m.s14, m.s15, m.s8⟩

def word (x i : Nat) : Nat := Nat.mod (Nat.shiftRight x (32 * i)) 4294967296

/-- `h`: 256-bit packed CV, `m`: 512-bit packed block. Result: 256-bit packed. -/
def compress (h m counter len flags : Nat) : Nat :=
  let s : S := ⟨word h 0, word h 1, word h 2, word h 3, word h 4, word h 5, word h 6, word h 7,
    0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A,
    counter % 4294967296, (counter >>> 32) % 4294967296, len, flags⟩
  let m0 : S := ⟨word m 0, word m 1, word m 2, word m 3, word m 4, word m 5, word m 6, word m 7,
    word m 8, word m 9, word m 10, word m 11, word m 12, word m 13, word m 14, word m 15⟩
  let s := round s m0
  let m1 := permute m0
  let s := round s m1
  let m2 := permute m1
  let s := round s m2
  let m3 := permute m2
  let s := round s m3
  let m4 := permute m3
  let s := round s m4
  let m5 := permute m4
  let s := round s m5
  let m6 := permute m5
  let s := round s m6
  (s.s0 ^^^ s.s8) ||| ((s.s1 ^^^ s.s9) <<< 32) ||| ((s.s2 ^^^ s.s10) <<< 64) |||
    ((s.s3 ^^^ s.s11) <<< 96) ||| ((s.s4 ^^^ s.s12) <<< 128) ||| ((s.s5 ^^^ s.s13) <<< 160) |||
    ((s.s6 ^^^ s.s14) <<< 192) ||| ((s.s7 ^^^ s.s15) <<< 224)

end Candidates.ScalarPrim

namespace Candidates.SwarInst

/-- low 32 bits of each 64-bit slot. -/
def M : Nat := 0x00000000FFFFFFFF00000000FFFFFFFF00000000FFFFFFFF00000000FFFFFFFF
def F : Nat := 2 ^ 256 - 1

def add (a b : Nat) : Nat := (a + b) &&& M
def add3 (a b c : Nat) : Nat := (a + b + c) &&& M
def rotr (x n : Nat) : Nat := ((x ||| (x <<< 32)) >>> n) &&& M
/-- lane `i` of the result is lane `i + k` of `x`. -/
def lrot (x k : Nat) : Nat := ((x ||| (x <<< 256)) >>> (64 * k)) &&& F

structure R where
  a : Nat
  b : Nat
  c : Nat
  d : Nat

def g (r : R) (mx my : Nat) : R :=
  let a := add3 r.a r.b mx
  let d := rotr (r.d ^^^ a) 16
  let c := add r.c d
  let b := rotr (r.b ^^^ c) 12
  let a := add3 a b my
  let d := rotr (d ^^^ a) 8
  let c := add c d
  let b := rotr (b ^^^ c) 7
  ⟨a, b, c, d⟩

structure S where
  s0 : Nat
  s1 : Nat
  s2 : Nat
  s3 : Nat
  s4 : Nat
  s5 : Nat
  s6 : Nat
  s7 : Nat
  s8 : Nat
  s9 : Nat
  s10 : Nat
  s11 : Nat
  s12 : Nat
  s13 : Nat
  s14 : Nat
  s15 : Nat

def gather (w x y z : Nat) : Nat := w ||| (x <<< 64) ||| (y <<< 128) ||| (z <<< 192)

def round (r : R) (m : S) : R :=
  let r := g r (gather m.s0 m.s2 m.s4 m.s6) (gather m.s1 m.s3 m.s5 m.s7)
  let r := g ⟨r.a, lrot r.b 1, lrot r.c 2, lrot r.d 3⟩
    (gather m.s8 m.s10 m.s12 m.s14) (gather m.s9 m.s11 m.s13 m.s15)
  ⟨r.a, lrot r.b 3, lrot r.c 2, lrot r.d 1⟩

def permute (m : S) : S :=
  ⟨m.s2, m.s6, m.s3, m.s10, m.s7, m.s0, m.s4, m.s13, m.s1, m.s11, m.s12, m.s5, m.s9, m.s14, m.s15, m.s8⟩

def word (x i : Nat) : Nat := (x >>> (32 * i)) % 4294967296
/-- four packed 32-bit lanes to four 64-bit slots -/
def spread (x : Nat) : Nat :=
  (x &&& 0xFFFFFFFF) ||| ((x &&& 0xFFFFFFFF00000000) <<< 32) |||
    ((x &&& 0xFFFFFFFF0000000000000000) <<< 64) ||| ((x &&& 0xFFFFFFFF000000000000000000000000) <<< 96)
def pack (x : Nat) : Nat :=
  (x &&& 0xFFFFFFFF) ||| ((x >>> 32) &&& 0xFFFFFFFF00000000) |||
    ((x >>> 64) &&& 0xFFFFFFFF0000000000000000) ||| ((x >>> 96) &&& 0xFFFFFFFF000000000000000000000000)

def compress (h m counter len flags : Nat) : Nat :=
  let r : R := ⟨spread (h % 2 ^ 128), spread (h >>> 128),
    0xA54FF53A000000003C6EF37200000000BB67AE85000000006A09E667,
    (counter % 4294967296) ||| ((counter >>> 32) <<< 64) ||| (len <<< 128) ||| (flags <<< 192)⟩
  let m0 : S := ⟨word m 0, word m 1, word m 2, word m 3, word m 4, word m 5, word m 6, word m 7,
    word m 8, word m 9, word m 10, word m 11, word m 12, word m 13, word m 14, word m 15⟩
  let r := round r m0
  let m1 := permute m0
  let r := round r m1
  let m2 := permute m1
  let r := round r m2
  let m3 := permute m2
  let r := round r m3
  let m4 := permute m3
  let r := round r m4
  let m5 := permute m4
  let r := round r m5
  let m6 := permute m5
  let r := round r m6
  pack (r.a ^^^ r.c) ||| (pack (r.b ^^^ r.d) <<< 128)

end Candidates.SwarInst

/-! `Many`: `k` chunks at once. Rows hold `4 k` lanes (chunk `j`, column `i` in the 64-bit slot
`4 j + i`), so one `Nat` operation advances `k` compressions. Diagonal lane rotations stay inside
each group of four. Chaining values stay in row form between the blocks of a chunk. -/
namespace Candidates.Many

/-- `pattern` repeated in each group of four slots, for `k` groups. -/
def rep (k pattern : Nat) : Nat := (List.range k).foldl (fun acc j => Nat.lor acc (Nat.shiftLeft pattern (256 * j))) 0

structure Masks where
  lane : Nat
  lo1 : Nat
  hi1 : Nat
  lo2 : Nat
  hi2 : Nat
  lo3 : Nat
  hi3 : Nat

def slots (s : List Nat) : Nat := s.foldl (fun acc i => Nat.lor acc (Nat.shiftLeft 0xFFFFFFFF (64 * i))) 0

def masks (k : Nat) : Masks :=
  ⟨rep k (slots [0, 1, 2, 3]), rep k (slots [0, 1, 2]), rep k (slots [3]), rep k (slots [0, 1]),
    rep k (slots [2, 3]), rep k (slots [0]), rep k (slots [1, 2, 3])⟩

def add2 (M : Masks) (x y : Nat) : Nat := Nat.land (Nat.add x y) M.lane
def add3 (M : Masks) (x y z : Nat) : Nat := Nat.land (Nat.add (Nat.add x y) z) M.lane
def rotr (M : Masks) (x n : Nat) : Nat := Nat.land (Nat.shiftRight (Nat.add x (Nat.shiftLeft x 32)) n) M.lane
/-- Lane `i` of each group gets lane `i + k` (mod 4) of that group. -/
def rot1 (M : Masks) (x : Nat) : Nat := Nat.lor (Nat.land (Nat.shiftRight x 64) M.lo1) (Nat.land (Nat.shiftLeft x 192) M.hi1)
def rot2 (M : Masks) (x : Nat) : Nat := Nat.lor (Nat.land (Nat.shiftRight x 128) M.lo2) (Nat.land (Nat.shiftLeft x 128) M.hi2)
def rot3 (M : Masks) (x : Nat) : Nat := Nat.lor (Nat.land (Nat.shiftRight x 192) M.lo3) (Nat.land (Nat.shiftLeft x 64) M.hi3)

structure R where
  a : Nat
  b : Nat
  c : Nat
  d : Nat

def g (M : Masks) (r : R) (mx my : Nat) : R :=
  let a := add3 M r.a r.b mx
  let d := rotr M (Nat.xor r.d a) 16
  let c := add2 M r.c d
  let b := rotr M (Nat.xor r.b c) 12
  let a := add3 M a b my
  let d := rotr M (Nat.xor d a) 8
  let c := add2 M c d
  let b := rotr M (Nat.xor b c) 7
  ⟨a, b, c, d⟩

def gather (w x y z : Nat) : Nat :=
  Nat.add w (Nat.shiftLeft (Nat.add x (Nat.shiftLeft (Nat.add y (Nat.shiftLeft z 64)) 64)) 64)

structure Msg where
  m0 : Nat
  m1 : Nat
  m2 : Nat
  m3 : Nat
  m4 : Nat
  m5 : Nat
  m6 : Nat
  m7 : Nat
  m8 : Nat
  m9 : Nat
  m10 : Nat
  m11 : Nat
  m12 : Nat
  m13 : Nat
  m14 : Nat
  m15 : Nat

def Msg.permute (m : Msg) : Msg :=
  ⟨m.m2, m.m6, m.m3, m.m10, m.m7, m.m0, m.m4, m.m13, m.m1, m.m11, m.m12, m.m5, m.m9, m.m14, m.m15, m.m8⟩

def round (M : Masks) (r : R) (m : Msg) : R :=
  let r := g M r (gather m.m0 m.m2 m.m4 m.m6) (gather m.m1 m.m3 m.m5 m.m7)
  let r := g M ⟨r.a, rot1 M r.b, rot2 M r.c, rot3 M r.d⟩
    (gather m.m8 m.m10 m.m12 m.m14) (gather m.m9 m.m11 m.m13 m.m15)
  ⟨r.a, rot3 M r.b, rot2 M r.c, rot1 M r.d⟩

def rounds (M : Masks) (r : R) (m : Msg) : R :=
  let r := round M r m
  let m := m.permute
  let r := round M r m
  let m := m.permute
  let r := round M r m
  let m := m.permute
  let r := round M r m
  let m := m.permute
  let r := round M r m
  let m := m.permute
  let r := round M r m
  round M r m.permute

def word (x i : Nat) : Nat := Nat.mod (Nat.shiftRight x (32 * i)) 4294967296

/-- Message word `w` of block `t` of every chunk, one lane per chunk (slot `4 j`). -/
def msgWord (vals : List Nat) (t w : Nat) : Nat :=
  (vals.zipIdx).foldl (fun acc (v, j) => Nat.add acc (Nat.shiftLeft (word (Nat.shiftRight v (512 * t)) w) (256 * j))) 0

def msgOf (vals : List Nat) (t : Nat) : Msg :=
  ⟨msgWord vals t 0, msgWord vals t 1, msgWord vals t 2, msgWord vals t 3, msgWord vals t 4,
    msgWord vals t 5, msgWord vals t 6, msgWord vals t 7, msgWord vals t 8, msgWord vals t 9,
    msgWord vals t 10, msgWord vals t 11, msgWord vals t 12, msgWord vals t 13, msgWord vals t 14,
    msgWord vals t 15⟩

/-- `d` rows: counter `first + j`, block length 64, `flags` in every group. -/
def dRow (k first flags : Nat) : Nat :=
  (List.range k).foldl (fun acc j => Nat.add acc (Nat.shiftLeft
    (gather (word (first + j) 0) (word (first + j) 1) 64 flags) (256 * j))) 0

/-- Sixteen blocks of `k` full chunks (chunk indices `first ..`), chaining values in row form. -/
def chainMany (M : Masks) (k first : Nat) (vals : List Nat) : Nat → R → R
  | 0, r => r
  | t + 1, r =>
    let blk := 15 - t
    let flags := Nat.add (if blk == 0 then 1 else 0) (if blk == 15 then 2 else 0)
    let s := rounds M ⟨r.a, r.b, rep k 0x00000000A54FF53A000000003C6EF37200000000BB67AE85000000006A09E667,
      dRow k first flags⟩ (msgOf vals blk)
    chainMany M k first vals t ⟨Nat.xor s.a s.c, Nat.xor s.b s.d, 0, 0⟩

def unspread (x : Nat) : Nat :=
  Nat.lor (Nat.lor (Nat.land x 0xFFFFFFFF) (Nat.land (Nat.shiftRight x 32) 0xFFFFFFFF00000000))
    (Nat.lor (Nat.land (Nat.shiftRight x 64) 0xFFFFFFFF0000000000000000)
      (Nat.land (Nat.shiftRight x 96) 0xFFFFFFFF000000000000000000000000))

/-- Chaining values of `k` full chunks. -/
def chunkCVs (first : Nat) (vals : List Nat) : List Nat :=
  let k := vals.length
  let M := masks k
  let iv := 0x5BE0CD191F83D9AB9B05688C510E527FA54FF53A3C6EF372BB67AE856A09E667
  let spread := fun x : Nat => gather (word x 0) (word x 1) (word x 2) (word x 3)
  let r := chainMany M k first vals 16 ⟨rep k (spread iv), rep k (spread (Nat.shiftRight iv 128)), 0, 0⟩
  (List.range k).map fun j =>
    Nat.lor (unspread (Nat.mod (Nat.shiftRight r.a (256 * j)) (2 ^ 256)))
      (Nat.shiftLeft (unspread (Nat.mod (Nat.shiftRight r.b (256 * j)) (2 ^ 256))) 128)

/-- A 4-chunk page: four chunk chains at once, then the three parents. -/
def page4 (first v0 v1 v2 v3 : Nat) : Nat :=
  match chunkCVs first [v0, v1, v2, v3] with
  | [c0, c1, c2, c3] =>
    Silmaril.Crypto.Blake3.Swar.parentNat false (Silmaril.Crypto.Blake3.Swar.parentNat false c0 c1)
      (Silmaril.Crypto.Blake3.Swar.parentNat false c2 c3)
  | _ => 0

end Candidates.Many
