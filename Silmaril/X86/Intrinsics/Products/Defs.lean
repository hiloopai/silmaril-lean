module

public import Silmaril.X86.Intrinsics.Permute.Defs

/-! Mixed-width products and reductions. Intermediates use mathematical integers. -/

@[expose] public section

namespace Silmaril.X86.Intrinsics.Words

open Datatype Numeric

variable {bits : Nat} {u v : WordSize}

/-- Multiply a group of narrow lanes and sum without intermediate wrapping. -/
def products (p : Words bits u) (sx sy : Signedness) (x y : BitVec bits) (start count : Nat) : Int :=
  ((List.range count).map fun j =>
    number u sx (p.pick x (start + j)) * number u sy (p.pick y (start + j))).sum

/-- PMADD and VNNI use the same grouping. For PMADD the accumulator is
zero and the old destination may differ. Saturation is on the final sum. -/
def dot (p : Words bits u) (q : Words bits v) (sx sy : Signedness) (sat : Bool)
    (acc x y : BitVec bits) (m : Mask := .all) (old : BitVec bits := acc) : BitVec bits :=
  let count := v.bits / u.bits
  q.write m old fun i =>
    let n := (q.read .signed acc i).toInt + p.products sx sy x y (i.val * count) count
    if sat then clamp v .signed n else BitVec.ofInt _ n

/-- PMULDQ and PMULUDQ use only the even-indexed input dwords. -/
def mulEven (w : Width) (sg : Signedness) (x y : BitVec w.bits)
    (m : Mask := .all) (old : BitVec w.bits := x) :=
  let d := ofWidth w .dword
  (ofWidth w .qword).write m old fun i =>
    .ofInt _ (number .dword sg (d.pick x (2 * i.val)) *
      number .dword sg (d.pick y (2 * i.val)))

/-- VPMADD52: ignore the high 12 bits of each factor. Select one half of
the 104-bit product and add modulo 2^64 to the entire destination lane. -/
def madd52 (p : Words bits .qword) (high : Bool) (d x y : BitVec bits) (m : Mask := .all) :=
  p.write m d fun i =>
    let low := fun z => ((p.lanes.get z i).setWidth 52).toNat
    let k := low x * low y
    p.lanes.get d i + .ofNat _ (if high then k / 2^52 else k % 2^52)

def sadSum (b : Words bits .byte) (x y : BitVec bits) (ix iy count : Nat) : Nat :=
  ((List.range count).map fun j =>
    ((Int.ofNat (b.pick x (ix + j)).toNat) - (b.pick y (iy + j)).toNat).natAbs).sum

/-- PSADBW zero-extends each sum of eight distances to a whole qword. -/
def sad (w : Width) (x y : BitVec w.bits) :=
  (ofWidth w .qword).lanes.pack fun i =>
    .ofNat _ ((ofWidth w .byte).sadSum x y (8 * i.val) (8 * i.val) 8)

/-- MPSADBW slides x across one fixed quartet of y in each 128-bit block. -/
def multiSad (w : Width) (imm : BitVec 8) (x y : BitVec w.bits) :=
  (ofWidth w .word).lanes.pack fun i =>
    let block := i.val / 8
    let sel := (imm.extractLsb' (3 * block) 3).toNat
    let ix := 16 * block + 4 * (sel / 4) + i.val % 8
    let iy := 16 * block + 4 * (sel % 4)
    .ofNat _ ((ofWidth w .byte).sadSum x y ix iy 4)

/-- VDBPSADBW first shuffles y dwords, then slides y in each 64-bit group. -/
def doubleSad (w : Width) (imm : BitVec 8) (x y : BitVec w.bits)
    (m : Mask := .all) (old : BitVec w.bits := x) :=
  let table := (ofWidth w .dword).shuffle .dwords y 0 0 imm
  (ofWidth w .word).write m old fun i =>
    let base := i.val / 4 * 8
    let k := i.val % 4
    .ofNat _ ((ofWidth w .byte).sadSum x table (base + k / 2 * 4) (base + k) 4)

end Silmaril.X86.Intrinsics.Words
