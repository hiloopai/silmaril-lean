module

public import Silmaril.X86.Intrinsics.Permute.Defs

/-! Adjacent pairs, alternating arithmetic and block-local dot products. -/

@[expose] public section

namespace Silmaril.X86.Intrinsics

open Datatype Numeric Numeric.Ieee754

/-- First source for the low half, second for the high half of each block.
The index names the even member of an adjacent pair. -/
def pairSource (per j : Nat) : Bool × Nat :=
  (decide (j % per < per / 2), j / per * per + 2 * (j % (per / 2)))

namespace FP

variable {bits : Nat} {F : Std.Interchange} (p : FP bits F)

def pick (x : BitVec bits) (i : Nat) : Binary F :=
  if h : i < bits / (F.w + F.t + 1) then p.read x ⟨i, h⟩ else ⟨0⟩

def addSub (rc : RoundingMode) (x y : BitVec bits) :=
  p.run .packed x x .all false fun i =>
    let op := if i.val % 2 == 0 then Op.sub else Op.add
    op.eval rc (p.read x i) (p.read y i)

def horizontal (sub : Bool) (rc : RoundingMode) (x y : BitVec bits) :=
  let op := if sub then Op.sub else Op.add
  p.run .packed x x .all false fun i =>
    let pair := pairSource (128 / (F.w + F.t + 1)) i.val
    let source := if pair.1 then x else y
    op.eval rc (p.pick source pair.2) (p.pick source (pair.2 + 1))

/-- Preserve all three sets of newly raised flags. -/
def sumPair (rc : RoundingMode) (x y : Result (Binary F)) : Result (Binary F) :=
  x.bind fun a => y.bind fun b => Op.add.eval rc a b

/-- DPPD adds two products. DPPS adds two pairs, then adds the pair sums.
The high nibble gates multiplication before any exceptions are observed. -/
def dotBlock (imm : BitVec 8) (rc : RoundingMode) (x y : BitVec bits)
    (block : Nat) : Result (Binary F) :=
  let per := 128 / (F.w + F.t + 1)
  let prod := fun j =>
    if imm.getLsbD (j + 4) then
      let k := block * per + j
      Op.mul.eval rc (p.pick x k) (p.pick y k)
    else .pure ⟨0⟩
  let lo := sumPair rc (prod 0) (prod 1)
  if per == 2 then lo else sumPair rc lo (sumPair rc (prod 2) (prod 3))

/-- Every output slot observes its block's flags, even when the low nibble
writes zero everywhere. The union thus includes each block's computation. -/
def dot (imm : BitVec 8) (rc : RoundingMode) (x y : BitVec bits) :=
  let per := 128 / (F.w + F.t + 1)
  p.run .packed x x .all false fun i =>
    (p.dotBlock imm rc x y (i.val / per)).map fun v =>
      if imm.getLsbD (i.val % per) then v else ⟨0⟩

end FP

namespace Words

variable {bits : Nat} {s : WordSize} (p : Words bits s)

def horizontal (sub sat : Bool) (x y : BitVec bits) : BitVec bits :=
  let op : Op := if sat then (if sub then .subSat .signed else .addSat .signed)
    else (if sub then .sub else .add)
  p.lanes.pack fun i =>
    let pair := pairSource (128 / s.bits) i.val
    let source := if pair.1 then x else y
    op.eval s (p.pick source pair.2) (p.pick source (pair.2 + 1))

/-- PHMINPOSUW returns the minimum and its first index in the low two words. -/
def minPos (x : BitVec 128) : BitVec 128 :=
  let w := ofWidth .xmm .word
  let j := (List.range 8).foldl
    (fun k i => if (w.pick x i).toNat < (w.pick x k).toNat then i else k) 0
  (w.pick x j).setWidth 128 ||| (BitVec.ofNat 128 j <<< 16)

end Words
end Silmaril.X86.Intrinsics
