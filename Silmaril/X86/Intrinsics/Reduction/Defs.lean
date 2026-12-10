module

public import Silmaril.X86.Intrinsics.Words.Defs
public import Silmaril.Numeric.Vec.Defs

/-! Scalar reduction sequences in the Intel Intrinsics Guide. -/

@[expose] public section

namespace Silmaril.X86.Intrinsics.Reduction

open Datatype Numeric Numeric.Ieee754

/-- Each stage pairs corresponding slots of the low and high halves. -/
def stage {α : Type} (op : α → α → α) (d : Nat) (v : Vec α (2^(d+1))) : Vec α (2^d) :=
  Vec.zipWith op (Vec.gather (fun i => ⟨i.val, by rw [pow_succ]; omega⟩) v)
    (Vec.gather (fun i => ⟨i.val + 2^d, by rw [pow_succ]; omega⟩) v)

def tree {α : Type} (op : α → α → α) : (d : Nat) → Vec α (2^d) → α
  | 0, v => v ⟨0, by decide⟩
  | d+1, v => tree op d (stage op d v)

/-- Register slot counts here are powers of two. Masks replace leaves
before any arithmetic. Merging and zeroing use the same operation-specific fill. -/
def leaves {α : Type} {n : Nat} (m : Mask) (fill : α) (v : Vec α n) :
    Vec α (2^n.log2) := fun j =>
  if h : j.val < n ∧ m.active j.val = true then v ⟨j.val, h.1⟩ else fill

inductive FloatOp where
  | add | mul | min | max
  deriving Repr

variable {bits : Nat} {F : Std.Interchange} {s : WordSize}

/-- The pinned Guide uses finite extrema, including when all lanes are masked. -/
def FloatOp.fill (op : FloatOp) (F : Std.Interchange) : Binary F :=
  match op with
  | .add => 0
  | .mul => 1
  | .min => Binary.ofFields F ⟨false, 2^F.w - 2, 2^F.t - 1⟩
  | .max => Binary.ofFields F ⟨true, 2^F.w - 2, 2^F.t - 1⟩

def FloatOp.step (op : FloatOp) (rc : RoundingMode) (x y : Result (Binary F)) :
    Result (Binary F) :=
  x.bind fun a => y.bind fun b =>
    match op with
    | .add => FP.Op.add.eval rc a b
    | .mul => FP.Op.mul.eval rc a b
    | .min => FP.extremum false a b
    | .max => FP.extremum true a b

def fp (p : FP bits F) (op : FloatOp) (rc : RoundingMode) (x : BitVec bits)
    (m : Mask := .all) : Result (Binary F) :=
  tree (op.step rc) _ (leaves m (.pure (op.fill F)) (fun i => .pure (p.read x i)))

inductive IntOp where
  | add | mul | land | lor | min (sg : Signedness) | max (sg : Signedness)
  deriving Repr

def IntOp.fill (op : IntOp) (s : WordSize) : BitVec s.bits :=
  match op with
  | .add | .lor => 0
  | .mul => 1
  | .land => -1
  | .min sg => .ofInt _ (s.format sg).maxValue
  | .max sg => .ofInt _ (s.format sg).minValue

def IntOp.kernel : IntOp → Words.Op
  | .add => .add
  | .mul => .mulLow
  | .land => .land
  | .lor => .lor
  | .min sg => .min sg
  | .max sg => .max sg

def words (p : Words bits s) (op : IntOp) (x : BitVec bits) (m : Mask := .all) :
    BitVec s.bits :=
  tree (op.kernel.eval s) _ (leaves m (op.fill s) (p.lanes.get x))

end Silmaril.X86.Intrinsics.Reduction
