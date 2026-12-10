module

public import Silmaril.X86.Datatype.Catalog.Codec

/-! Pure register arithmetic. See the x86 intrinsics guide for the instruction
forms, the IEEE NaN profile and the boundary of the register image. -/

@[expose] public section

namespace Silmaril.X86.Intrinsics

open Datatype Numeric.Ieee754

inductive Width where
  | xmm | ymm | zmm
  deriving DecidableEq, Repr

abbrev Width.bits : Width → Nat
  | .xmm => 128
  | .ymm => 256
  | .zmm => 512

/-- The absence of a writemask differs from a mask whose bits are all clear. -/
inductive Mask where
  | all
  | merge (k : BitVec 64)
  | zero (k : BitVec 64)
  deriving DecidableEq, Repr

def Mask.active (m : Mask) (i : Nat) : Bool :=
  match m with
  | .all => true
  | .merge k | .zero k => k.getLsbD i

def Mask.fallback {bits : Nat} (m : Mask) (old : BitVec bits) : BitVec bits :=
  match m with
  | .zero _ => 0
  | _ => old

/-- In a scalar XMM result the mask governs only element zero. -/
inductive Form : Nat → Type where
  | packed {bits} : Form bits
  | scalar : Form 128

def Form.copies {bits : Nat} (form : Form bits) (i : Nat) : Bool :=
  match form with
  | .packed => false
  | .scalar => i != 0

/-- Embedded rounding on the supported EVEX forms implies SAE. -/
inductive Rounding where
  | supplied (mode : RoundingMode)
  | embedded (mode : RoundingMode)

def Rounding.mode : Rounding → RoundingMode
  | .supplied m | .embedded m => m

def Rounding.sae : Rounding → Bool
  | .supplied _ => false
  | .embedded _ => true

/-- A register image and the five newly raised IEEE flags of each destination lane. -/
structure Output (bits n : Nat) where
  value : BitVec bits
  flags : Fin n → Flags

/-- Union across this operation only. No incoming status or trap state. -/
def Output.raised {bits n} (r : Output bits n) : Flags :=
  Flags.ofFunction fun e => (List.finRange n).any fun i => (r.flags i).contains e

/-- Binary lane interpretation of a complete register image. -/
structure FP (bits : Nat) (F : Std.Interchange) : Prop where
  lanes : Packed bits (F.w + F.t + 1)

namespace FP

theorem ps (w : Width) : FP w.bits .binary32 := ⟨by cases w <;> exact ⟨by decide, by decide⟩⟩
theorem pd (w : Width) : FP w.bits .binary64 := ⟨by cases w <;> exact ⟨by decide, by decide⟩⟩
theorem ph (w : Width) : FP w.bits .binary16 := ⟨by cases w <;> exact ⟨by decide, by decide⟩⟩

variable {bits : Nat} {F : Std.Interchange} (p : FP bits F)

abbrev Index := p.lanes.Index

def read (x : BitVec bits) (i : p.Index) : Binary F := ⟨p.lanes.get x i⟩

def pack (f : p.Index → Binary F) : BitVec bits := p.lanes.pack fun i => (f i).bits

/-- Copy the upper scalar slots before considering the mask. Only active lanes call f. -/
def lane (form : Form bits) (upper old : BitVec bits) (m : Mask) (sae : Bool)
    (f : p.Index → Result (Binary F)) (i : p.Index) : Result (Binary F) :=
  if form.copies i.val then .pure (p.read upper i)
  else if m.active i.val then
    let r := f i
    if sae then .pure r.value else r
  else .pure ⟨m.fallback (p.lanes.get old i)⟩

def run (form : Form bits) (upper old : BitVec bits) (m : Mask) (sae : Bool)
    (f : p.Index → Result (Binary F)) : Output bits (bits / (F.w + F.t + 1)) :=
  let r := p.lane form upper old m sae f
  ⟨p.pack fun i => (r i).value, fun i => (r i).flags⟩

/-- Repack the result of the existing x86 IEEE profile without canonicalizing NaNs. -/
def ofOutcome (F : Std.Interchange) (r : Std.Fields × Flags) : Result (Binary F) :=
  ⟨Binary.ofFields F r.1, r.2⟩

inductive Op where
  | add | sub | mul | div | sqrt
  deriving DecidableEq, Repr

/-- SQRT reads the second source. The first supplies the upper scalar slots. -/
def Op.eval (op : Op) (rc : RoundingMode) (x y : Binary F) : Result (Binary F) :=
  let isa := Std.Isa.x86SSE
  ofOutcome F <| match op with
  | .add => isa.add F.encoding rc x.fields y.fields
  | .sub => isa.sub F.encoding rc x.fields y.fields
  | .mul => isa.mul F.encoding rc x.fields y.fields
  | .div => isa.div F.encoding rc x.fields y.fields
  | .sqrt => isa.sqrt F.encoding rc y.fields

def arith (op : Op) (rc : Rounding) (x y : BitVec bits)
    (form : Form bits := .packed) (m : Mask := .all) (old : BitVec bits := x) :=
  p.run form x old m rc.sae fun i => op.eval rc.mode (p.read x i) (p.read y i)

inductive Order where
  | o132 | o213 | o231
  deriving DecidableEq, Repr

inductive Fused where
  | madd | msub | nmadd | nmsub | maddsub | msubadd
  deriving DecidableEq, Repr

/-- Apply signs before the single delivery. MADDSUB subtracts on even lanes. -/
def Fused.eval (op : Fused) (order : Order) (rc : RoundingMode) (i : Nat)
    (d x y : Binary F) : Result (Binary F) :=
  let (a, b, c) := match order with
    | .o132 => (d, y, x)
    | .o213 => (x, d, y)
    | .o231 => (x, y, d)
  let negProduct := op == .nmadd || op == .nmsub
  let negAddend := match op with
    | .msub | .nmsub => true
    | .maddsub => i % 2 == 0
    | .msubadd => i % 2 == 1
    | _ => false
  let a' := if negProduct && !a.datum.isNaN then -a else a
  let c' := if negAddend && !c.datum.isNaN then -c else c
  ofOutcome F (Std.Isa.x86SSE.fma F.encoding rc a'.fields b.fields c'.fields)

/-- FMA3 preserves the upper scalar slots of operand one (the destination). -/
def fused (op : Fused) (order : Order) (rc : Rounding) (d x y : BitVec bits)
    (form : Form bits := .packed) (m : Mask := .all) :=
  p.run form d d m rc.sae fun i =>
    op.eval order rc.mode i.val (p.read d i) (p.read x i) (p.read y i)

end FP
end Silmaril.X86.Intrinsics
