module

public import Silmaril.Numeric.Approx.Witness.Defs
public import Silmaril.Numeric.Approx.Formats.Defs
public import Silmaril.Numeric.Ieee754.Std.Isa

/-! # Real specifications for IEEE arithmetic -/

@[expose] public section

namespace Silmaril.Numeric.Approx

open Ieee754 Formats

variable {A B C S T U : Type*}

namespace Witness

abbrev F32Real := Witness F32 ℝ
abbrev F64Real := Witness F64 ℝ
abbrev X87Real := Witness Supported80 ℝ

/-- Lift the delivered value while retaining exactly the flags of the approximate operation. -/
def liftResult (f : A → B → Result C) (g : S → T → U)
    (x : Witness A S) (y : Witness B T) : Result (Witness C U) :=
  (f x.approx y.approx).map fun c => ⟨c, g x.actual y.actual⟩

theorem project_liftResult (f : A → B → Result C) (g : S → T → U)
    (x : Witness A S) (y : Witness B T) :
    (liftResult f g x y).map approx = f x.approx y.approx := rfl

end Witness

namespace ErasedWitness

abbrev F32Real := ErasedWitness F32 ℝ
abbrev F64Real := ErasedWitness F64 ℝ
abbrev X87Real := ErasedWitness Supported80 ℝ

def liftResult (f : A → B → Result C) (g : Erased (S → T → U))
    (x : ErasedWitness A S) (y : ErasedWitness B T) : Result (ErasedWitness C U) :=
  (f x.approx y.approx).map fun c => ⟨c, .mk (g.out x.actual.out y.actual.out)⟩

theorem project_liftResult (f : A → B → Result C) (g : Erased (S → T → U))
    (x : ErasedWitness A S) (y : ErasedWitness B T) :
    (liftResult f g x y).map approx = f x.approx y.approx := rfl

@[simp] theorem reveal_liftResult (f : A → B → Result C) (g : Erased (S → T → U))
    (x : ErasedWitness A S) (y : ErasedWitness B T) :
    (liftResult f g x y).map reveal = Witness.liftResult f g.out x.reveal y.reveal := by
  simp [liftResult, Witness.liftResult, reveal, Result.map]

end ErasedWitness

namespace Witness.X87

/-- Control word bits 9:8 select 24, 53 or 64 significant bits.
The reserved setting (01) has no result. The exponent range stays extended. -/
def encoding? (pc : BitVec 2) : Option Std.Encoding :=
  let e := Std.X87.encoding .hardware
  match pc.toNat with
  | 0 => some { e with fmt := .x87PrecisionSingle }
  | 2 => some { e with fmt := .x87PrecisionDouble }
  | 3 => some e
  | _ => none

/-- Control word bits 11:10. -/
def mode (rc : BitVec 2) : RoundingMode :=
  match rc.toNat with
  | 0 => .nearestTiesToEven
  | 1 => .towardNegative
  | 2 => .towardPositive
  | _ => .towardZero

inductive Op where
  | add | mul

def Op.actual : Op → ℝ → ℝ → ℝ
  | .add => (· + ·)
  | .mul => (· * ·)

/-- Standard x87 profile. Keep original operand encodings and validate the packed result.
This returns the five IEEE flags. It does not execute an instruction. -/
def run? (op : Op) (pc rc : BitVec 2) (x y : Supported80) : Option (Result Supported80) := do
  let e ← encoding? pc
  let out : Std.Fields × Flags := match op with
    | .add => Std.Isa.x87.add e (mode rc) x.raw.fields y.raw.fields
    | .mul => Std.Isa.x87.mul e (mode rc) x.raw.fields y.raw.fields
  let v ← Supported80.ofRaw? (.ofFields out.1)
  return ⟨v, out.2⟩

@[simp] theorem run?_reserved (op : Op) (rc : BitVec 2) (x y : Supported80) :
    run? op 1 rc x y = none := rfl

end Witness.X87

namespace Witness

def x87? (op : X87.Op) (pc rc : BitVec 2) (x y : X87Real) : Option (Result X87Real) :=
  (X87.run? op pc rc x.approx y.approx).map fun r =>
    r.map fun v => ⟨v, op.actual x.actual y.actual⟩

theorem project_x87? (op : X87.Op) (pc rc : BitVec 2) (x y : X87Real) :
    (x87? op pc rc x y).map (Result.map approx) = X87.run? op pc rc x.approx y.approx := by
  unfold x87?
  cases X87.run? op pc rc x.approx y.approx <;> rfl

theorem actual_x87? {op : X87.Op} {pc rc : BitVec 2} {x y : X87Real} {r : Result X87Real}
    (h : x87? op pc rc x y = some r) : r.value.actual = op.actual x.actual y.actual := by
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
  rfl

end Witness

namespace ErasedWitness

def x87? (op : Witness.X87.Op) (pc rc : BitVec 2) (x y : X87Real) : Option (Result X87Real) :=
  (Witness.X87.run? op pc rc x.approx y.approx).map fun r =>
    r.map fun v => ⟨v, .mk (op.actual x.actual.out y.actual.out)⟩

theorem project_x87? (op : Witness.X87.Op) (pc rc : BitVec 2) (x y : X87Real) :
    (x87? op pc rc x y).map (Result.map approx) =
      Witness.X87.run? op pc rc x.approx y.approx := by
  unfold x87?
  cases Witness.X87.run? op pc rc x.approx y.approx <;> rfl

theorem actual_x87? {op : Witness.X87.Op} {pc rc : BitVec 2} {x y : X87Real} {r : Result X87Real}
    (h : x87? op pc rc x y = some r) :
    r.value.actual.out = op.actual x.actual.out y.actual.out := by
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
  exact Erased.out_mk _

theorem reveal_x87? (op : Witness.X87.Op) (pc rc : BitVec 2) (x y : X87Real) :
    (x87? op pc rc x y).map (Result.map reveal) = Witness.x87? op pc rc x.reveal y.reveal := by
  simp [x87?, Witness.x87?, Result.map, reveal, Function.comp_def]

end ErasedWitness
end Silmaril.Numeric.Approx
