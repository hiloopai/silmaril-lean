module

public import Mathlib.Analysis.Complex.Norm
public import Silmaril.Numeric.Approx.Complex.Defs
public import Silmaril.Numeric.Approx.Ball.Defs
public import Silmaril.Numeric.Approx.Formats.Defs
public import Silmaril.Numeric.Ieee754.Precision.Defs

/-! Euclidean disks and single-rounding finite arithmetic. -/

@[expose] public section

namespace Silmaril.Numeric.Approx.Rect

open Ieee754

variable {α β : Type*}

/-- Change carriers without re-rounding or canonicalizing either word. -/
def f32 (z : Rect Binary32) : Rect F32 := z.map Binary32.equivF32
def f64 (z : Rect Binary64) : Rect F64 := z.map Binary64.equivF64

/-- Circumscribed disk of two scalar error intervals. -/
noncomputable def disk (a b : Ball ℝ ℝ) : Ball ℂ ℝ :=
  ⟨⟨a.center, b.center⟩, Real.sqrt (a.radius ^ 2 + b.radius ^ 2)⟩

/-- A negative radius denotes the empty disk, even though its square is positive. -/
def contains (b : Ball (Rect ℚ) ℚ) (p : Rect ℚ) : Bool :=
  decide (0 ≤ b.radius ∧ (p.sub b.center).normSq ≤ b.radius ^ 2)

/-- Membership with different point and center formats and a finite radius. -/
def containsFinite {R : Type*} [RealView R] [ExactView R ℚ]
    [GeneralView α] [GeneralExactView α ℚ] [GeneralView β] [GeneralExactView β ℚ]
    (b : Ball (Rect α) R) (p : Rect β) : Bool :=
  match b.center.exact? (κ := ℚ), p.exact? (κ := ℚ) with
  | some c, some x => contains ⟨c, toExact b.radius⟩ x
  | _, _ => false

/-- Keep the two sets of scalar flags separate. -/
def roundWith (F : Std.Interchange) (mode : RoundingMode) (z : Rect ℚ) :
    Rect (Result (Binary F)) := z.map (Binary.ofRatWith mode)

def inRange (F : Std.Interchange) (z : Rect ℚ) : Prop :=
  |z.re| ≤ F.fmt.maxFinite ∧ |z.im| ≤ F.fmt.maxFinite

noncomputable def radius (F : Std.Interchange) (z : Rect ℚ) : ℝ :=
  Real.sqrt ((Precision.errorBound F.fmt |z.re| : ℝ) ^ 2 +
    (Precision.errorBound F.fmt |z.im| : ℝ) ^ 2)

inductive Op where
  | add | sub | mul | div
  deriving DecidableEq, Repr

def Op.eval? (op : Op) (z w : Rect ℚ) : Option (Rect ℚ) :=
  match op with
  | .add => some (z.add w)
  | .sub => some (z.sub w)
  | .mul => some (z.scaledMul w)
  | .div => z.scaledDiv? w

noncomputable def Op.target (op : Op) (z w : ℂ) : ℂ :=
  match op with
  | .add => z + w
  | .sub => z - w
  | .mul => z * w
  | .div => z / w

/-- Fail on exceptional inputs or a zero divisor. Final overflow is delivered
with the requested rounding mode, just as in scalar conversion. -/
def Op.run? [GeneralView α] [GeneralExactView α ℚ] (op : Op)
    (F : Std.Interchange) (mode : RoundingMode) (z w : Rect α) :
    Option (Rect (Result (Binary F))) := do
  let a ← z.exact? (κ := ℚ)
  let b ← w.exact? (κ := ℚ)
  let q ← op.eval? a b
  return q.roundWith F mode

end Silmaril.Numeric.Approx.Rect
