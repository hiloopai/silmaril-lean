module

public import Silmaril.X86.Intrinsics.Estimate.Defs
public import Silmaril.Numeric.Approx.Ball.Defs
public import Silmaril.Numeric.Approx.Formats.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Real-valued contracts for ordinary finite estimates. -/

@[expose] public section

namespace Silmaril.X86.Intrinsics.Estimate

open Numeric.Ieee754 Numeric.Approx

noncomputable def target (op : Op) (x : ℝ) : ℝ :=
  match op with
  | .reciprocal _ => 1 / x
  | .reciprocalSqrt _ => 1 / Real.sqrt x
  | .exp2 => (2 : ℝ) ^ x

def relative (op : Op) (F : Std.Interchange) (t z : ℝ) : Prop :=
  let radius := (op.tolerance F : ℝ) * |t|
  if op.legacy then dist z t ≤ radius else dist z t < radius

/-- The premise is about the finished encoding. Exceptional or tiny results
need a separate judgement and need not satisfy a relative error bound. -/
def admissible {F : Std.Interchange} (op : Op) (x z : Binary F) : Prop :=
  ∃ a b : ℝ, toValue x = Value.finite a ∧ toValue z = Value.finite b ∧
    relative op F (target op a) b

/-- Radius uses the observed estimate, so the center and radius need
no knowledge of the exact target. -/
noncomputable def enclosure (op : Op) (F : Std.Interchange) (z : ℝ) : Ball ℝ ℝ :=
  let ε : ℝ := op.tolerance F
  ⟨z, ε * (|z| / (1 - ε))⟩

end Silmaril.X86.Intrinsics.Estimate
