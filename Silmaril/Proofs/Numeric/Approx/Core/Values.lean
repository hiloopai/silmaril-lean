module

public import Silmaril.Numeric.Approx.Core.Defs

public section

namespace Silmaril.Proofs.Numeric.Approx.Core

open Silmaril.Numeric.Approx

theorem finite_iff (v : Value) :
    (∃ r, v = Value.finite r) ↔ v ≠ .nan ∧ v ≠ Value.negInf ∧ v ≠ Value.posInf := by
  change (∃ r : ℝ, v = .num (r : EReal)) ↔ v ≠ .nan ∧ v ≠ .num ⊥ ∧ v ≠ .num ⊤
  cases v with
  | nan => simp
  | num e => cases e using EReal.rec <;> simp

theorem ordered_iff (R : EReal → EReal → Prop) (v w : Value) :
    Value.ordered R v w ↔ ∃ a b, v = .num a ∧ w = .num b ∧ R a b := by
  cases v <;> cases w <;> simp [Value.ordered]

end Silmaril.Proofs.Numeric.Approx.Core
