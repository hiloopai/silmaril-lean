module

public import Silmaril.Numeric.Unum.TypeIII.Defs
import Silmaril.Numeric.Approx.Core.Thms
import Silmaril.Proofs.Numeric.Unum.TypeIII.Posit

/-! Native and shared comparisons agree precisely on the ordered domain. -/

public section

namespace Silmaril.Proofs.Numeric.Unum.TypeIII

open Silmaril.Numeric Silmaril.Numeric.Unum.TypeIII

variable {n : Nat}

theorem toValue_eq (p : Posit n) :
    Approx.toValue p = p.decode.elim .nan (fun d => Approx.Value.finite d.toReal) := by
  change Approx.toValue p.asGeneral = _
  unfold Posit.asGeneral
  cases p.decode <;> rfl

theorem finite_iff (p : Posit n) : Approx.IsFinite p ↔ p ≠ Posit.nar p.valid := by
  rw [Ne, ← decode_none, Approx.IsFinite, toValue_eq]
  cases p.decode <;> simp [Approx.Value.finite]

theorem orderedLT_iff (p q : Posit n) :
    Approx.OrderedLT p q ↔
      p ≠ Posit.nar p.valid ∧ q ≠ Posit.nar q.valid ∧ p.nativeCompare q = .lt := by
  simp only [Approx.OrderedLT, toValue_eq, ne_eq, ← decode_none]
  cases hp : p.decode <;> cases hq : q.decode <;>
    simp [Approx.Value.finite, Approx.Value.ordered]
  rw [nativeCompare_finite hp hq, compare_lt_iff_lt]
  simp

theorem orderedEq_iff (p q : Posit n) :
    Approx.OrderedEq p q ↔ p ≠ Posit.nar p.valid ∧ p = q := by
  rw [Approx.orderedEq_iff, ne_eq, ← decode_none p]
  simp only [Approx.IsNaN, toValue_eq, ← decode_injective.eq_iff]
  cases p.decode <;> cases q.decode <;>
    simp [Approx.Value.finite, Dyadic.toReal, Dyadic.toRat_inj]

end Silmaril.Proofs.Numeric.Unum.TypeIII
