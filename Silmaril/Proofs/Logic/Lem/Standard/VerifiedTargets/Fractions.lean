module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Fractions.Defs

/-! # Comparing two independent choices of the reciprocal at zero -/

public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Fractions.Proofs

open Library.Numbers
open Rational (holCons)
open Rational.Examples (fraction)
variable (q r : Int → Int) (s t : Rat)

theorem call_iff (n d : Int) :
    fraction (.hol q r) s n d = holCons t n d ↔ d ≠ 0 ∨ (n : Rat) * s = t := by
  by_cases hd : d = 0
  · subst d
    rw [Rational.Examples.computation]
    change Rational.divide (.hol q r) s (n : Rat) (0 : Rat) = holCons t n 0 ↔ _
    simp [Rational.hol_zero, holCons]
  · have h := (Rational.Examples.hol_printer_iff q r s n d).mpr (.inl hd)
    exact iff_of_true (h.trans (by simp only [holCons, ite_eq_right hd])) (.inl hd)

theorem function_iff :
    fraction (.hol q r) s = holCons t ↔ s = 0 ∧ t = 0 := by
  constructor
  · intro h
    have h0 := (call_iff q r s t 0 0).mp (congrFun (congrFun h 0) 0)
    have h1 := (call_iff q r s t 1 0).mp (congrFun (congrFun h 1) 0)
    have ht : t = 0 := by simpa [eq_comm] using h0
    exact ⟨by simpa [ht] using h1, ht⟩
  · rintro ⟨rfl, rfl⟩
    exact funext fun n => funext fun d => (Rational.Examples.hol_printer_all_iff q r 0).mpr rfl n d

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Fractions.Proofs
