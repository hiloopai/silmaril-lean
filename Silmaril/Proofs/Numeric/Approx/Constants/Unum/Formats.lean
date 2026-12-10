module

public import Silmaril.Numeric.Approx.Constants.Unum.Defs

/-! # Checks for the named constants at common widths -/

public section

namespace Silmaril.Proofs.Numeric.Approx.Constants.Unum

open Silmaril.Numeric.Approx.Constants Silmaril.Numeric.Unum.TypeIII

theorem posit_checks (c : Constant) (n : ℕ) (hn : n ∈ positWidths) :
    let k := (c.posit n hn).bits.toNat
    c.bounds.PositOK n k ∧ c.bounds.PositBest n k ∧
      c.bounds.error (Posit.valueAt n false k) ≤ (2 : ℚ) ^ (c.binade - ((n : ℤ) - 4)) := by
  have hw := hn
  simp only [positWidths, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl <;> cases c <;> decide +kernel +revert

theorem typeI_available (c : Constant) {E : Silmaril.Numeric.Unum.TypeI.Env}
    (h : E ∈ typeIEnvs) : (c.bounds.typeI? E).isSome := by
  simp only [typeIEnvs, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> cases c <;> decide +kernel

end Silmaril.Proofs.Numeric.Approx.Constants.Unum
