module

public import Silmaril.Numeric.Expansion.Integration.Geometry.Binary64.Defs
import Silmaril.Numeric.Expansion.Integration.Geometry.Thms
import Silmaril.Numeric.Expansion.Integration.Packed.Thms

/-! # Discharging the expansion backend contracts for both product modes -/

public section

namespace Silmaril.Proofs.Numeric.Expansion.Geometry

open Silmaril.Numeric.Ieee754 Silmaril.Numeric.Expansion Silmaril.Numeric.Expansion.Geometry

theorem backend64_lawful (mode : Products) : (backend64 mode).Lawful Integration.Packed.bands := by
  have enc (x a : Binary64) (hx : Filter.Finite x)
      (he : (backend64 mode).encode x = some a) : Filter.value a = Filter.value x := by
    change (if Filter.Finite x then some x else none) = some a at he
    rw [ite_eq_left hx, Option.some.injEq] at he
    rw [he]
  cases mode with
  | split =>
    exact ⟨Integration.Packed.val_zero, Integration.Packed.val_neg, enc,
      Integration.Packed.sumExact, Integration.Packed.productExact,
      Integration.Packed.sumSeparated, Integration.Packed.fits⟩
  | fused =>
    refine ⟨?_, Integration.Packed.val_neg, enc,
      Integration.Packed.fused_sumExact, Integration.Packed.fused_productExact,
      Integration.Packed.fused_sumSeparated, Integration.Packed.fused_fits⟩
    simpa only [backend64, Integration.Packed.fusedOps] using Integration.Packed.val_zero

theorem refine64_sound (mode : Products) (q : Packed .binary64) (hq : Finite q) {s : Ordering}
    (hs : refine64? mode q = some s) : s = sign (determinant q) := by
  obtain ⟨xs, he, rfl⟩ := Option.map_eq_some_iff.mp hs
  obtain ⟨hn, hv⟩ := expansion_spec (backend64_lawful mode) q hq he
  rw [← hv]
  cases mode with
  | split => exact Integration.Packed.sign_eq hn
  | fused =>
    change Integration.Packed.sign xs = sign (value Integration.Packed.fusedOps xs)
    rw [Integration.Packed.fused_value]
    exact Integration.Packed.sign_eq hn

theorem decide64_exact_iff (q : Packed .binary64) (mode : Products) :
    (decide64 q mode).map Predicate.Answer.path = some .exact ↔
      Finite q ∧ (estimate q).sign? = none ∧ expansion? (backend64 mode) q = none := by
  unfold decide64 decideWith
  split_ifs with h
  · cases he : (estimate q).sign? with
    | some s => simp
    | none =>
      cases hx : expansion? (backend64 mode) q <;> simp [refine64?, hx, h]
  · simp [h]

end Silmaril.Proofs.Numeric.Expansion.Geometry
