module

public import Silmaril.Proofs.Numeric.Expansion.Integration.Packed.Bands
import Silmaril.Numeric.EFT.Product.Fused.Thms

/-! Replace the fused correction flag by an equivalent test of occupied bits. -/

public section

namespace Silmaril.Proofs.Numeric.Expansion.Integration.Packed

open Silmaril.Numeric Silmaril.Numeric.Ieee754 Silmaril.Numeric.Expansion
open Silmaril.Numeric.Expansion.Integration.Packed EFT.Product

variable {x y : Binary64}

private theorem aligned (hx : Finite x) (hy : Finite y) :
    Multiple (-1074) (val x * val y) ↔ IsZero x ∨ IsZero y ∨ -1074 ≤ bands.low x + bands.low y := by
  rw [isZero_iff hx, isZero_iff hy]
  by_cases ha : val x = 0
  · simp [ha, Multiple]
  by_cases hb : val y = 0
  · simp [hb, Multiple]
  simp only [ha, hb, false_or, product_multiple_iff ha hb]

theorem fused_eq_checked (x y : Binary64) :
    fusedOps.twoProduct x y = (Fused.checked? x y).map (fun z => ⟨z.hi, z.lo⟩) := by
  change fusedProduct? x y = _
  unfold fusedProduct?
  cases hc : Fused.checked? x y with
  | none =>
    split
    · rename_i hg
      have h := (Fused.checked?_aligned_iff (value_finite hg.1) (value_finite hg.2.1)).mpr
        ⟨hg.2.2.1, (aligned hg.1 hg.2.1).mpr hg.2.2.2⟩
      rw [hc] at h
      contradiction
    · rfl
  | some z =>
    obtain ⟨hz, _, _, ha, hb, _⟩ := (Fused.checked?_iff x y z).mp hc
    have hx := finite_of_value ha
    have hy := finite_of_value hb
    obtain ⟨hh, hm⟩ := (Fused.checked?_aligned_iff (value_finite hx) (value_finite hy)).mp
      (by simp [hc])
    rw [ite_eq_left ⟨hx, hy, hh, (aligned hx hy).mp hm⟩, hz]
    rfl

theorem fused_productExact : ProductExact fusedOps := by
  intro x y p h
  rw [fused_eq_checked] at h
  obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨_, a, b, ha, hb, r, hh, _, hl⟩ := (Fused.checked?_iff x y z).mp hz
  change val z.hi + val z.lo = val x * val y
  rw [val_of_value hh, val_of_value hl, val_of_value ha, val_of_value hb]
  abel

end Silmaril.Proofs.Numeric.Expansion.Integration.Packed
