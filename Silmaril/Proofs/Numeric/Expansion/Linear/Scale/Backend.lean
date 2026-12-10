module

public import Silmaril.Numeric.Expansion.Linear.Scale.Defs
import Silmaril.Numeric.Expansion.Integration.Packed.Linear.Thms
import Silmaril.Numeric.EFT.Product.Fused.Thms

/-! Instantiate the local laws using the public packed EFT contracts. -/

public section

namespace Silmaril.Proofs.Numeric.Expansion.Linear.Scale

open Silmaril.Numeric Silmaril.Numeric.Ieee754 Silmaril.Numeric.Expansion
open Integration.Packed Silmaril.Numeric.Expansion.Linear.Scale

variable {x y : Binary64} {p : Pair Binary64} {s : ℚ}

private theorem observed (h : EFT.Add.value? x = some s) : val x = s := by
  unfold EFT.Add.value? at h
  unfold val Filter.value
  cases hd : x.datum <;> simp_all

private theorem settled (h : (EFT.Add.Sum.mk p.hi p.lo).Exact s) : Settled s p := by
  obtain ⟨r, hh, hr, hl⟩ := h
  have hv : val p.hi = r := observed hh
  exact ⟨hv.symm ▸ hr, by rw [hv]; exact observed hl⟩

private theorem product (h : ops.twoProduct x y = some p) : Settled (val x * val y) p := by
  obtain ⟨hx, hy, hh, _, he⟩ := product_spec h
  change val p.hi + val p.lo = val x * val y at he
  refine ⟨?_, eq_sub_of_add_eq' he⟩
  change twoProduct? x y = some p at h
  unfold twoProduct? at h
  rw [ite_eq_left ⟨hx, hy⟩] at h
  split at h
  · cases Option.some.inj h
    have hz : val 0 = 0 := by decide +kernel
    change val 0 + val 0 = val x * val y at he
    change EFT.Add.Rounded _ (val x * val y) (val 0)
    rw [← he, hz, zero_add]
    constructor
    · rw [abs_zero]
      exact ⟨0, 0, Std.Grid.isDown_zero _, Std.Grid.isUp_zero _, (Std.pick_self _ _ _ _ _).symm⟩
    · simp
  · split at h
    · cases Option.some.inj h
      exact EFT.Product.Fused.mul_rounded (value_finite hx) (value_finite hy) (value_finite hh)
    · contradiction

theorem split_backend : Backend ops :=
  ⟨rfl, fun _ _ _ h => settled (sum_spec h).2.2, fun _ _ _ h => product h⟩

theorem fused_backend : Backend fusedOps := by
  refine ⟨rfl, split_backend.sum, ?_⟩
  intro x y p h
  rw [fused_eq_checked] at h
  obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨_, u, v, hx, hy, he⟩ := (EFT.Product.Fused.checked?_iff x y z).mp hz
  rw [observed hx, observed hy]
  exact settled he

theorem fast_ordered : Ordered Integration.Packed.Linear.fastCore? := by
  intro x y p ho hp
  have h : Integration.Packed.Linear.fast? x y = some p := by
    rw [← Integration.Packed.Linear.call_eq_fast]
    exact Silmaril.Numeric.Expansion.Linear.call_iff.mpr ⟨ho, hp⟩
  exact settled (Integration.Packed.Linear.fast_spec h).2.2.2.2

end Silmaril.Proofs.Numeric.Expansion.Linear.Scale
