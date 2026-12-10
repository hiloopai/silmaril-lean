module

public import Silmaril.Numeric.Approx.Ball.Binary.Defs
import Silmaril.Numeric.Approx.Ball.Thms
import Silmaril.Numeric.Approx.Formats.Thms

/-! Exact budget and directed rounding for a supplied center. -/

public section

namespace Silmaril.Proofs.Numeric.Approx.Ball

open Silmaril.Numeric.Approx Silmaril.Numeric.Ieee754

variable {C : Type*} [GeneralView C] [GeneralExactView C ℚ]
variable {F : Std.Interchange} {src : Ball ℚ ℚ} {c : C} {dst : Ball C (Binary F)}

theorem withBinaryRadius?_eq_some_iff :
    src.withBinaryRadius? F c = some dst ↔ ∃ q : ℚ,
      toGeneralExact (κ := ℚ) c = .num (Extended.finite q) ∧ 0 ≤ src.radius ∧
      src.radius + |src.center - q| ≤ F.fmt.maxFinite ∧
      dst = ⟨c, (Binary.ofRatWith .towardPositive (src.radius + |src.center - q|)).value⟩ := by
  unfold Ball.withBinaryRadius?
  constructor
  · split
    · rename_i q hq
      dsimp only
      split
      · rename_i hr
        exact fun h => ⟨q, hq, hr.1, hr.2, (Option.some.inj h).symm⟩
      · simp
    · simp
  · rintro ⟨q, hq, hr, hm, rfl⟩
    rw [hq]
    simp [Extended.finite, hr, hm]

theorem binaryRadius_outward {r : ℚ} (h0 : 0 ≤ r) (hm : r ≤ F.fmt.maxFinite) :
    ∃ u : ℚ, toValue (Binary.ofRatWith (F := F) .towardPositive r).value = Value.finite u ∧
      r ≤ u := by
  obtain ⟨_, u, _, hu, _, hru⟩ :=
    Binary.ofRatWith_bounds (F := F) r ((abs_of_nonneg h0).le.trans hm)
  refine ⟨_, ?_, hru⟩
  rw [Formats.binary_value, hu, Formats.datum_fin]

theorem withBinaryRadius?_readback (h : src.withBinaryRadius? F c = some dst) :
    ∃ b : Ball ℚ ℚ, dst.toRat? = some b ∧ src.radius + |src.center - b.center| ≤ b.radius := by
  obtain ⟨q, hc, hr, hm, rfl⟩ := withBinaryRadius?_eq_some_iff.mp h
  have hc' : toValue c = Value.finite (q : ℝ) := by
    rw [← GeneralExactView.coherent (κ := ℚ) c, hc]
    rfl
  let r := src.radius + |src.center - q|
  have h0 : 0 ≤ r := add_nonneg hr (abs_nonneg _)
  obtain ⟨u, hu, hru⟩ := binaryRadius_outward (F := F) h0 hm
  refine ⟨⟨q, u⟩, (Ball.toRat?_eq_some_iff _ _).mpr ?_, hru⟩
  exact ⟨hc', hu, h0.trans hru⟩

theorem enclose_subset_withBinaryRadius? (h : src.withBinaryRadius? F c = some dst) :
    enclose src ⊆ enclose dst := by
  obtain ⟨b, hb, hr⟩ := withBinaryRadius?_readback h
  obtain ⟨hc, hu, _⟩ := (Ball.toRat?_eq_some_iff _ _).mp hb
  apply Ball.enclose_subset src dst hc hu
  rw [toReal_rat, toReal_rat, Real.dist_eq]
  exact_mod_cast hr

end Silmaril.Proofs.Numeric.Approx.Ball
