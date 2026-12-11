module

public import Silmaril.Numeric.Expansion.Integration.Packed.Defs
import Silmaril.Numeric.EFT.Add.Thms
import Silmaril.Numeric.EFT.Product.Thms
import Silmaril.Numeric.Ieee754.Thms
import Silmaril.Numeric.Expansion.Filter.Thms

/-! Relate field guards to the finite observations of the packed transforms. -/

public section

namespace Silmaril.Proofs.Numeric.Expansion.Integration.Packed

open Silmaril.Numeric Silmaril.Numeric.Ieee754 Silmaril.Numeric.Expansion
open Silmaril.Numeric.Expansion.Integration.Packed

variable {x y : Binary64} {p : Pair Binary64} {q : ℚ}

theorem value_finite (h : Finite x) : EFT.Add.value? x = some (val x) := by
  obtain ⟨s, m, hd⟩ := (Filter.finite_iff x).mp h
  rw [EFT.Add.value?, val, Filter.value, hd]

theorem finite_of_value (h : EFT.Add.value? x = some q) : Finite x := by
  unfold EFT.Add.value? at h
  split at h
  · rename_i s m hd
    exact (Filter.finite_iff x).mpr ⟨s, m, hd⟩
  · contradiction

theorem val_of_value (h : EFT.Add.value? x = some q) : val x = q :=
  Option.some.inj ((value_finite (finite_of_value h)).symm.trans h)

theorem finite_of_nonzero (hx : val x ≠ 0) : Finite x := by
  unfold val Filter.value at hx
  split at hx
  · rename_i s m hd
    exact (Filter.finite_iff x).mpr ⟨s, m, hd⟩
  · contradiction

theorem val_zero : val 0 = 0 := by decide +kernel

theorem isZero_iff (h : Finite x) : IsZero x ↔ val x = 0 := by
  change x.fields.exp ≠ Std.Interchange.binary64.expMax at h
  unfold IsZero val Filter.value Binary.datum Std.Interchange.decode
  rw [ite_eq_right h]
  by_cases he : x.fields.exp = 0
  · rw [ite_eq_left he]
    cases x.fields.sign <;> simp [Std.signed, he, zpow_ne_zero _ (by norm_num : (2 : ℚ) ≠ 0)]
  · rw [ite_eq_right he]
    cases x.fields.sign <;> simp [Std.signed, he] <;> constructor <;> positivity

theorem finite_neg (x : Binary64) : Finite (-x) ↔ Finite x := by
  change (-x).fields.exp ≠ 2047 ↔ x.fields.exp ≠ 2047
  rw [Binary.fields_neg]

theorem val_neg (x : Binary64) : val (-x) = -val x := by
  have hd : (-x).datum = x.datum.neg := by
    simp only [Binary.datum, Binary.fields_neg, Std.Interchange.decode]
    split_ifs <;> rfl
  simp only [val, Filter.value, hd]
  cases x.datum with
  | fin s m => cases s <;> simp [Std.Datum.neg, Std.signed]
  | inf s => simp [Std.Datum.neg]
  | nan s => simp [Std.Datum.neg]

theorem sum_spec (h : ops.twoSum x y = some p) :
    Finite x ∧ Finite y ∧ (EFT.Add.Sum.mk p.hi p.lo).Exact (val x + val y) := by
  change twoSum? x y = some p at h
  unfold twoSum? at h
  split at h
  · rename_i hg
    cases Option.some.inj h
    exact ⟨hg.1, hg.2.1, EFT.Add.twoSum_spec (value_finite hg.1) (value_finite hg.2.1)
      (value_finite hg.2.2.1) (value_finite hg.2.2.2)⟩
  · contradiction

theorem sumExact : SumExact ops := by
  intro x y p h
  obtain ⟨_, _, r, hh, _, hl⟩ := sum_spec h
  change val p.hi + val p.lo = val x + val y
  rw [val_of_value hh, val_of_value hl]
  abel

theorem sumBound : SumBound ops (2 ^ (-53 : ℤ)) 0 := by
  intro x y p h
  obtain ⟨hx, hy, hz⟩ := sum_spec h
  have hl := hz
  obtain ⟨_, _, _, hl⟩ := hl
  have hb := hz.tail_bound (value_finite hx) (value_finite hy)
    (value_finite (finite_of_value hl))
  change |val p.lo| ≤ |val x + val y| * 2 ^ (-53 : ℤ) at hb
  simpa only [ops, add_zero, mul_comm] using hb

private theorem pair_value {z : DoubleDouble} (h : z.toRat? = some q) :
    Finite z.hi ∧ Finite z.lo ∧ val z.hi + val z.lo = q := by
  unfold DoubleDouble.toRat? at h
  cases hh : DoubleDouble.value? z.hi <;> cases hl : DoubleDouble.value? z.lo <;> simp [hh, hl] at h
  exact ⟨finite_of_value hh, finite_of_value hl, by rw [val_of_value hh, val_of_value hl, h]⟩

theorem product_spec (h : ops.twoProduct x y = some p) :
    Finite x ∧ Finite y ∧ Finite p.hi ∧ Finite p.lo ∧ val p.hi + val p.lo = val x * val y := by
  change twoProduct? x y = some p at h
  unfold twoProduct? at h
  split at h
  · rename_i hf
    refine ⟨hf.1, hf.2, ?_⟩
    split at h
    · rename_i hz
      cases Option.some.inj h
      have h0 : Finite 0 := by decide +kernel
      refine ⟨h0, h0, ?_⟩
      rcases hz with hx | hy
      · simp [val_zero, (isZero_iff hf.1).mp hx]
      · simp [val_zero, (isZero_iff hf.2).mp hy]
    · split at h
      · rename_i hg
        cases Option.some.inj h
        obtain ⟨a, b, ha, hb, hp⟩ := EFT.Product.twoProd_exact_of_fields x y
          hg.1 hg.2.1 hg.2.2.1 hg.2.2.2
        rw [← val_of_value ha, ← val_of_value hb] at hp
        exact pair_value hp
      · contradiction
  · contradiction

end Silmaril.Proofs.Numeric.Expansion.Integration.Packed
