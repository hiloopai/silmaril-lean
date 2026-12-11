module

public import Silmaril.Numeric.Ieee754.Defs
import Silmaril.Numeric.Ieee754.BinaryMagnitudeOrder
import Silmaril.Proofs.Numeric.Ieee754.Binary

/-! Interchange order and adjacent values, including the boundary at each signed zero. -/

public section

namespace Silmaril.Proofs.Numeric.Ieee754.Binary

open Silmaril.Numeric.Ieee754 Silmaril.Numeric.Ieee754.Std

variable {F : Interchange}

private theorem frac_lt (x : Binary F) : x.fields.frac < 2 ^ F.t :=
  Nat.mod_lt _ (Nat.two_pow_pos _)

private theorem index_exp (x : Binary F) : x.magnitudeIndex / 2 ^ F.t = x.fields.exp := by
  rw [Binary.magnitudeIndex, Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos _),
    Nat.div_eq_of_lt (frac_lt x), add_zero]

private theorem index_frac (x : Binary F) : x.magnitudeIndex % 2 ^ F.t = x.fields.frac := by
  rw [Binary.magnitudeIndex, Nat.mul_comm, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (frac_lt x)]

theorem ofMagnitudeIndex_index (x : Binary F) :
    Binary.ofMagnitudeIndex F x.fields.sign x.magnitudeIndex = x := by
  rw [Binary.ofMagnitudeIndex, index_exp, index_frac, ofFields_fields]

theorem orderKey_injective : Function.Injective (Binary.orderKey (F := F)) := by
  intro x y h
  have he : x.fields.sign = y.fields.sign ∧ x.magnitudeIndex = y.magnitudeIndex := by
    unfold Binary.orderKey at h
    cases hx : x.fields.sign <;> cases hy : y.fields.sign <;> simp [hx, hy] at h ⊢ <;> omega
  rw [← ofMagnitudeIndex_index x, ← ofMagnitudeIndex_index y, he.1, he.2]

private theorem index_fit {i : ℕ} (hi : i ≤ Binary.infinityIndex F) :
    i / 2 ^ F.t < 2 ^ F.w := by
  apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
  apply lt_of_le_of_lt hi
  exact Nat.mul_lt_mul_of_pos_right (by simp [Interchange.expMax]) (Nat.two_pow_pos _)

private theorem index_pack (s : Bool) {i : ℕ} (hi : i ≤ Binary.infinityIndex F) :
    (Binary.ofMagnitudeIndex F s i).magnitudeIndex = i ∧
      (Binary.ofMagnitudeIndex F s i).fields.sign = s := by
  have hf : (Binary.ofMagnitudeIndex F s i).fields = ⟨s, i / 2 ^ F.t, i % 2 ^ F.t⟩ :=
    fields_pack F _ (index_fit hi) (Nat.mod_lt _ (Nat.two_pow_pos _))
  simp only [Binary.magnitudeIndex, hf, Nat.div_add_mod', and_self]

private theorem infinity_pos (F : Interchange) : 0 < Binary.infinityIndex F := by
  have h : 1 < 2 ^ F.w := Nat.one_lt_pow (by have := F.hw; omega) (by decide)
  exact Nat.mul_pos (by unfold Interchange.expMax; omega) (Nat.two_pow_pos _)

theorem nextResult_rank (negative : Bool) (x : Binary F) (hx : x.magnitudeIndex ≤ Binary.infinityIndex F) :
    let r := Binary.nextResult negative x
    r.flags = {} ∧ r.value.magnitudeIndex ≤ Binary.infinityIndex F ∧
      r.value.fields.sign = (if x.magnitudeIndex = 0 then negative else x.fields.sign) ∧
      r.value.numericRank = if negative then max (x.numericRank - 1) (-(Binary.infinityIndex F : ℤ))
        else min (x.numericRank + 1) (Binary.infinityIndex F : ℤ) := by
  have hp := infinity_pos F
  simp only [Binary.nextResult, ite_eq_right (not_lt.mpr hx)]
  by_cases hz : x.magnitudeIndex = 0
  · obtain ⟨hi, hs⟩ := index_pack negative (show 1 ≤ Binary.infinityIndex F by omega)
    simp only [hz, ↓reduceIte, Result.pure, Flags.empty, Binary.numericRank, hi, hs, true_and]
    cases negative <;> simp <;> omega
  · let j := if x.fields.sign = negative then min (x.magnitudeIndex + 1) (Binary.infinityIndex F)
      else x.magnitudeIndex - 1
    have hj : j ≤ Binary.infinityIndex F := by unfold j; split <;> omega
    obtain ⟨hi, hs⟩ := index_pack x.fields.sign hj
    simp only [hz, ↓reduceIte, Result.pure, Flags.empty, true_and]
    change (Binary.ofMagnitudeIndex F _ j).magnitudeIndex ≤ _ ∧
      (Binary.ofMagnitudeIndex F _ j).fields.sign = _ ∧ (Binary.ofMagnitudeIndex F _ j).numericRank = _
    simp only [Binary.numericRank, hi, hs, hj, true_and]
    cases negative <;> cases h : x.fields.sign <;> simp [j, h] <;> omega

theorem isNaN_iff_index (x : Binary F) :
    F.isNaN x.fields = true ↔ Binary.infinityIndex F < x.magnitudeIndex := by
  have he : x.fields.exp < 2 ^ F.w := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hf := frac_lt x
  simp only [Interchange.isNaN, Bool.and_eq_true, beq_iff_eq, bne_iff_ne,
    Binary.infinityIndex, Binary.magnitudeIndex]
  by_cases h : x.fields.exp = F.expMax
  · rw [h]; simp
  · have hlt : x.fields.exp + 1 ≤ F.expMax := by unfold Interchange.expMax at *; omega
    have := Nat.mul_le_mul_right (2 ^ F.t) hlt
    rw [add_mul, one_mul] at this
    simp only [h, false_and, false_iff]; omega

private theorem finite_value {x : Binary F} {s : Bool} {m : ℚ} (hx : x.datum = .fin s m) :
    x.fields.sign = s ∧ BinaryMagnitude.value F.t F.fmt.emax x.magnitudeIndex = m := by
  unfold Binary.datum Interchange.decode at hx
  simp only [BinaryMagnitude.value, BinaryMagnitude.significand, BinaryMagnitude.spacing,
    BinaryMagnitude.radix, index_exp, index_frac]
  have hq : F.fmt.qmin = 1 - (F.fmt.emax : ℤ) - F.t := by
    simp [BinFormat.qmin, BinFormat.emin, Interchange.fmt]
  split_ifs at hx with he hf hz
  · simpa [hz, hq] using (Datum.fin.inj hx)
  · have hn : 1 ≤ x.fields.exp := by omega
    have hb : (x.fields.exp : ℤ) - 1 + F.fmt.qmin = (x.fields.exp : ℤ) - F.fmt.emax - F.t := by
      rw [hq]; omega
    simpa [hz, max_eq_left hn, hb] using (Datum.fin.inj hx)

theorem numericRank_lt_iff {x y : Binary F} {s t : Bool} {m n : ℚ}
    (hx : x.datum = .fin s m) (hy : y.datum = .fin t n) :
    x.numericRank < y.numericRank ↔ Std.signed s m < Std.signed t n := by
  obtain ⟨hs, hm⟩ := finite_value hx
  obtain ⟨ht, hn⟩ := finite_value hy
  have hmono := BinaryMagnitude.value_strictMono F.t F.fmt.emax
  have h0 := BinaryMagnitude.value_zero F.t F.fmt.emax
  have hm0 := F.encoding.decode_nonneg _ _ _ hx
  have hn0 := F.encoding.decode_nonneg _ _ _ hy
  have hz : x.magnitudeIndex = 0 ↔ m = 0 := by rw [← hm, ← h0, hmono.injective.eq_iff]
  simp only [Binary.numericRank, hs, ht, Std.signed]
  cases s <;> cases t <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · simp only [Int.ofNat_lt, ← hm, ← hn, hmono.lt_iff_lt]
  · exact iff_of_false (by omega) (not_lt.mpr ((neg_nonpos.mpr hn0).trans hm0))
  · rcases hm0.eq_or_lt with h | h
    · rw [hz.mpr h.symm, ← h]; simp only [Nat.cast_zero, neg_zero]
      rw [← hn, ← h0, hmono.lt_iff_lt]; omega
    · exact iff_of_true (by have := mt hz.mp h.ne'; omega) ((neg_neg_of_pos h).trans_le hn0)
  · simp only [neg_lt_neg_iff, Int.ofNat_lt, ← hm, ← hn, hmono.lt_iff_lt]

theorem magnitudeIndex_lt_iff {x y : Binary F} {s t : Bool} {m n : ℚ}
    (hx : x.datum = .fin s m) (hy : y.datum = .fin t n) :
    x.magnitudeIndex < y.magnitudeIndex ↔ m < n := by
  rw [← (finite_value hx).2, ← (finite_value hy).2,
    (BinaryMagnitude.value_strictMono F.t F.fmt.emax).lt_iff_lt]

private theorem minMax_pack (rule : MinMaxRule) (isMax : Bool) (x y : Binary F) :
    let p := minMax F.encoding (fun _ => F.encoding.defaultNaN false) rule isMax x.fields y.fields
    (Binary.ofFields F p.1).fields = p.1 := by
  have hc : (Binary.ofFields F (F.encoding.defaultNaN false)).fields = F.encoding.defaultNaN false :=
    fields_deliver F .nearestTiesToEven (.nan false)
  have h := numericMinMax_cases F.encoding isMax x.fields y.fields
  unfold minMax
  cases rule <;> dsimp only <;> split_ifs <;>
    first | exact hc | rw [ofFields_fields] | rcases h with h | h <;> rw [h, ofFields_fields]

theorem extremumResult_std (op : Binary.Extremum) (x y : Binary F)
    (h : op.byMagnitude = false ∨ F.isNaN x.fields ∨ F.isNaN y.fields ∨
      x.magnitudeIndex = y.magnitudeIndex) :
    let r := Binary.extremumResult op x y
    (r.value.fields, r.flags) = minMax F.encoding (fun _ => F.encoding.defaultNaN false)
      op.rule op.isMax x.fields y.fields := by
  have he : (op.byMagnitude && !F.isNaN x.fields && !F.isNaN y.fields &&
      x.magnitudeIndex != y.magnitudeIndex) = false := by
    rcases h with h | h | h | h <;> simp [h]
  simp only [Binary.extremumResult, he, Bool.false_eq_true, ↓reduceIte, minMax_pack]

private theorem finite_not_nan {x : Binary F} {s : Bool} {m : ℚ} (hx : x.datum = .fin s m) :
    F.isNaN x.fields = false := by
  unfold Binary.datum Interchange.decode at hx
  split_ifs at hx <;> simp_all [Interchange.isNaN]

theorem extremumResult_magnitude (op : Binary.Extremum) (hop : op.byMagnitude)
    {x y : Binary F} {s t : Bool} {m n : ℚ}
    (hx : x.datum = .fin s m) (hy : y.datum = .fin t n) (hne : m ≠ n) :
    Binary.extremumResult op x y =
      Result.pure (if decide (m < n) == op.isMax then y else x) := by
  have hi : x.magnitudeIndex ≠ y.magnitudeIndex := by
    intro h
    exact hne (by rw [← (finite_value hx).2, ← (finite_value hy).2, h])
  simp [Binary.extremumResult, hop, finite_not_nan hx, finite_not_nan hy, hi,
    magnitudeIndex_lt_iff hx hy]

theorem inf_iff_index (x : Binary F) :
    x.datum = .inf x.fields.sign ↔ x.magnitudeIndex = Binary.infinityIndex F := by
  have h : x.magnitudeIndex = Binary.infinityIndex F ↔
      x.fields.exp = F.expMax ∧ x.fields.frac = 0 := by
    constructor
    · intro hi
      rw [← index_exp, ← index_frac, hi, Binary.infinityIndex]
      simp
    · rintro ⟨he, hf⟩
      simp [Binary.magnitudeIndex, Binary.infinityIndex, he, hf]
  rw [h, Binary.datum, Interchange.decode]
  split_ifs <;> simp_all

theorem finite_iff_index (x : Binary F) :
    (∃ m, x.datum = .fin x.fields.sign m) ↔ x.magnitudeIndex < Binary.infinityIndex F := by
  have he := isNaN_iff_index x
  have hi := inf_iff_index x
  unfold Binary.datum Interchange.decode at hi ⊢
  split_ifs at hi ⊢ <;> simp_all [Interchange.isNaN] <;> omega

end Silmaril.Proofs.Numeric.Ieee754.Binary
