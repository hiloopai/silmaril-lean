module

public import Silmaril.Numeric.Ieee754.DoubleDouble.Checked.Defs
import Silmaril.Numeric.Ieee754.DoubleDouble.Thms
import Silmaril.Numeric.Ieee754.Precision.Binary.Thms
import Silmaril.Numeric.Ieee754.Std.EncodingCorrect

/-! Error of two rounds, exact normalization, and reduction to finite pair addition. -/

public section

namespace Silmaril.Proofs.Numeric.Ieee754.DoubleDouble.Checked

open Silmaril.Numeric.Ieee754 Silmaril.Numeric.Ieee754.DoubleDouble
open Silmaril.Numeric.Ieee754.DoubleDouble.Checked

local notation "fmt64" => Std.Interchange.binary64.fmt

private theorem round_error {q h : ℚ} (hh : value? (rn q) = some h) :
    |q - h| ≤ max ((2 : ℚ) ^ (-53 : ℤ) * |q|) ((2 : ℚ) ^ (-1075 : ℤ)) := by
  obtain ⟨hr, _, he⟩ := round_spec hh
  rw [he, abs_sub_comm]
  by_cases ht : |q| < (2 : ℚ) ^ (fmt64).emin
  · have err := Precision.subnormal_error (abs_nonneg q) ht hr
    rw [show (fmt64).emin - (fmt64).prec = -1075 by decide] at err
    exact err.trans (le_max_right _ _)
  · have err := Precision.normal_error (le_of_not_gt ht) hr
    rw [show -((fmt64).prec : ℤ) = -53 by decide, mul_comm] at err
    exact err.trans (le_max_left _ _)

private theorem flags_eq {q v : ℚ} {z : DoubleDouble}
    (hz : (ofRat q).value = some z) (hv : z.toRat? = some v) :
    (ofRat q).flags = finiteFlags q v := by
  change (split? q).bind normalize? = some z at hz
  simp only [ofRat, hz, Option.bind_some, hv]

private theorem stages {q : ℚ} {z : DoubleDouble} (hz : (ofRat q).value = some z) :
    z.Normalized ∧ ∃ h l r, value? (rn q) = some h ∧ value? (rn (q - h)) = some l ∧
      value? (rn (h + l)) = some r ∧ z.toRat? = some (h + l) := by
  obtain ⟨t, ht, hn⟩ := Option.bind_eq_some_iff.mp hz
  obtain ⟨hv, hnz, _⟩ := normalize_spec hn
  obtain ⟨v, hvt, hs⟩ := Option.bind_eq_some_iff.mp hn
  obtain ⟨r, hr, _⟩ := Option.bind_eq_some_iff.mp hs
  have hvz := hv.trans hvt
  obtain ⟨h, hh, heq⟩ := Option.bind_eq_some_iff.mp ht
  change some (DoubleDouble.mk (rn q) (rn (q - h))) = some t at heq
  rw [← Option.some.inj heq] at hvt
  obtain ⟨k, l, hk, hl, hkl⟩ := toRat?_eq_some_iff.mp hvt
  change value? (rn q) = some k at hk
  change value? (rn (q - h)) = some l at hl
  have kh := Option.some.inj (hk.symm.trans hh)
  rw [kh] at hkl
  exact ⟨hnz, h, l, r, hh, hl, hkl ▸ hr, hkl ▸ hvz⟩

theorem ofRat_spec {q : ℚ} {z : DoubleDouble} (hz : (ofRat q).value = some z) :
    Approximates q z (ofRat q).flags := by
  obtain ⟨hnz, h, l, _, hh, hl, _, hvz⟩ := stages hz
  refine ⟨hnz, h + l, hvz, flags_eq hz hvz, ?_⟩
  have err := compose_error (u := (2 : ℚ) ^ (-53 : ℤ)) (η := (2 : ℚ) ^ (-1075 : ℤ))
    (by positivity) (by norm_num) (by positivity) (round_error hh) (round_error hl)
  rw [pow_two, ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)] at err
  exact err

theorem ofRat_succeeds_iff (q : ℚ) :
    (∃ z, (ofRat q).value = some z) ↔ ∃ h l k,
      value? (rn q) = some h ∧ value? (rn (q - h)) = some l ∧ value? (rn (h + l)) = some k := by
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨_, h, l, k, hh, hl, hk, _⟩ := stages hz
    exact ⟨h, l, k, hh, hl, hk⟩
  · rintro ⟨h, l, k, hh, hl, hk⟩
    let t := DoubleDouble.mk (rn q) (rn (q - h))
    have ht : split? q = some t := by simp [split?, t, hh]
    have hv : t.toRat? = some (h + l) := toRat?_eq_some_iff.mpr ⟨h, l, hh, hl, rfl⟩
    exact ⟨_, Option.bind_eq_some_iff.mpr ⟨t, ht, (normalize_exact hv hk).1⟩⟩

-- Comparing the high round with maxFinite leaves enough room for the low
-- round's error, even at the upper endpoint. Compare the low round with zero.
theorem ofRat_in_range {q : ℚ} (hq : |q| ≤ (fmt64).maxFinite) :
    ∃ z, (ofRat q).value = some z := by
  obtain ⟨h, hh⟩ := rn_finite_of_le hq
  obtain ⟨hr, _, he⟩ := round_spec hh
  have hgap : |q - h| ≤ (fmt64).maxFinite - |q| := by
    rw [he, abs_sub_comm]
    have eq := Precision.nearest_le hr (fmt64).rep_maxFinite
    rwa [abs_of_nonneg (sub_nonneg.mpr hq)] at eq
  obtain ⟨l, hl⟩ := rn_finite_of_le (hgap.trans (sub_le_self _ (abs_nonneg q)))
  obtain ⟨lr, _, le⟩ := round_spec hl
  have hlow : |q - h - l| ≤ |q - h| := by
    rw [le, abs_sub_comm]
    simpa using Precision.nearest_le lr (fmt64).grid.rep_zero
  have hy : |h + l| ≤ (fmt64).maxFinite := calc
    |h + l| = |q - (q - h - l)| := by congr 1; ring
    _ ≤ |q| + |q - h - l| := abs_sub _ _
    _ ≤ |q| + ((fmt64).maxFinite - |q|) := add_le_add_right (hlow.trans hgap) _
    _ = (fmt64).maxFinite := add_sub_cancel _ _
  obtain ⟨k, hk⟩ := rn_finite_of_le hy
  exact (ofRat_succeeds_iff q).mpr ⟨h, l, k, hh, hl, hk⟩

theorem ofRat_zero_result {q : ℚ} {z : DoubleDouble}
    (hz : (ofRat q).value = some z) (hv : z.toRat? = some 0) : z = ⟨0, 0⟩ := by
  obtain ⟨_, _, hn⟩ := Option.bind_eq_some_iff.mp hz
  have hid := (normalize_spec hn).2.2
  rw [normalize?, hv, Option.bind_some] at hid
  have hzero : split? 0 = some ⟨0, 0⟩ := by decide +kernel
  exact Option.some.inj (hid.symm.trans hzero)

-- A finite word's additive inverse is also exactly representable.
private theorem negative_word {x : Binary64} {a : ℚ} (hx : value? x = some a) :
    value? (rn (-a)) = some (-a) := by
  have hs : (fmt64).grid.Rep |-a| ∧ |-a| ≤ (fmt64).maxFinite := by
    unfold value? at hx
    split at hx
    · rename_i s m hd
      obtain ⟨hr, hm⟩ := Precision.datum_finite hd
      have he : |-a| = m := by
        rw [abs_neg, ← Option.some.inj hx]
        cases s <;> simp [Std.signed, abs_of_nonneg (Std.Grid.rep_nonneg hr)]
      rw [he]
      exact ⟨hr, hm⟩
    · contradiction
  obtain ⟨h, hh⟩ := rn_finite_of_le hs.2
  obtain ⟨hr, _, he⟩ := round_spec hh
  have hz := Precision.nearest_le hr hs.1
  rw [abs_sub_comm, ← he, sub_self, abs_zero] at hz
  exact hh.trans (congrArg some (sub_eq_zero.mp (abs_nonpos_iff.mp hz)).symm)

private theorem negative_pair {x : DoubleDouble} {a : ℚ} (hx : x.toRat? = some a) :
    ∃ y : DoubleDouble, y.toRat? = some (-a) := by
  obtain ⟨h, l, hh, hl, rfl⟩ := toRat?_eq_some_iff.mp hx
  refine ⟨⟨rn (-h), rn (-l)⟩, toRat?_eq_some_iff.mpr ?_⟩
  exact ⟨-h, -l, negative_word hh, negative_word hl, by ring⟩

theorem ofRat_exact {x z : DoubleDouble} {q : ℚ}
    (hx : x.toRat? = some q) (hz : (ofRat q).value = some z) :
    z.Normalized ∧ z.toRat? = some q ∧ (ofRat q).flags = Flags.empty := by
  obtain ⟨t, ht, hn⟩ := Option.bind_eq_some_iff.mp hz
  have hs : x.normalize? = some t := by rw [normalize?, hx, Option.bind_some]; exact ht
  obtain ⟨hv, hnz, _⟩ := normalize_spec hn
  have he := hv.trans ((normalize_spec hs).1.trans hx)
  exact ⟨hnz, he, by rw [flags_eq hz he]; simp [finiteFlags, Flags.empty]⟩

theorem neg_exact {x z : DoubleDouble} {a : ℚ}
    (hx : x.toRat? = some a) (hz : (neg x).value = some z) :
    z.Normalized ∧ z.toRat? = some (-a) ∧ (neg x).flags = Flags.empty := by
  obtain ⟨y, hy⟩ := negative_pair hx
  simp only [neg, hx] at hz ⊢
  exact ofRat_exact hy hz

private theorem binary_value (f : ℚ → ℚ → Result (Option DoubleDouble)) (x y : DoubleDouble) :
    (binary f x y).value = x.toRat?.bind (fun a => y.toRat?.bind (fun b => (f a b).value)) := by
  unfold binary
  cases x.toRat? <;> cases y.toRat? <;> rfl

theorem add_value (x y : DoubleDouble) : (add x y).value = add? x y := by
  rw [add, binary_value]
  rfl

theorem sub_error {x y z : DoubleDouble} {a b : ℚ}
    (hx : x.toRat? = some a) (hy : y.toRat? = some b) (hz : (sub x y).value = some z) :
    ∃ v, z.toRat? = some v ∧ |v - (a - b)| ≤ (2 : ℚ) ^ (-106 : ℤ) * |a - b| := by
  obtain ⟨w, hw⟩ := negative_pair hy
  have he : sub x y = add x w := by simp only [sub, add, binary, hx, hy, hw, sub_eq_add_neg]
  rw [he, add_value] at hz
  rw [sub_eq_add_neg a b]
  exact add_error hx hw hz

end Silmaril.Proofs.Numeric.Ieee754.DoubleDouble.Checked
