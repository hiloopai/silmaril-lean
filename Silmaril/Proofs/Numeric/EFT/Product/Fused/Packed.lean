module

public import Silmaril.Numeric.EFT.Product.Fused.Defs
import Silmaril.Numeric.Ieee754.Precision.Binary.Thms

/-! Transport the specified high rounding and the FMA's own flags to packed words. -/

public section

namespace Silmaril.Proofs.Numeric.EFT.Product.Fused

open Silmaril.Numeric.Ieee754 Silmaril.Numeric.Ieee754.Std
open Silmaril.Numeric.EFT.Add Silmaril.Numeric.EFT.Product.Fused

variable {F : Interchange} {a b : Binary F} {x y h : ℚ}

theorem finite_iff (a : Binary F) : a.fields.exp ≠ F.expMax ↔ ∃ x, value? a = some x := by
  unfold value? Binary.datum Interchange.decode
  split_ifs <;> simp_all

private theorem unpack (ha : value? a = some x) :
    ∃ s m, a.datum = .fin s m ∧ 0 ≤ m ∧ Std.signed s m = x := by
  unfold value? at ha
  split at ha
  · rename_i s m hd
    exact ⟨s, m, hd, Grid.rep_nonneg (Precision.datum_finite hd).1, Option.some.inj ha⟩
  · contradiction

/-- A nonfinite operand cannot produce a finite nearest-even product. -/
theorem operands (hh : value? (a * b) = some h) :
    ∃ x y, value? a = some x ∧ value? b = some y := by
  obtain ⟨s, m, hd, _, _⟩ := unpack hh
  have ht := Binary.deliver_spec (F := F) .nearestTiesToEven (exactMul a.datum b.datum)
  change Deliver _ _ _ _ (a * b).datum _ at ht
  rw [hd] at ht
  cases ha : a.datum <;> cases hb : b.datum
  case fin.fin => simp [value?, ha, hb]
  all_goals
    rw [ha, hb] at ht
    simp [exactMul, nanOutcome, Datum.isNaN, Deliver] at ht
  all_goals split_ifs at ht <;> simp at ht

private theorem abs_signed (s : Bool) {m : ℚ} (hm : 0 ≤ m) : |Std.signed s m| = m := by
  cases s <;> simp [Std.signed, abs_of_nonneg hm]

private theorem signed_mul (s t : Bool) (m n : ℚ) :
    Std.signed (s ^^ t) (m * n) = Std.signed s m * Std.signed t n := by
  cases s <;> cases t <;> simp [Std.signed]

theorem mul_rounded (ha : value? a = some x) (hb : value? b = some y)
    (hh : value? (a * b) = some h) : Rounded F.fmt (x * y) h := by
  obtain ⟨s, m, hs, hm, rfl⟩ := unpack ha
  obtain ⟨t, n, ht, hn, rfl⟩ := unpack hb
  rw [← Binary.mulWith_rne, Binary.mulWith, hs, ht] at hh
  change value? (Binary.deliver F .nearestTiesToEven (.num (s ^^ t) (m * n))).value = _ at hh
  have hmn := mul_nonneg hm hn
  obtain ⟨r, _, hr, _, hd, _⟩ := Binary.deliver_num_spec (F := F) .nearestTiesToEven (s ^^ t) hmn
  have hr' : F.fmt.grid.RoundMag .nearestTiesToEven (s ^^ t) (m * n) r := by simpa using hr
  rw [value?, hd] at hh
  split_ifs at hh
  · contradiction
  · rw [← Option.some.inj hh, ← signed_mul]
    constructor <;> rw [abs_signed _ hmn, abs_signed _ (Grid.rep_nonneg hr'.rep)]
    · exact hr'
    · exact Precision.signed_error _ _ _

private theorem datum_neg (a : Binary F) : (-a).datum = a.datum.neg := by
  simp only [Binary.datum, Binary.fields_neg, Interchange.decode]
  split_ifs <;> rfl

private theorem ofSigned_spec (q : ℚ) (z : Bool) :
    ∃ s, ofSigned q z = .num s |q| ∧ Std.signed s |q| = q := by
  rcases lt_trichotomy q 0 with hn | rfl | hp
  · exact ⟨true, by simp [ofSigned, hn.ne, hn], by simp [Std.signed, abs_of_neg hn]⟩
  · exact ⟨z, by simp [ofSigned], by simp [Std.signed]⟩
  · exact ⟨false, by simp [ofSigned, hp.ne', hp.not_gt], by simp [Std.signed, abs_of_pos hp]⟩

private theorem correction_spec (ha : value? a = some x) (hb : value? b = some y)
    (hh : value? (a * b) = some h) :
    let l := Binary.fmaWith .nearestTiesToEven a b (-(a * b))
    ∃ s, Std.signed s |x * y - h| = x * y - h ∧
      RoundSpec F.fmt .afterRounding .nearestTiesToEven s |x * y - h| l.value.datum l.flags := by
  obtain ⟨s, m, hs, _, rfl⟩ := unpack ha
  obtain ⟨t, n, ht, _, rfl⟩ := unpack hb
  obtain ⟨u, k, hu, _, rfl⟩ := unpack hh
  have hs' := Binary.fmaWith_spec .nearestTiesToEven a b (-(a * b))
  rw [datum_neg, hs, ht, hu] at hs'
  let z := sumZeroSign .nearestTiesToEven (s ^^ t) (!u)
  change Deliver _ _ _ (ofSigned (Std.signed (s ^^ t) (m * n) + Std.signed (!u) k) z) _ _ at hs'
  have hn : Std.signed (!u) k = -Std.signed u k := by cases u <;> simp [Std.signed]
  rw [signed_mul, hn, ← sub_eq_add_neg] at hs'
  obtain ⟨v, hv, he⟩ := ofSigned_spec (Std.signed s m * Std.signed t n - Std.signed u k) z
  rw [hv, Deliver, abs_abs] at hs'
  exact ⟨v, he, hs'⟩

theorem flag_iff (ha : value? a = some x) (hb : value? b = some y)
    (hh : value? (a * b) = some h) :
    (Binary.fmaWith .nearestTiesToEven a b (-(a * b))).flags.inexact = false ↔
      value? (twoProd a b).lo = some (x * y - h) := by
  obtain ⟨s, he, r, _, hr, _, hd, hf⟩ := correction_spec ha hb hh
  simp only [twoProd, Binary.fma, value?, hd, hf]
  by_cases ho : F.fmt.maxFinite < r
  · simp [ho, overflowResult]
  · simp only [ho, ↓reduceIte, false_or, decide_eq_false_iff_not, not_not, Option.some.injEq]
    constructor
    · intro hval
      have : r = |x * y - h| := by simpa using hval
      rwa [this]
    · intro hval
      have hm : 0 ≤ r := by simpa using Grid.rep_nonneg hr.rep
      simpa [abs_signed s hm] using congrArg abs hval

theorem flags_empty (ha : value? a = some x) (hb : value? b = some y)
    (hh : value? (a * b) = some h) (hr : F.fmt.grid.Rep |x * y - h|)
    (hm : |x * y - h| ≤ F.fmt.maxFinite) :
    (Binary.fmaWith .nearestTiesToEven a b (-(a * b))).flags = {} := by
  obtain ⟨s, _, hs⟩ := correction_spec ha hb hh
  rw [(hs.unique (roundQ_spec _ _ _ _ (abs_nonneg _))).2, Precision.roundQ_exact hr hm]

end Silmaril.Proofs.Numeric.EFT.Product.Fused
