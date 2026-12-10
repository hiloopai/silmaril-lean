module

public import Silmaril.Numeric.Approx.Constants.Unum.Defs
import Silmaril.Numeric.Approx.Core.Thms
import Silmaril.Numeric.Unum.TypeI.Enclosure.Thms
import Silmaril.Numeric.Unum.TypeI.Literal.Thms
import Silmaril.Numeric.Unum.TypeII.Thms

/-! # Inclusion in open gaps and rays -/

public section

namespace Silmaril.Proofs.Numeric.Approx.Constants.Unum

open Silmaril.Numeric.Approx Silmaril.Numeric.Approx.Constants Silmaril.Numeric.Unum

variable {i : Interval}

theorem not_point {α : Type*} [Enclosure α] {a : α} (h : i.Covered a) : ¬ IsPoint a := by
  obtain ⟨x, hl, hu⟩ := exists_between ((Rat.cast_lt (K := ℝ)).mpr h.ordered)
  obtain ⟨y, hy, hxy⟩ := exists_between hl
  rintro ⟨v, hv⟩
  have hx := h.mem ⟨hl, hu⟩
  have hy' := h.mem ⟨hy, hxy.trans hu⟩
  rw [hv, Set.mem_singleton_iff] at hx hy'
  exact hxy.ne (Value.finite_inj.mp (hy'.trans hx.symm))

theorem fitsI {E : TypeI.Env} {w : TypeI.Word E} (h : i.fitsTypeI w)
    {x : ℝ} (hx : i.Contains x) : Value.finite x ∈ enclose w := by
  simp only [Interval.fitsTypeI, decide_eq_true_eq] at h
  obtain ⟨hl, hr | ⟨hg, hu⟩⟩ := h
  · rw [w.enclose_ray hr]
    refine ⟨x, ?_, rfl⟩
    have lo := (Rat.cast_le (K := ℝ)).mpr hl
    cases hs : w.sign <;>
      simp only [hs, Bool.false_eq_true, ↓reduceIte, Dyadic.toReal, Rat.cast_neg, Set.mem_Iio,
        Set.mem_Ioi] at lo ⊢ <;> linarith [hx.1, hx.2]
  · rw [w.enclose_gap hg]
    refine ⟨x, ?_, rfl⟩
    have lo := (Rat.cast_le (K := ℝ)).mpr hl
    have hi := (Rat.cast_le (K := ℝ)).mpr hu
    cases hs : w.sign <;>
      simp only [hs, Bool.false_eq_true, ↓reduceIte, Dyadic.toReal, Rat.cast_neg, Set.mem_Ioo]
        at lo hi ⊢ <;>
      constructor <;> linarith [hx.1, hx.2]

theorem typeI_spec {E : TypeI.Env} {w : TypeI.Word E} (h : i.typeI? E = some w) :
    i.Covered w := by
  simp only [Interval.typeI?] at h
  split at h
  · rename_i hc
    cases Option.some.inj h
    exact ⟨hc.1, fitsI hc.2⟩
  · contradiction

theorem fitsII {c : TypeII.Cell ℚ} (h : i.fitsTypeII c)
    {x : ℝ} (hx : i.Contains x) : Value.finite x ∈ enclose c := by
  cases c <;> simp only [Interval.fitsTypeII, Bool.false_eq_true, decide_eq_true_eq] at h
  · exact hx.2.trans_le (Rat.cast_le.mpr h)
  · exact ⟨lt_of_le_of_lt (Rat.cast_le.mpr h.1) hx.1, hx.2.trans_le (Rat.cast_le.mpr h.2)⟩
  · exact lt_of_le_of_lt (Rat.cast_le.mpr h) hx.1

theorem typeII_spec {n : ℕ} {E : TypeII.Env ℚ n} {w : TypeII.Word n}
    (h : i.typeII? E = some w) : i.Covered (E.decode w) := by
  simp only [Interval.typeII?] at h
  split at h
  · rename_i hc
    cases Option.some.inj h
    exact ⟨hc.1, fitsII hc.2⟩
  · contradiction

-- For existing endpoint encodings, agreement is another sufficient certificate.
theorem typeI_agree {E : TypeI.Env} (ho : i.lo < i.hi)
    (he : TypeI.Word.ofRat E i.lo = TypeI.Word.ofRat E i.hi) :
    i.Covered (TypeI.Word.ofRat E i.lo) := by
  let w := TypeI.Word.ofRat E i.lo
  have l := TypeI.Word.ofRat_cases E i.lo
  have u := TypeI.Word.ofRat_cases E i.hi
  rw [← he] at u
  have hl : w.sign = decide (i.lo < 0) := (TypeI.Word.ofRat_layout E i.lo).2.2
  have hu : w.sign = decide (i.hi < 0) := by
    rw [show w = TypeI.Word.ofRat E i.hi from he]
    exact (TypeI.Word.ofRat_layout E i.hi).2.2
  suffices i.fitsTypeI w by exact ⟨ho, fitsI this⟩
  simp only [Interval.fitsTypeI, decide_eq_true_eq]
  cases hs : w.sign
  · have lo : 0 ≤ i.lo := by simpa [hs] using hl.symm
    rw [abs_of_nonneg lo] at l
    rw [abs_of_nonneg (lo.trans ho.le)] at u
    simp only [Bool.false_eq_true, ↓reduceIte]
    grind
  · have hi : i.hi < 0 := by simpa [hs] using hu.symm
    rw [abs_of_neg (ho.trans hi)] at l
    rw [abs_of_neg hi] at u
    simp only [↓reduceIte]
    grind

theorem typeII_agree {n : ℕ} {E : TypeII.Env ℚ n} (ho : i.lo < i.hi)
    (he : E.encode i.lo = E.encode i.hi) :
    i.Covered (E.decode (E.encode i.lo)) := by
  have l := (E.encode_eq_iff i.lo _).mp rfl
  have u := (E.encode_eq_iff i.hi _).mp he.symm
  suffices i.fitsTypeII (E.decode (E.encode i.lo)) by exact ⟨ho, fitsII this⟩
  cases hc : E.decode (E.encode i.lo) <;>
    simp only [hc, TypeII.Cell.contains, Interval.fitsTypeII, decide_eq_true_eq] at * <;>
    grind

end Silmaril.Proofs.Numeric.Approx.Constants.Unum
