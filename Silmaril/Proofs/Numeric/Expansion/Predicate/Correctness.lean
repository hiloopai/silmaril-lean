module

public import Silmaril.Numeric.Expansion.Predicate.Defs
import Silmaril.Proofs.Numeric.Expansion.Predicate.Enclosure
import Silmaril.Numeric.Expansion.Filter.Thms
import Mathlib.Tactic.Linarith

public section

namespace Silmaril.Proofs.Numeric.Expansion.Predicate

open Silmaril.Numeric.Ieee754 Silmaril.Numeric.Expansion.Filter
open Silmaril.Numeric.Expansion.Predicate

variable {F : Std.Interchange}

theorem gridDet_exact (a b c : Point F) (ha : a.Finite) (hb : b.Finite) (hc : c.Finite) :
    determinant a b c = (gridDet a b c : ℚ) * step F 0 ^ 2 := by
  unfold determinant gridDet
  rw [value_index _ ha.1, value_index _ ha.2, value_index _ hb.1,
    value_index _ hb.2, value_index _ hc.1, value_index _ hc.2]
  push_cast
  ring

theorem gridSign_correct (a b c : Point F) (ha : a.Finite) (hb : b.Finite) (hc : c.Finite) :
    gridSign a b c = orientation a b c := by
  have hp := pow_pos (step_pos F 0) 2
  simp [orientation, gridSign, gridDet_exact a b c ha hb hc,
    mul_neg_iff, hp, not_lt.mpr hp.le]

theorem filter_sound (a b c : Point F) (ha : a.Finite) (hb : b.Finite) (hc : c.Finite)
    {s : Ordering} (hs : (estimate a b c).sign? = some s) : s = orientation a b c := by
  have hp : 0 < areaUnit a b c := mul_pos (step_pos F _) (step_pos F _)
  have he := abs_le.mp (enclosure a b c ha hb hc)
  unfold Estimate.sign? at hs
  split_ifs at hs with hl hu
  · have h : ((estimate a b c).center : ℚ) < -(estimate a b c).radius := by exact_mod_cast hl
    have hn : determinant a b c / areaUnit a b c < 0 := by linarith only [he.2, h]
    have hd : determinant a b c < 0 := by simpa using (div_lt_iff₀ hp).mp hn
    simpa [orientation, hd] using hs.symm
  · have h : ((estimate a b c).radius : ℚ) < (estimate a b c).center := by exact_mod_cast hu
    have hn : 0 < determinant a b c / areaUnit a b c := by linarith only [he.1, h]
    have hd : 0 < determinant a b c := by simpa using (lt_div_iff₀ hp).mp hn
    simpa [orientation, hd, not_lt.mpr hd.le] using hs.symm

theorem orient2dUsing_spec {first refine : Refinement F} (hf : Sound first) (hr : Sound refine)
    (a b c : Point F) :
    (orient2dUsing first refine a b c).map Answer.sign =
      if a.Finite ∧ b.Finite ∧ c.Finite then some (orientation a b c) else none := by
  unfold orient2dUsing
  split_ifs with h
  · obtain ⟨ha, hb, hc⟩ := h
    cases hs : first a b c with
    | some s => exact congrArg some (hf a b c s ha hb hc hs)
    | none =>
      cases ht : refine a b c with
      | some t => exact congrArg some (hr a b c t ha hb hc ht)
      | none => exact congrArg some (gridSign_correct a b c ha hb hc)
  · rfl

theorem collinear_iff (a b c : Point F) (ha : a.Finite) (hb : b.Finite) (hc : c.Finite) :
    orient2d a b c = some ⟨.eq, .exact⟩ ↔ determinant a b c = 0 := by
  have he : orientation a b c = .eq ↔ determinant a b c = 0 := by
    simp only [orientation]
    split_ifs <;> simp_all <;> linarith
  rw [← he]
  simp only [orient2d, orient2dWith, orient2dUsing]
  rw [ite_eq_left ⟨ha, hb, hc⟩]
  cases hs : (estimate a b c).sign? with
  | none => simp [gridSign_correct a b c ha hb hc]
  | some s =>
    rw [← filter_sound a b c ha hb hc hs]
    unfold Estimate.sign? at hs
    split_ifs at hs <;> cases hs <;> simp

end Silmaril.Proofs.Numeric.Expansion.Predicate
