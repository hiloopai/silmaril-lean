module

public import Silmaril.Numeric.Expansion.Predicate.Packed.Defs
import Silmaril.Numeric.Expansion.Filter.Packed.Thms
import Silmaril.Numeric.Expansion.Predicate.Thms
import Silmaril.Proofs.Numeric.Expansion.Predicate.Packed.Enclosure
import Mathlib.Tactic.Linarith

public section

namespace Silmaril.Proofs.Numeric.Expansion.Predicate.Packed

open Silmaril.Numeric.Expansion.Filter Silmaril.Numeric.Expansion.Filter.Packed
open Silmaril.Numeric.Expansion.Predicate (Refinement Sound Answer orientation determinant gridSign_correct)
open Silmaril.Numeric.Expansion.Predicate.Packed

theorem filter_sound : Sound filter? := by
  intro a b c s ha hb hc h
  obtain ⟨e, he, hs⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨hd, hbnd, hpos, herr⟩ := enclosure ha hb hc he
  unfold Estimate.sign? at hs
  by_cases ht : (core e.threshold).lessThan (core (magnitude e.center)) = true
  · rw [ite_eq_left ht, Option.some.injEq] at hs
    have hg := (compare_magnitude hbnd hd).mp ht
    have hv : 0 < 1 - v := by decide +kernel
    have hlt : |determinant a b c - value e.center| < |value e.center| := by
      calc
        _ ≤ (1 - v) * value e.threshold + v * |value e.center| := herr
        _ < (1 - v) * |value e.center| + v * |value e.center| :=
          add_lt_add_left (mul_lt_mul_of_pos_left hg hv) _
        _ = _ := by ring
    have heq := signed_value hd
    by_cases hn : e.center.fields.sign = true
    · rw [ite_eq_left hn] at hs heq
      have hneg : determinant a b c < 0 := by linarith only [(abs_lt.mp hlt).2, heq]
      simp [orientation, ← hs, hneg]
    · rw [ite_eq_right hn] at hs heq
      have hgt : 0 < determinant a b c := by linarith only [(abs_lt.mp hlt).1, heq]
      simp [orientation, ← hs, hgt, not_lt.mpr hgt.le]
  · simp [ht] at hs

theorem orient2dWith_spec {refine : Refinement .binary64} (hr : Sound refine) (a b c : Point64) :
    (orient2dWith refine a b c).map Answer.sign =
      if a.Finite ∧ b.Finite ∧ c.Finite then some (orientation a b c) else none := by
  unfold orient2dWith
  split_ifs with h
  · obtain ⟨ha, hb, hc⟩ := h
    cases hs : filter? a b c with
    | some s => exact congrArg some (filter_sound a b c s ha hb hc hs)
    | none =>
      cases ht : refine a b c with
      | some t => exact congrArg some (hr a b c t ha hb hc ht)
      | none => exact congrArg some (gridSign_correct a b c ha hb hc)
  · rfl

theorem orient2dWith_path (refine : Refinement .binary64) (a b c : Point64) :
    (orient2dWith refine a b c).map Answer.path =
      if a.Finite ∧ b.Finite ∧ c.Finite then
        if (filter? a b c).isSome then some .filter
        else if (refine a b c).isSome then some .refinement else some .exact
      else none := by
  unfold orient2dWith
  by_cases h : a.Finite ∧ b.Finite ∧ c.Finite
  · rw [ite_eq_left h, ite_eq_left h]
    cases filter? a b c <;> cases refine a b c <;> rfl
  · rw [ite_eq_right h, ite_eq_right h]; rfl

theorem collinear_iff (a b c : Point64) (ha : a.Finite) (hb : b.Finite) (hc : c.Finite) :
    orient2d a b c = some ⟨.eq, .exact⟩ ↔ determinant a b c = 0 := by
  have he : orientation a b c = .eq ↔ determinant a b c = 0 := by
    simp only [orientation]
    split_ifs <;> simp_all <;> linarith
  rw [← he]
  unfold orient2d orient2dWith
  rw [ite_eq_left ⟨ha, hb, hc⟩]
  cases hs : filter? a b c with
  | none => simp [gridSign_correct a b c ha hb hc]
  | some s =>
    rw [← filter_sound a b c s ha hb hc hs]
    obtain ⟨e, _, ht⟩ := Option.bind_eq_some_iff.mp hs
    unfold Estimate.sign? at ht
    split_ifs at ht <;> cases ht <;> simp

end Silmaril.Proofs.Numeric.Expansion.Predicate.Packed
