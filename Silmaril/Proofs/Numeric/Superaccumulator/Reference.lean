module

public import Silmaril.Numeric.Superaccumulator.Defs
import Silmaril.Proofs.Numeric.Superaccumulator.Reduction

/-! # Refinement of the decoded rational reference -/

public section

namespace Silmaril.Proofs.Numeric.Superaccumulator

open Silmaril.Numeric.Superaccumulator Silmaril.Numeric.Ieee754 Silmaril.Numeric.Ieee754.Std

variable {F : Interchange} {k : Kind} {α : Type}

theorem reduce_spec (f : α → State F k) (e : α → Exact ℚ) (xs : List α)
    (hv : ∀ x, (f x).value = finitePart (e x))
    (hs : ∀ x, (f x).summary = Summary.ofExact (e x)) :
    (reduce f xs).value = ((xs.map e).map finitePart).sum ∧
      (reduce f xs).summary = referenceSummary (xs.map e) := by
  induction xs with
  | nil => simp [reduce, State.value, referenceSummary]
  | cons x xs ih =>
    rw [reduce_cons, merge_value, hv, ih.1]
    constructor
    · simp only [List.map_cons, List.sum_cons]
    · change ((f x).summary.merge (reduce f xs).summary) = _
      rw [hs, ih.2]
      rfl

theorem referenceSummary_eq (es : List (Exact ℚ)) :
    referenceSummary es =
      { pos := es.any (fun e => (Summary.ofExact e).pos)
        neg := es.any (fun e => (Summary.ofExact e).neg)
        posInf := es.any (fun e => (Summary.ofExact e).posInf)
        negInf := es.any (fun e => (Summary.ofExact e).negInf)
        nan := es.any (fun e => (Summary.ofExact e).nan)
        invalid := es.any (fun e => (Summary.ofExact e).invalid) } := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    change (Summary.ofExact e).merge (referenceSummary es) = _
    rw [ih]
    rfl

private theorem finite_summary (es : List (Exact ℚ))
    (h : ∀ e ∈ es, ∃ s m, e = .num s m) :
    let r := referenceSummary es
    r.posInf = false ∧ r.negInf = false ∧ r.nan = false ∧ r.invalid = false := by
  induction es with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | cons e es ih =>
    obtain ⟨s, m, rfl⟩ := h e (by simp)
    exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem reference_finite (mode : RoundingMode) (es : List (Exact ℚ))
    (h : ∀ e ∈ es, ∃ s m, e = .num s m) :
    reference mode es = ofSigned (es.map finitePart).sum ((referenceSummary es).zeroSign mode) := by
  obtain ⟨hp, hn, hq, hi⟩ := finite_summary es h
  simp [reference, Summary.outcome, hp, hn, hq, hi]

end Silmaril.Proofs.Numeric.Superaccumulator
