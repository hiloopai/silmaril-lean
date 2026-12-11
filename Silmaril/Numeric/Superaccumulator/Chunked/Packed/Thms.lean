module

public import Silmaril.Numeric.Superaccumulator.Chunked.Packed.Defs
public import Silmaril.Numeric.Superaccumulator.Chunked.Thms
public import Silmaril.Numeric.Superaccumulator.Thms
import Silmaril.Proofs.Numeric.Superaccumulator.Chunked.Packed.Refinement

/-! Exact packed refinement, input-only capacity and invariance of all stored state. -/

public section

namespace Silmaril.Numeric.Superaccumulator.Chunked.Packed

open Ieee754 Ieee754.Std

variable {F : Interchange} {k : Kind} {w n : Nat} {α : Type}

/-! ## Updates and exact overflow conditions -/

theorem push_spec (hw : 0 < w) (a : Acc F k w n) (d : Superaccumulator.State F k) :
    (a.push? d).map Acc.observe =
      if Chunked.Fits w n (a.observe.total + d.total) then some (a.observe.merge d) else none :=
  Proofs.Numeric.Superaccumulator.Chunked.Packed.push_spec hw a d

theorem merge_spec (hw : 0 < w) (a b : Acc F k w n) :
    (a.merge? b).map Acc.observe =
      if Chunked.Fits w n (a.observe.total + b.observe.total)
      then some (a.observe.merge b.observe) else none :=
  Proofs.Numeric.Superaccumulator.Chunked.Packed.merge_spec hw a b

theorem grid_terms (f : α → Superaccumulator.State F k) (t : Plan α) :
    (t.grid f).terms = t.inputs.map (fun x => (f x).total) :=
  Proofs.Numeric.Superaccumulator.Chunked.Packed.grid_terms f t

/-- Success agrees on the whole dense state, including count and every summary bit. -/
theorem run_spec (hw : 0 < w) (f : α → Superaccumulator.State F k) (t : Plan α)
    (d : Superaccumulator.State F k) :
    (t.run? w n f).map Acc.observe = some d ↔
      (t.grid f).Safe w n ∧ reduce f t.inputs = d :=
  Proofs.Numeric.Superaccumulator.Chunked.Packed.run_spec hw f t d

/-- Safe executions with the same inputs give identical limbs, counts and summaries. -/
theorem run_perm_of_safe (hw : 0 < w) (f : α → Superaccumulator.State F k) {a b : Plan α}
    (hp : a.inputs.Perm b.inputs) (ha : (a.grid f).Safe w n) (hb : (b.grid f).Safe w n) :
    a.run? w n f = b.run? w n f :=
  Proofs.Numeric.Superaccumulator.Chunked.Packed.run_perm_of_safe hw f hp ha hb

theorem finish_spec (hw : 0 < w) (f : α → Superaccumulator.State F k) (mode : RoundingMode)
    (t : Plan α) (y : Result (Binary F)) :
    t.finish? w n f mode = some y ↔
      (t.grid f).Safe w n ∧ (reduce f t.inputs).finish mode = y :=
  Proofs.Numeric.Superaccumulator.Chunked.Packed.finish_spec hw f mode t y

/-! ## Input-only bounds for arbitrary block and merge orders -/

/-- Size the block once for a maximum input count. -/
theorem lowWords_sufficient (F : Interchange) (k : Kind) (hw : 0 < w) {m len : Nat}
    (hlen : len ≤ m) : width F k len ≤ w * (lowWords F k w m + 1) :=
  Proofs.Numeric.Superaccumulator.Chunked.Packed.lowWords_sufficient F k hw hlen

theorem width_pos_of_capacity {len : Nat} (hc : width F k len ≤ w * (n + 1)) : 0 < w :=
  Proofs.Numeric.Superaccumulator.Chunked.Packed.width_pos_of_capacity hc

/-- A term bound and the input length suffice for every intermediate subtotal. -/
theorem grid_budget (f : α → Superaccumulator.State F k) (t : Plan α)
    (hf : ∀ x, |(f x).total| < (2 : ℤ) ^ termBits F k)
    (hc : width F k t.inputs.length ≤ w * (n + 1)) :
    (Chunked.weight (t.grid f).terms : Int) < Chunked.limit w n :=
  Proofs.Numeric.Superaccumulator.Chunked.Packed.grid_budget f t hf hc

theorem run_perm (f : α → Superaccumulator.State F k) {a b : Plan α} (hp : a.inputs.Perm b.inputs)
    (hf : ∀ x, |(f x).total| < (2 : ℤ) ^ termBits F k)
    (hc : width F k a.inputs.length ≤ w * (n + 1)) : a.run? w n f = b.run? w n f :=
  Proofs.Numeric.Superaccumulator.Chunked.Packed.run_perm f hp hf hc

/-! ## Packed sums -/

theorem sum_safe (t : Plan (Binary F))
    (hc : width F .sum t.inputs.length ≤ w * (n + 1)) : (t.grid ofScalar).Safe w n :=
  safe_of_weight _ (grid_budget ofScalar t scalarTerm_lt hc)

theorem sum_run_perm {a b : Plan (Binary F)} (hp : a.inputs.Perm b.inputs)
    (hc : width F .sum a.inputs.length ≤ w * (n + 1)) :
    a.run? w n ofScalar = b.run? w n ofScalar :=
  run_perm ofScalar hp scalarTerm_lt hc

theorem sum_run_eq (t : Plan (Binary F))
    (hc : width F .sum t.inputs.length ≤ w * (n + 1)) :
    (t.run? w n ofScalar).map Acc.observe = some (sumState t.inputs) :=
  (run_spec (width_pos_of_capacity hc) ofScalar t _).mpr ⟨sum_safe t hc, rfl⟩

/-- Equality before rounding, including the exact zero sign and exceptional outcomes. -/
theorem sum_outcome (hw : 0 < w) {t : Plan (Binary F)} {a : Acc F .sum w n}
    (h : t.run? w n ofScalar = some a) (mode : RoundingMode) :
    a.observe.outcome mode = reference mode (t.inputs.map scalarSpec) := by
  have he : sumState t.inputs = a.observe :=
    ((run_spec (n := n) hw ofScalar t _).mp (by rw [h]; rfl)).2
  rw [← he, Superaccumulator.State.outcome, reference, (sumState_spec _).1, (sumState_spec _).2]

/-- Every successful result matches the decoded reference, even below the sufficient width. -/
theorem sum_finish_spec (hw : 0 < w) (t : Plan (Binary F)) (mode : RoundingMode)
    (y : Result (Binary F)) :
    t.finish? w n ofScalar mode = some y ↔
      (t.grid ofScalar).Safe w n ∧
        Binary.deliver F mode (reference mode (t.inputs.map scalarSpec)) = y := by
  rw [← sumWith_eq]
  exact finish_spec hw ofScalar mode t y

theorem sum_finish_eq (t : Plan (Binary F)) (mode : RoundingMode)
    (hc : width F .sum t.inputs.length ≤ w * (n + 1)) :
    t.finish? w n ofScalar mode =
      some (Binary.deliver F mode (reference mode (t.inputs.map scalarSpec))) :=
  (sum_finish_spec (width_pos_of_capacity hc) t mode _).mpr ⟨sum_safe t hc, rfl⟩

theorem sumWith?_eq (mode : RoundingMode) (xs : List (Binary F))
    (hc : width F .sum xs.length ≤ w * (n + 1)) :
    sumWith? w n mode xs = some (Binary.deliver F mode (reference mode (xs.map scalarSpec))) :=
  sum_finish_eq (.block xs) mode hc

theorem sumWith?_sized (hw : 0 < w) (mode : RoundingMode) (xs : List (Binary F)) :
    sumWith? w (lowWords F .sum w xs.length) mode xs = some (sumWith mode xs) := by
  rw [sumWith_eq]
  exact sumWith?_eq mode xs (lowWords_sufficient F .sum hw (le_refl _))

/-! ## Packed dot products -/

theorem dot_safe (t : Plan (Binary F × Binary F))
    (hc : width F .dot t.inputs.length ≤ w * (n + 1)) : (t.grid ofPair).Safe w n :=
  safe_of_weight _ (grid_budget ofPair t (fun p => dotTerm_lt p.1 p.2) hc)

theorem dot_run_perm {a b : Plan (Binary F × Binary F)} (hp : a.inputs.Perm b.inputs)
    (hc : width F .dot a.inputs.length ≤ w * (n + 1)) :
    a.run? w n ofPair = b.run? w n ofPair :=
  run_perm ofPair hp (fun p => dotTerm_lt p.1 p.2) hc

theorem dot_run_eq (t : Plan (Binary F × Binary F))
    (hc : width F .dot t.inputs.length ≤ w * (n + 1)) :
    (t.run? w n ofPair).map Acc.observe = some (dotState t.inputs) :=
  (run_spec (width_pos_of_capacity hc) ofPair t _).mpr ⟨dot_safe t hc, rfl⟩

/-- Equality before rounding, including the exact zero sign and exceptional outcomes. -/
theorem dot_outcome (hw : 0 < w) {t : Plan (Binary F × Binary F)} {a : Acc F .dot w n}
    (h : t.run? w n ofPair = some a) (mode : RoundingMode) :
    a.observe.outcome mode = reference mode (t.inputs.map productSpec) := by
  have he : dotState t.inputs = a.observe :=
    ((run_spec (n := n) hw ofPair t _).mp (by rw [h]; rfl)).2
  rw [← he, Superaccumulator.State.outcome, reference, (dotState_spec _).1, (dotState_spec _).2]

/-- Every successful result matches the decoded reference, even below the sufficient width. -/
theorem dot_finish_spec (hw : 0 < w) (t : Plan (Binary F × Binary F)) (mode : RoundingMode)
    (y : Result (Binary F)) :
    t.finish? w n ofPair mode = some y ↔
      (t.grid ofPair).Safe w n ∧
        Binary.deliver F mode (reference mode (t.inputs.map productSpec)) = y := by
  rw [← dotWith_eq]
  exact finish_spec hw ofPair mode t y

theorem dot_finish_eq (t : Plan (Binary F × Binary F)) (mode : RoundingMode)
    (hc : width F .dot t.inputs.length ≤ w * (n + 1)) :
    t.finish? w n ofPair mode =
      some (Binary.deliver F mode (reference mode (t.inputs.map productSpec))) :=
  (dot_finish_spec (width_pos_of_capacity hc) t mode _).mpr ⟨dot_safe t hc, rfl⟩

theorem dotWith?_eq (mode : RoundingMode) (xs : List (Binary F × Binary F))
    (hc : width F .dot xs.length ≤ w * (n + 1)) :
    dotWith? w n mode xs = some (Binary.deliver F mode (reference mode (xs.map productSpec))) :=
  dot_finish_eq (.block xs) mode hc

theorem dotWith?_sized (hw : 0 < w) (mode : RoundingMode) (xs : List (Binary F × Binary F)) :
    dotWith? w (lowWords F .dot w xs.length) mode xs = some (dotWith mode xs) := by
  rw [dotWith_eq]
  exact dotWith?_eq mode xs (lowWords_sufficient F .dot hw (le_refl _))

end Silmaril.Numeric.Superaccumulator.Chunked.Packed
