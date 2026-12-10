module

public import Silmaril.Numeric.Superaccumulator.Algorithms.Defs
import Silmaril.Numeric.Superaccumulator.Binned.Delivery.Thms
import Silmaril.Numeric.Superaccumulator.Buffered.Overlap.Thms
import Silmaril.Numeric.Superaccumulator.Chunked.Packed.Thms

/-! Block readout and composition through the exact grid, count and summary. -/

public section

namespace Silmaril.Proofs.Numeric.Superaccumulator.Algorithms

open Silmaril.Numeric.Ieee754 Silmaril.Numeric.Ieee754.Std
open Silmaril.Numeric.Superaccumulator Silmaril.Numeric.Superaccumulator.Algorithms

variable {F : Interchange} {k : Kind}

private theorem chunked_block (w n : Nat) (xs : List (Binned.Input F k))
    (hc : width F k xs.length ≤ w * (n + 1)) :
    (Chunked.Packed.block? w n (Binned.denseInput F k) xs).map Chunked.Packed.Acc.observe =
      some (reduce (Binned.denseInput F k) xs) := by
  cases k with
  | sum => exact Chunked.Packed.sum_run_eq (.block xs) hc
  | dot => exact Chunked.Packed.dot_run_eq (.block xs) hc

theorem backend_eq (b : Backend F k) (xs : List (Binned.Input F k)) :
    b.run? xs = if b.accepts xs.length then some (reduce (Binned.denseInput F k) xs) else none := by
  cases b with
  | dense => rfl
  | binned => exact congrArg some (Binned.accumulate_dense F k xs)
  | buffered => exact congrArg some (Buffered.collect_spec xs).2
  | chunked w n =>
    simp only [Backend.run?, Backend.accepts, decide_eq_true_eq]
    split
    · exact chunked_block w n xs (by assumption)
    · rfl
  | overlap =>
    simp only [Backend.run?, Backend.accepts, decide_eq_true_eq]
    split <;> rename_i hc
    · obtain ⟨a, ha, _, he⟩ := Overlap.Packed.sum_spec xs hc
      rw [ha, Option.map_some, he]
      rfl
    · simp [Overlap.Packed.sum?, hc]
  | twoLevel =>
    simp only [Backend.run?, Backend.accepts, decide_eq_true_eq]
    split <;> rename_i hc
    · obtain ⟨a, ha, _, he⟩ := Buffered.Overlap.sum_spec xs hc
      rw [ha, Option.map_some, he]
      rfl
    · simp [Buffered.Overlap.sum?, Buffered.Overlap.Buffer.extend?, hc]

theorem run_eq (t : Plan F k) :
    t.run? = if t.accepts then some (reduce (Binned.denseInput F k) t.inputs) else none := by
  induction t with
  | block b xs => exact backend_eq b xs
  | join l r il ir =>
    simp only [Plan.run?, Plan.inputs, Plan.accepts, il, ir, reduce_append]
    cases l.accepts <;> cases r.accepts <;> rfl

theorem capacity {t : Plan F k} {s : State F k} (h : t.run? = some s) :
    s.count = t.inputs.length ∧ s.Bounded := by
  rw [run_eq] at h
  split at h
  · cases Option.some.inj h
    cases k with
    | sum => exact sumState_capacity t.inputs
    | dot => exact dotState_capacity t.inputs
  · contradiction

end Silmaril.Proofs.Numeric.Superaccumulator.Algorithms
