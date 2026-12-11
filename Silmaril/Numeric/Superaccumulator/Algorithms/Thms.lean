module

public import Silmaril.Numeric.Superaccumulator.Algorithms.Defs
public import Silmaril.Numeric.Superaccumulator.Rounding.Thms
import Silmaril.Numeric.Superaccumulator.Chunked.Packed.Thms
import Silmaril.Proofs.Numeric.Superaccumulator.Algorithms.Composition

/-! Admission, lossless block interchange and one reproducible packed delivery. -/

public section

namespace Silmaril.Numeric.Superaccumulator.Algorithms

open Ieee754 Ieee754.Std

variable {F : Interchange} {k : Kind}

/-- Provision a disjoint block for every input count up to `m`. -/
theorem chunked_sized {w m len : Nat} (hw : 0 < w) (hlen : len ≤ m) :
    (Backend.chunked w (Chunked.Packed.lowWords F k w m) : Backend F k).accepts len = true :=
  decide_eq_true (Chunked.Packed.lowWords_sufficient F k hw hlen)

theorem backend_eq (b : Backend F k) (xs : List (Binned.Input F k)) :
    b.run? xs = if b.accepts xs.length then some (reduce (Binned.denseInput F k) xs) else none :=
  Proofs.Numeric.Superaccumulator.Algorithms.backend_eq b xs

/-- Leaf admission is necessary and sufficient. The common state includes all presence bits. -/
theorem run_eq (t : Plan F k) :
    t.run? = if t.accepts then some (reduce (Binned.denseInput F k) t.inputs) else none :=
  Proofs.Numeric.Superaccumulator.Algorithms.run_eq t

/-- Applies to each subtree independently. -/
theorem capacity {t : Plan F k} {s : State F k} (h : t.run? = some s) :
    s.count = t.inputs.length ∧ s.Bounded :=
  Proofs.Numeric.Superaccumulator.Algorithms.capacity h

theorem total_word {t : Plan F k} {s : State F k} (h : t.run? = some s) {m : Nat}
    (hm : t.inputs.length ≤ m) : (BitVec.ofInt (width F k m) s.total).toInt = s.total :=
  word_exact (capacity h).2 ((capacity h).1.le.trans hm)

/-- Choices, partitions, permutations and join shapes may differ. -/
theorem run_perm {a b : Plan F k} (hp : a.inputs.Perm b.inputs) (hc : a.accepts = b.accepts) :
    a.run? = b.run? := by
  rw [run_eq, run_eq, hc, reduce_perm _ hp]

theorem finish_perm {a b : Plan F k} (hp : a.inputs.Perm b.inputs) (hc : a.accepts = b.accepts)
    (mode : RoundingMode) : a.finish? mode = b.finish? mode := by
  rw [Plan.finish?, Plan.finish?, run_perm hp hc]

theorem finish_eq (t : Plan F k) (mode : RoundingMode) :
    t.finish? mode =
      if t.accepts then some (Rounding.finish (reduce (Binned.denseInput F k) t.inputs) mode)
      else none := by
  rw [Plan.finish?, run_eq]
  cases t.accepts <;> rfl

/-- Equality includes all flags and all input classes, in every rounding mode. -/
theorem sum_eq (t : Plan F .sum) (mode : RoundingMode) :
    t.finish? mode =
      if t.accepts then some (Binary.deliver F mode (reference mode (t.inputs.map scalarSpec)))
      else none := by
  rw [finish_eq, ← Rounding.sumWith_eq]
  rfl

theorem dot_eq (t : Plan F .dot) (mode : RoundingMode) :
    t.finish? mode =
      if t.accepts then some (Binary.deliver F mode (reference mode (t.inputs.map productSpec)))
      else none := by
  rw [finish_eq, ← Rounding.dotWith_eq]
  rfl

end Silmaril.Numeric.Superaccumulator.Algorithms
