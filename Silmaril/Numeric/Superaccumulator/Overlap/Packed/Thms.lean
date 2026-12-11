module

public import Silmaril.Numeric.Superaccumulator.Overlap.Packed.Defs
public import Silmaril.Numeric.Superaccumulator.Overlap.Thms
public import Silmaril.Numeric.Superaccumulator.Thms
import Silmaril.Proofs.Numeric.Superaccumulator.Overlap.Packed.Bridge

/-! # Packed binary64 refinement, tree independence and one final rounding -/

public section

namespace Silmaril.Numeric.Superaccumulator.Overlap.Packed

open Ieee754

theorem term_eq (x : Binary64) : (term x).units = scalarTerm x :=
  Proofs.Numeric.Superaccumulator.Overlap.Packed.term_eq x

/-- Alignment is exact down to the least negative subnormal. -/
theorem term_finite {a : Binary64} {s : Bool} {x : ℚ} (h : a.datum = .fin s x) :
    ((term a).units : ℚ) * quantum .binary64 .sum = Ieee754.Std.signed s x := by
  rw [term_eq, scalarTerm_finite h]

theorem add_spec {a : Acc} (ha : Valid a.block) (hc : a.block.count < capacity) (x : Binary64) :
    Valid (a.add x).block ∧ (a.add x).read = a.read.merge (ofScalar x) :=
  Proofs.Numeric.Superaccumulator.Overlap.Packed.add_spec ha hc x

theorem join_spec {a b : Acc} (ha : Valid a.block) (hb : Valid b.block)
    (hc : a.block.count + b.block.count ≤ capacity) :
    ∃ c, a.join? b = some c ∧ Valid c.block ∧ c.read = a.read.merge b.read :=
  Proofs.Numeric.Superaccumulator.Overlap.Packed.join_spec ha hb hc

theorem sum_spec (xs : List Binary64) (hc : xs.length ≤ capacity) :
    ∃ a, sum? xs = some a ∧ Valid a.block ∧ a.read = sumState xs :=
  Proofs.Numeric.Superaccumulator.Overlap.Packed.sum_spec xs hc

/-- No prefix or subtree fit hypothesis is needed beyond the total count. -/
theorem tree_spec (t : Tree) (hc : t.terms.length ≤ capacity) :
    ∃ a, t.run? = some a ∧ Valid a.block ∧ a.read = sumState t.terms :=
  Proofs.Numeric.Superaccumulator.Overlap.Packed.tree_spec t hc

theorem tree_reject (t : Tree) (hc : capacity < t.terms.length) : t.run? = none :=
  Proofs.Numeric.Superaccumulator.Overlap.Packed.tree_reject t hc

/-- Includes simultaneous rejection. The unnormalized chunks may differ. -/
theorem tree_perm {s t : Tree} (h : s.terms.Perm t.terms) :
    s.run?.map Acc.read = t.run?.map Acc.read :=
  Proofs.Numeric.Superaccumulator.Overlap.Packed.tree_perm h

/-- Same bits and flags in every mode, also for special inputs. -/
theorem sumWith_eq (mode : RoundingMode) (xs : List Binary64) (hc : xs.length ≤ capacity) :
    sumWith? mode xs = some (sumWith mode xs) := by
  obtain ⟨a, e, _, h⟩ := sum_spec xs hc
  simp [sumWith?, e, h, sumWith]

theorem tree_finish (mode : RoundingMode) (t : Tree) (hc : t.terms.length ≤ capacity) :
    t.run?.map (fun a => a.read.finish mode) =
      some (Binary.deliver .binary64 mode (reference mode (t.terms.map scalarSpec))) := by
  obtain ⟨a, e, _, h⟩ := tree_spec t hc
  rw [e, Option.map_some, h, ← Superaccumulator.sumWith_eq]
  rfl

end Silmaril.Numeric.Superaccumulator.Overlap.Packed
