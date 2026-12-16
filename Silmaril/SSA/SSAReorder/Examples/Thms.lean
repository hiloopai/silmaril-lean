module

public import Silmaril.SSA.SSAReorder.Examples.Defs
import Silmaril.Proofs.SSA.SSAReorder.Examples.Chain

/-! Typed chain and a change of binder. -/

public section

namespace SSA.Ord.ReorderExamples

variable {S : Sig}

/-- The two parent functions disagree even after exchanging the labels. -/
theorem different_trees (A : S.Ty) :
    (nested A).iface.N ≠ (siblings A).iface.N ∧
      (nested A).par ≠ mapPar swap swap (siblings A).par :=
  Proofs.different_trees A

/-- Construct a reordering in which the block labels have exchanged positions. -/
theorem chain_reorders (A : S.Ty) :
    ∃ w : (nested A).blocks.Reorder (siblings A).blocks, w.f = swap ∧ w.g = swap :=
  Proofs.chain_reorders A

theorem chain_eqv (A : S.Ty) : Rgn.Eqv (nested A).rgn (siblings A).rgn :=
  Proofs.chain_eqv A

/-- Changing the binder read by b precludes every typed reordering. -/
theorem changed_no_reorder (A : S.Ty) :
    ¬ Nonempty ((nested A).blocks.Reorder (changed A).blocks) :=
  Proofs.changed_no_reorder A

end SSA.Ord.ReorderExamples
