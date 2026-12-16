module

public import Silmaril.SSA.SSAReorder.Examples.Defs
import Silmaril.Proofs.SSA.SSAReorder.Examples.Chain

/-! Krishnaswami’s chain, a typed variant and a change of binder. -/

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

/-- The binder change still preserves inherited equality by pure let beta.
Thus `Eqv` does not imply a reordering. -/
theorem changed_eqv (A : S.Ty) : Rgn.Eqv (nested A).rgn (changed A).rgn :=
  Proofs.changed_eqv A

open Example

/-- The `ten`/`add` chain from §3.6 with `b` nested or beside `a`. -/
theorem ten_reorders :
    ∃ w : tenNested.blocks.Reorder tenSiblings.blocks, w.f = swap ∧ w.g = swap :=
  Proofs.ten_reorders

theorem ten_different_trees : tenNested.par ≠ mapPar swap swap tenSiblings.par :=
  Proofs.ten_different_trees

theorem ten_eqv : Rgn.Eqv tenNested.rgn tenSiblings.rgn :=
  Proofs.ten_eqv

end SSA.Ord.ReorderExamples
