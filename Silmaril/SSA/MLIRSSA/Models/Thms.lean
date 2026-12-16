module

public import Silmaril.SSA.MLIRSSA.Models.Defs
import Silmaril.Proofs.SSA.MLIRSSA.Models.Inverse

@[expose] public section

namespace Silmaril.MLIRSSA.BinaryModel

open MLIR.Institution CategoryTheory

variable {S T : Signature false}

@[simp] theorem indexed_ofIndexed (M : Model S) : (ofIndexed M).indexed = M :=
  Proofs.MLIRSSA.indexed_ofIndexed M

@[simp] theorem ofIndexed_indexed (M : BinaryModel S) : ofIndexed M.indexed = M :=
  Proofs.MLIRSSA.ofIndexed_indexed M

/-- Reindexing may identify sorts and symbols. It preserves the full ordered profile. -/
theorem indexed_reduct (f : S ⟶ T) (M : BinaryModel T) :
    (M.reduct f).indexed = M.indexed.reduct f := rfl

theorem ofIndexed_reduct (f : S ⟶ T) (M : Model T) :
    ofIndexed (M.reduct f) = (ofIndexed M).reduct f := rfl

/-- An isomorphism of the entire discrete model categories. -/
def iso (S : Signature false) :
    Cat.of (Discrete (BinaryModel S)) ≅ Cat.of (Discrete (Model S)) where
  hom := ⟨Discrete.functor (fun M => Discrete.mk M.indexed)⟩
  inv := ⟨Discrete.functor (fun M => Discrete.mk (ofIndexed M))⟩
  hom_inv_id := Cat.Hom.ext (Functor.ext (fun M => congrArg Discrete.mk (ofIndexed_indexed M.as)))
  inv_hom_id := Cat.Hom.ext (Functor.ext (fun M => congrArg Discrete.mk (indexed_ofIndexed M.as)))

end Silmaril.MLIRSSA.BinaryModel
