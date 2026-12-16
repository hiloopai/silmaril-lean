module

public import Silmaril.SSA.MLIRSSA.Models.Defs

public section

namespace Silmaril.Proofs.MLIRSSA

open Silmaril.MLIRSSA Silmaril.MLIRSSA.BinaryModel MLIR.Institution
open SSA.IndexedProducts

variable {S : Signature false}

theorem indexed_ofIndexed (M : Model S) : (ofIndexed M).indexed = M := by
  cases M with
  | mk c op =>
    unfold indexed ofIndexed
    congr 1
    funext a p o x r
    simp only [Function.comp_def, Equiv.symm_apply_apply]
    congr 1
    exact funext fun i => Fin.elim0 i

theorem ofIndexed_indexed (M : BinaryModel S) : ofIndexed M.indexed = M := by
  cases M with
  | mk c op =>
    unfold indexed ofIndexed
    congr 1
    funext o x
    cases o
    simp only [Function.comp_def, Equiv.apply_symm_apply]

end Silmaril.Proofs.MLIRSSA
