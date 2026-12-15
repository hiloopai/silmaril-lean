module

public import Silmaril.SSA.MLIRSSA.Defs

public section

namespace Silmaril.Proofs.MLIRSSA

open Silmaril.MLIRSSA MLIR.Institution

variable {S : Signature false} {n : Nat} {Γ : Fin n → S.Ty} {s : S.Ty}

theorem reify (t : Term S Γ s) : t.denote (termModel S Γ) Term.var = t := by
  induction t with
  | var => rfl
  | app op args bodies i ih _ =>
    simp only [Term.denote, termModel]
    congr 1
    · exact funext ih
    · exact funext fun r => Fin.elim0 r

end Silmaril.Proofs.MLIRSSA
