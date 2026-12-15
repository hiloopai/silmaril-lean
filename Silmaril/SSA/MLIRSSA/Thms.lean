module

public import Silmaril.SSA.MLIRSSA.Defs
import Silmaril.Proofs.SSA.MLIRSSA.Separation

public section

namespace Silmaril.MLIRSSA

open MLIR.Institution

variable {S : Signature false} {n : Nat} {Γ : Fin n → S.Ty} {s : S.Ty}

/-- Evaluation on the generators of the free model recovers the original term. -/
theorem reify (t : Term S Γ s) : t.denote (termModel S Γ) Term.var = t :=
  Proofs.MLIRSSA.reify t

/-- Validity over *all* pure regionless models separates blocks literally. -/
theorem valid_iff (e : Equation S) : (∀ M, e.Holds M) ↔ e.lhs = e.rhs := by
  refine ⟨fun h => funext fun i => ?_, fun h M env i => by rw [h]⟩
  exact (reify _).symm.trans ((h (termModel S e.context) Term.var i).trans (reify _))

end Silmaril.MLIRSSA
