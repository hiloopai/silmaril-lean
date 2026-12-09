module

public import Silmaril.Logic.Milawa.Level10.Premises.Defs
import Silmaril.Proofs.Logic.Milawa.Level10.Premises

public section

namespace Silmaril.Milawa.Level10

open Level1 (Appeal)

theorem keepLast_mem {f : Formula} {goals : List Formula} : f ∈ keepLast goals ↔ f ∈ goals :=
  PremiseProofs.keepLast_mem

theorem restoreForced_ok {occurrences : List Formula} {forced : List Appeal}
    (claims : forced.map Appeal.claim = keepLast occurrences) :
    ∃ restored, restoreForced occurrences forced = some restored ∧
      restored.map Appeal.claim = occurrences :=
  PremiseProofs.restoreForced_ok claims

theorem PlanPremises.bind_spec {premises : PlanPremises} {children : List Appeal} {proofs : PlanProofs}
    (bound : premises.bind children = some proofs) :
    proofs.residual.map Appeal.claim = premises.residual ∧
    proofs.forced.map Appeal.claim = premises.forced ∧
    children = proofs.residual.toList ++ proofs.forced :=
  PremiseProofs.bind_spec bound

theorem PlanPremises.bind_exact (premises : PlanPremises) (children : List Appeal) :
    (premises.bind children).isSome = true ↔ children.map Appeal.claim = premises.formulas :=
  PremiseProofs.bind_exact premises children

theorem lowerAtomicForcedList_spec {ctx : Context} {goals : List Formula}
    {children witnesses : List Appeal}
    (lowered : lowerAtomicForcedList ctx goals children = some witnesses) :
    goals.mapM (fun goal => atomicForcedClause goal >>= ClauseRewrite.clause) =
      some (children.map Appeal.claim) ∧
    witnesses.map Appeal.claim = goals ∧ Appeal.checkForest ctx witnesses = true :=
  PremiseProofs.lowerAtomicForcedList_spec lowered

end Silmaril.Milawa.Level10
