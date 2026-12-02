module

public import Silmaril.Logic.Milawa.Level10.Defs

public section

namespace Silmaril.Milawa.Level10

universe u v

variable {Formula : Type u}

theorem matchesAppeal_iff [DecidableEq Formula] (plan : ClausePlan Formula)
    (conclusion : Formula) (children : List Formula) :
    plan.matchesAppeal conclusion children = true ↔
      conclusion = plan.original ∧ children = plan.premises.ordered := by
  simp [ClausePlan.matchesAppeal]

theorem matchesSlowMetadata_iff [DecidableEq Formula] (residual clausePrime : Option Formula)
    (storedForced collectedForced : List Formula) :
    matchesSlowMetadata residual clausePrime storedForced collectedForced = true ↔
      residual = clausePrime ∧ storedForced = keepLast collectedForced := by
  simp [matchesSlowMetadata]

theorem failWitness_cons {Proof : Formula → Type v} (original : Formula) (proof : Proof original) :
    failWitness original (.cons proof .nil) = proof := rfl

end Silmaril.Milawa.Level10
