module

public import Silmaril.Logic.Milawa.RulePremises.Defs

@[expose] public section

namespace Silmaril.Milawa.Level10

universe u v

variable {Formula : Type u}

/-- Formula projection of a `RW.CREWRITE-CLAUSE-PLAN-COMPILER` plan.
Fast and slow successful plans have the same appeal protocol. The world
lookup and the evaluation of a fast plan or recomputation of a slow plan
validate their payloads before a derivation is attempted. -/
inductive ClausePlan (Formula : Type u) where
  | fail (original : Formula)
  | rewrite (original : Formula) (residual : Option Formula) (forced : List Formula)

def ClausePlan.original : ClausePlan Formula → Formula
  | .fail original | .rewrite original _ _ => original

def ClausePlan.premises : ClausePlan Formula → RulePremises Formula
  | .fail original => ⟨some original, []⟩
  | .rewrite _ residual forced => ⟨residual, forced⟩

def ClausePlan.matchesAppeal [DecidableEq Formula] (plan : ClausePlan Formula)
    (conclusion : Formula) (children : List Formula) : Bool :=
  decide (conclusion = plan.original ∧ children = plan.premises.ordered)

/-- A slow plan stores the first ccstep's projected clause prime and the
last-occurrence deduplication of the ccstep list's forced goals. -/
def matchesSlowMetadata [DecidableEq Formula] (residual clausePrime : Option Formula)
    (storedForced collectedForced : List Formula) : Bool :=
  decide (residual = clausePrime ∧ storedForced = keepLast collectedForced)

/-- The low builder's FAIL branch returns its one incoming proof. -/
def failWitness {Proof : Formula → Type v} (original : Formula) :
    ProofList Proof ((ClausePlan.fail original).premises.ordered) → Proof original
  | .cons proof .nil => proof

end Silmaril.Milawa.Level10
