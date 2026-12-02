module

public import Silmaril.Logic.Milawa.Level10.Premises.Defs

@[expose] public section

namespace Silmaril.Milawa.Level10

open ClauseRewrite
open Level1 (Appeal)

/-- Fast and slow plans carry the same first five source fields; the slow case
also carries the exact CCStep list. -/
structure PlanFields where
  original : List Term
  prime : List Term
  theoryName : String
  forced : List Formula
  deriving DecidableEq, Repr

inductive Plan where
  | fast (fields : PlanFields)
  | slow (fields : PlanFields) (steps : List Step)

def Plan.fields : Plan → PlanFields
  | .fast fields | .slow fields _ => fields

structure RuleAppeal where
  method : String := "RW.CREWRITE-CLAUSE-PLAN-COMPILER"
  conclusion : Formula
  children : List Appeal
  worldIndex : Nat
  plan : Plan

def assumptionsDisabled (world : World) : Bool :=
  !(world.assmPrimaryp || world.assmSecondaryp || world.assmDirectp || world.assmNegativep)

/-- The source plan compiler takes the optional residual before the declared
ordered forced formulas. -/
def orderedPremises (prime : List Term) (forced : List Formula) : List Formula :=
  (PlanPremises.mk (clause prime) forced).formulas

def Plan.recordMatches (plan : Plan) (record : List Step) : Bool :=
  match plan with
  | .fast _ => true
  | .slow _ stored => stored == record

end Silmaril.Milawa.Level10
