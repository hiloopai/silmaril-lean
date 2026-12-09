module

public import Silmaril.Logic.Milawa.Level9.Wrapper.Defs
public import Silmaril.Logic.Milawa.Level10.Fail.Defs

/-! The typed ACL2 8.7 Level 10 envelope and one-step dispatcher. -/

@[expose] public section

namespace Silmaril.Milawa.Level10.Wrapper

open Silmaril.Milawa.ClauseRules

namespace Source

/-- The plan compiler's registered obligations are already in Level 9. -/
abbrev axiomGates : List Formula := Level9.Wrapper.Source.axiomGates
abbrev theoremGates : List Formula := Level9.Wrapper.Source.theoremGates

end Source

abbrev SourceContext := Level9.Wrapper.SourceContext
abbrev checkContext := Level9.Wrapper.checkContext
abbrev staticChecks := Level9.Wrapper.staticChecks

universe u v w p

abbrev CoreChecks (Core : Type u) := Level9.Wrapper.CoreChecks Core
abbrev Appeal (Core : Type u) := Level9.Wrapper.Appeal Core

def proofp {Core : Type u} (checks : CoreChecks Core) (ctx : Context) (input : Appeal Core) : Bool :=
  Level9.Wrapper.proofpWithMethod "LEVEL10.PROOFP" checks ctx input

abbrev SourceGuard {Core : Type u} :=
  @Level9.Wrapper.SourceGuardWithMethod Core "LEVEL10.PROOFP"

/-- The source tuple contains the world index and the plan. The plan type
and its shape and recomputation checks come from the local implementation. -/
structure PlanExtras (Plan : Type p) where
  worldIndex : Nat
  plan : Plan

abbrev LocalGuard (Plan : Type p) := Level9.Wrapper.WorldGuard (PlanExtras Plan)

def localMethod : Level1.Method := .unsupported "RW.CREWRITE-CLAUSE-PLAN-COMPILER"

inductive StepExtras (Trace : Type v) (Ccsteps : Type w) (Plan : Type p) where
  | inherited (value : Level9.Wrapper.StepExtras Trace Ccsteps)
  | crewrite (value : PlanExtras Plan)
  | crewriteFail (value : PlanExtras Fail.Plan)
  | malformed

def step {Trace : Type v} {Ccsteps : Type w} {Plan : Type p}
    (level8 : Level8.Wrapper.LocalChecks Trace Ccsteps)
    (level9 : Level9.Wrapper.LocalGuard) (localCheck : LocalGuard Plan)
    (ctx : Context) (worlds : List World) (defs : List Definition) (method : Level1.Method)
    (claim : Formula) (children : List Formula) (extras : StepExtras Trace Ccsteps Plan) : Bool :=
  if method = localMethod then
    match extras with
    | .crewrite value => localCheck worlds ctx claim children value
    | .crewriteFail value => Fail.claimsGuard ctx worlds value.worldIndex value.plan claim children
    | _ => false
  else
    match extras with
    | .inherited value => Level9.Wrapper.step level8 level9 ctx worlds defs method claim
        children value
    | _ => false

end Silmaril.Milawa.Level10.Wrapper
