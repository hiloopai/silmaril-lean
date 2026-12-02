module

public import Silmaril.Logic.Milawa.Level11.Bridges.Use
public import Silmaril.Logic.Milawa.Level11.Goals.Thms

@[expose] public section

namespace Silmaril.Milawa.Level11

def useLiteral (claim : Formula) : Term := unary "NOT" (compileFormula claim)

def useGoals (claim : Formula) : Goals → Option Goals
  | [] => none
  | first :: tail => some ((useLiteral claim :: first) :: tail)

/-- The typed source guard and environment check. The appeal in extras is
checked by the base proof checker, as in `tactic.use-env-okp`. -/
def useSourceOk (ctx : Context) (extra : Level1.Appeal) (old new : Goals) : Bool :=
  useGoals extra.claim old == some new && extra.checkTree ctx

def useBackward {ctx : Context} (env : Bridge.UseEnv ctx)
    {f : Formula} (extra : CheckedAppeal ctx f) (head : Term) (tail : Clause) (rest : Goals)
    (input : GoalVector ctx ((useLiteral f :: head :: tail) :: rest)) :
    GoalVector ctx ((head :: tail) :: rest) :=
  let goal := Level1.disjoin (literal head) (tail.map literal)
  let current := input.pop (f := .por (literal (useLiteral f)) goal) rfl
  let goalArity := (Bool.and_eq_true_iff.mp current.1.arity).2
  let proof := Bridge.dischargeUse (f := ⟨f, extra.arity⟩) (goal := ⟨goal, goalArity⟩)
    env extra current.1
  current.2.push rfl proof

def compileUse (ctx : Context) (extra : Level1.Appeal) (old : Goals)
    (proofs : List Level1.Appeal) : Option (List Level1.Appeal) := do
  if env : Bridge.useEnvOk ctx = true then
    match old with
    | (head :: tail) :: rest =>
      let valid ← CheckedAppeal.ofCheck ctx extra
      let current ← GoalVector.check ctx ((useLiteral extra.claim :: head :: tail) :: rest) proofs
      return (useBackward (Bridge.useEnv_of_ok env) valid head tail rest current).proofs
    | _ => none
  else none

end Silmaril.Milawa.Level11
