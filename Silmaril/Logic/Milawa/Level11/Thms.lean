module

public import Silmaril.Logic.Milawa.Level11.Defs
public import Silmaril.Logic.Milawa.Level1.Thms
public import Silmaril.Logic.Milawa.Level11.Cleanup.Thms
public import Silmaril.Logic.Milawa.Level11.Use.Thms
import Silmaril.Proofs.Logic.Milawa.Level11

public section

namespace Silmaril.Milawa.Level11

theorem replace_undo (term expr : Term) (name : String)
    (fresh : occursFree name term = false) :
    (replaceTerm expr (.var name) term).substitute [(name, expr)] = term :=
  Proofs.replace_undo term expr name fresh

/-- The source generalization builder reverses a fresh replacement by
instantiation in the same context. -/
theorem generalizeClause_derives {ctx : Context} {head expr : Term} {tail : Clause} {name : String}
    (fresh : (head :: tail).any (occursFree name) = false)
    (validName : variableName name = true) (validExpr : expr.syntaxOk = true)
    (wellFormed : (Level1.disjoin (literal head) (tail.map literal)).wellFormed ctx.hasArity = true)
    (proof : Level1.Derives ctx
      (Level1.disjoin (literal (replaceTerm expr (.var name) head))
        ((tail.map (replaceTerm expr (.var name))).map literal))) :
    Level1.Derives ctx (Level1.disjoin (literal head) (tail.map literal)) :=
  Proofs.generalizeClause_derives fresh validName validExpr wellFormed proof

theorem generalizeFirst_guard_iff {ctx : Context} {expr : Term} {name : String} {old new : Goals} :
    Tactic.sourceStepOk ctx (.generalizeFirst expr name) old new = true ↔
      ∃ first rest, old = first :: rest ∧ termAt ctx expr = true ∧ variableName name = true ∧
        first.any (occursFree name) = false ∧
        first.map (replaceTerm expr (.var name)) ≠ first ∧
        new = first.map (replaceTerm expr (.var name)) :: rest :=
  Proofs.generalizeFirst_guard_iff

theorem generalizeAll_guard_iff {ctx : Context} {expr : Term} {name : String} {old new : Goals} :
    Tactic.sourceStepOk ctx (.generalizeAll expr name) old new = true ↔
      old ≠ [] ∧ termAt ctx expr = true ∧ variableName name = true ∧
        old.any (fun clause => clause.any (occursFree name)) = false ∧
        new = old.map (List.map (replaceTerm expr (.var name))) :=
  Proofs.generalizeAll_guard_iff

theorem worldStep_guard_iff {ctx : Context} {step : WorldStep} {old new : Goals} :
    Tactic.sourceStepOk ctx (.world step) old new = true ↔ step.ExtrasOk ∧ new = old :=
  Proofs.worldStep_guard_iff

/-- The runtime head instantiation is checked and retains the exact tail appeals. -/
theorem generalizeFirst_complete {ctx : Context} {expr : Term} {name : String} {old new : Goals}
    (oldOk : goalsOk ctx old = true)
    (guard : Tactic.sourceStepOk ctx (.generalizeFirst expr name) old new = true)
    (input : GoalVector ctx new) :
    ∃ output : GoalVector ctx old,
      (∃ first rest, input.proofs = first :: rest ∧
        output.proofs = instantiate expr name first :: rest) ∧
      output.proofs.drop 1 = input.proofs.drop 1 :=
  Proofs.generalizeFirst_complete oldOk guard input

theorem generalizeAll_complete {ctx : Context} {expr : Term} {name : String} {old new : Goals}
    (oldOk : goalsOk ctx old = true)
    (guard : Tactic.sourceStepOk ctx (.generalizeAll expr name) old new = true)
    (input : GoalVector ctx new) :
    ∃ output : GoalVector ctx old,
      output.proofs = input.proofs.map (instantiate expr name) :=
  Proofs.generalizeAll_complete oldOk guard input

/-- All six source world methods return the original vector verbatim. -/
theorem worldStep_complete {ctx : Context} {step : WorldStep} {old new : Goals}
    (guard : Tactic.sourceStepOk ctx (.world step) old new = true)
    (input : GoalVector ctx new) :
    ∃ output : GoalVector ctx old, output.proofs = input.proofs := by
  obtain ⟨_, rfl⟩ := worldStep_guard_iff.mp guard
  exact ⟨input, rfl⟩

theorem sourceAccepts_iff {ctx : Context} {method : String} {skeleton : Skeleton}
    {claim : Formula} {children : List Formula} {worlds : List World} :
    sourceAccepts ctx method skeleton claim children worlds = true ↔
      method = "TACTIC.COMPILE-SKELETON" ∧ skeleton.sourceOk ctx worlds = true ∧
        (∃ goals, goalFormulas skeleton.originalGoals = some goals ∧ claim ∈ goals) ∧
        goalFormulas skeleton.goals = some children := by
  cases goals : goalFormulas skeleton.originalGoals <;>
    simp [sourceAccepts, goals, and_assoc]

theorem compileCore_checked {ctx : Context} {env : Option (CompilerEnvironment ctx)}
    {input : Input} {proof : Level1.Appeal}
    (compiled : compileCore ctx env input = some proof) :
    input.sourceOk ctx = true ∧ Level1.level.Accepts ctx proof input.claim :=
  Proofs.compileCore_checked compiled

theorem compile_checked {ctx : Context} {input : Input} {proof : Level1.Appeal}
    (compiled : compile ctx input = some proof) :
    input.sourceOk ctx = true ∧ Level1.level.Accepts ctx proof input.claim :=
  Proofs.compile_checked compiled

def level_refines : level.Refines Level1.level :=
  Proofs.level_refines

theorem level_contract : level.Contract :=
  level_refines.contract Level1.level_contract

end Silmaril.Milawa.Level11
