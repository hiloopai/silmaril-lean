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

theorem sourceAccepts_iff {ctx : Context} {method : String} {skeleton : Skeleton}
    {claim : Formula} {children : List Formula} :
    sourceAccepts ctx method skeleton claim children = true ↔
      method = "TACTIC.COMPILE-SKELETON" ∧ skeleton.sourceOk ctx = true ∧
        (∃ goals, goalFormulas skeleton.originalGoals = some goals ∧ claim ∈ goals) ∧
        goalFormulas skeleton.goals = some children := by
  cases goals : goalFormulas skeleton.originalGoals <;>
    simp [sourceAccepts, goals, and_assoc]

theorem compileCore_checked {ctx : Context} {env : Option (Induct.FormulaEnvironment ctx)}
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
