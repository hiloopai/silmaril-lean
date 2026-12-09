module

public import Silmaril.Logic.Milawa.Level11.Distribute.Compiler.Defs
import Silmaril.Proofs.Logic.Milawa.Level11.Distribute

public section

namespace Silmaril.Milawa.Level11.Distribute

theorem candidate_iff {kind : Kind} {literal : Term} {extra : Fertilize.Extras} :
    candidate kind literal = some extra ↔ Candidate kind literal extra :=
  Proofs.candidate_iff

theorem first_iff {kind : Kind} {clause : Clause} {extra : Fertilize.Extras} :
    firstOfKind kind clause = some extra ↔ First kind clause extra :=
  Proofs.first_iff

theorem select_iff {clause : Clause} {extra : Fertilize.Extras} :
    select clause = some extra ↔ Selection clause extra :=
  Proofs.select_iff

theorem advance_iff {old current : GoalSpines} :
    advance old = some current ↔ old ≠ [] ∧ old ≠ distribute old ∧ current = distribute old :=
  Proofs.advance_iff

theorem sourceOk_iff {method : String} {extras : Object} {old current : GoalSpines} :
    sourceOk method extras old current = true ↔ SourceGuard method extras old current :=
  Proofs.sourceOk_iff

theorem builderOk_iff {ctx : Context} : builderOk ctx = true ↔ Environment ctx :=
  Proofs.builderOk_iff

@[simp] theorem terms_ofGoals (goals : Goals) : terms (ofGoals goals) = goals := by
  simp [terms, ofGoals, List.map_map, Function.comp_def]

theorem terms_distribute (old : GoalSpines) : terms (distribute old) = distributeGoals (terms old) :=
  Proofs.terms_distribute old

theorem compileClauseWith_unchanged {ctx : Context} {env : Environment ctx} {old : Clause}
    {child : Level1.Appeal} (unselected : select old = none) :
    compileClauseWith ctx env old child = some child := by
  simp [compileClauseWith, unselected]

/-- Every output position comes from compiling the clause and child at that position. -/
theorem compileClausesWith_position {ctx : Context} {env : Environment ctx} {old : Goals}
    {children prior : List Level1.Appeal} {index : Nat} {clause : Clause} {child : Level1.Appeal}
    (compiled : compileClausesWith ctx env old children = some prior)
    (goalAt : old[index]? = some clause) (childAt : children[index]? = some child) :
    ∃ appeal, prior[index]? = some appeal ∧ compileClauseWith ctx env clause child = some appeal :=
  Proofs.compileClausesWith_position compiled goalAt childAt

/-- Exact local acceptance and the pinned ambient facts suffice for checked
backward compilation of the entire original vector in the same context. -/
theorem compileStepWith_complete {ctx : Context} {method : String} {extras : Object}
    {old current : GoalSpines} (env : Environment ctx) (guard : sourceOk method extras old current = true)
    (oldOk : goalsOk ctx (terms old) = true) (currentOk : goalsOk ctx (terms current) = true)
    (input : GoalVector ctx (terms current)) :
    ∃ output : GoalVector ctx (terms old),
      compileStepWith ctx env method extras old current input = some output :=
  Proofs.compileStepWith_complete env guard oldOk currentOk input

theorem compileStep_complete {ctx : Context} {method : String} {extras : Object}
    {old current : GoalSpines} {children : List Level1.Appeal} (builder : builderOk ctx = true)
    (guard : sourceOk method extras old current = true)
    (oldOk : goalsOk ctx (terms old) = true) (currentOk : goalsOk ctx (terms current) = true)
    (matched : matchesGoals (terms current) children = true)
    (checked : Level1.Appeal.checkForest ctx children = true) :
    ∃ output : GoalVector ctx (terms old), compileStep ctx method extras old current children = some output :=
  Proofs.compileStep_complete builder guard oldOk currentOk matched checked

end Silmaril.Milawa.Level11.Distribute
