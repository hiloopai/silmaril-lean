module

public import Silmaril.Logic.Milawa.Level11.Defs
public import Silmaril.Logic.Milawa.Level1.Thms
import Silmaril.Logic.Milawa.Level11.Goals.Partitions.Thms

public section

namespace Silmaril.Milawa.Level11.Proofs

mutual
  theorem replace_undo (term expr : Term) (name : String)
      (fresh : occursFree name term = false) :
      (replaceTerm expr (.var name) term).substitute [(name, expr)] = term := by
    by_cases same : term = expr
    · subst expr
      rw [replaceTerm.eq_def]
      simp [Term.substitute, List.lookup]
    · cases term with
      | var v =>
        have distinct : (v == name) = false := fresh
        simp [replaceTerm, Term.substitute, List.lookup, same, distinct]
      | quote value => simp [replaceTerm, Term.substitute, same]
      | call fn args =>
        simp only [replaceTerm, same, ite_false, Term.substitute]
        rw [replaceArgs_undo args expr name fresh]
      | lambda formals body actuals =>
        simp only [replaceTerm, same, ite_false, Term.substitute]
        rw [replaceArgs_undo actuals expr name fresh]

  theorem replaceArgs_undo (args : Arguments) (expr : Term) (name : String)
      (fresh : occursFreeInArgs name args = false) :
      (replaceArgs expr (.var name) args).substitute [(name, expr)] = args := by
    cases args with
    | nil => rfl
    | cons term tail =>
      simp only [occursFreeInArgs, Bool.or_eq_false_iff] at fresh
      simp only [replaceArgs, Arguments.substitute]
      rw [replace_undo term expr name fresh.1, replaceArgs_undo tail expr name fresh.2]
end

private theorem disjoin_restore (head : Term) (tail : Clause) (expr : Term) (name : String)
    (fresh : (head :: tail).any (occursFree name) = false) :
    (Level1.disjoin (literal (replaceTerm expr (.var name) head))
      ((tail.map (replaceTerm expr (.var name))).map literal)).substitute [(name, expr)] =
      Level1.disjoin (literal head) (tail.map literal) := by
  simp only [List.any_cons, Bool.or_eq_false_iff] at fresh
  have headRestored : (literal (replaceTerm expr (.var name) head)).substitute [(name, expr)] =
      literal head := by
    simp [literal, Formula.substitute, Term.substitute, replace_undo head expr name fresh.1]
  cases tail with
  | nil => exact headRestored
  | cons next rest =>
    simp only [List.map_cons, Level1.disjoin, Formula.substitute, headRestored]
    rw [disjoin_restore next rest expr name fresh.2]


theorem generalizeClause_derives {ctx : Context} {head expr : Term} {tail : Clause} {name : String}
    (fresh : (head :: tail).any (occursFree name) = false)
    (validName : variableName name = true) (validExpr : expr.syntaxOk = true)
    (wellFormed : (Level1.disjoin (literal head) (tail.map literal)).wellFormed ctx.hasArity = true)
    (proof : Level1.Derives ctx
      (Level1.disjoin (literal (replaceTerm expr (.var name) head))
        ((tail.map (replaceTerm expr (.var name))).map literal))) :
    Level1.Derives ctx (Level1.disjoin (literal head) (tail.map literal)) := by
  have syntaxOk := formulaSyntax_of_arity wellFormed
  let premise :=
    Level1.disjoin (literal (replaceTerm expr (.var name) head))
      ((tail.map (replaceTerm expr (.var name))).map literal)
  apply Level1.Derives.step (method := .instantiation)
    (extras := .substitution [(name, expr)]) (premises := [premise])
  · simp [-List.map_map, Level1.step, syntaxOk, wellFormed, substitutionOk, validName, validExpr,
      premise, disjoin_restore head tail expr name fresh]
  · intro f member
    simp only [List.mem_singleton] at member
    subst f
    exact proof

theorem generalizeFirst_guard_iff {ctx : Context} {expr : Term} {name : String} {old new : Goals} :
    Tactic.sourceStepOk ctx (.generalizeFirst expr name) old new = true ↔
      ∃ first rest, old = first :: rest ∧ termAt ctx expr = true ∧ variableName name = true ∧
        first.any (occursFree name) = false ∧
        first.map (replaceTerm expr (.var name)) ≠ first ∧
        new = first.map (replaceTerm expr (.var name)) :: rest := by
  cases old <;> simp [Tactic.sourceStepOk, and_assoc]

theorem generalizeAll_guard_iff {ctx : Context} {expr : Term} {name : String} {old new : Goals} :
    Tactic.sourceStepOk ctx (.generalizeAll expr name) old new = true ↔
      old ≠ [] ∧ termAt ctx expr = true ∧ variableName name = true ∧
        old.any (fun clause => clause.any (occursFree name)) = false ∧
        new = old.map (List.map (replaceTerm expr (.var name))) := by
  simp [Tactic.sourceStepOk, and_assoc]

theorem worldStep_guard_iff {ctx : Context} {step : WorldStep} {old new : Goals} :
    Tactic.sourceStepOk ctx (.world step) old new = true ↔ step.ExtrasOk ∧ new = old := by
  cases step <;>
    simp [Tactic.sourceStepOk, WorldStep.shapeOk, WorldStep.ExtrasOk, List.mem_append]
  intro _
  exact ⟨fun ⟨ha, hr⟩ n h => h.elim (ha n) (hr n),
    fun h => ⟨fun n m => h n (.inl m), fun n m => h n (.inr m)⟩⟩

private theorem instantiate_checked {ctx : Context} {expr : Term} {name : String}
    {old : Clause} {proof : Level1.Appeal} (validExpr : termAt ctx expr = true)
    (validName : variableName name = true) (oldOk : old ≠ [] ∧ old.all (termAt ctx) = true)
    (fresh : old.any (occursFree name) = false)
    (matching : clauseFormula (old.map (replaceTerm expr (.var name))) = some proof.claim)
    (checked : proof.checkTree ctx = true) :
    clauseFormula old = some (instantiate expr name proof).claim ∧
      (instantiate expr name proof).checkTree ctx = true := by
  cases old with
  | nil => exact False.elim (oldOk.1 rfl)
  | cons head tail =>
    let goal := Level1.disjoin (literal head) (tail.map literal)
    have goalAt := clauseFormula_arity oldOk.2 (f := goal) rfl
    have goalSyntax := formulaSyntax_of_arity goalAt
    have exactClaim : (instantiate expr name proof).claim = goal :=
      (congrArg (fun f => f.substitute [(name, expr)]) (Option.some.inj matching).symm).trans
        (disjoin_restore head tail expr name fresh)
    have exprSyntax : expr.syntaxOk = true := termSyntax_of_arity validExpr
    refine ⟨congrArg some exactClaim.symm, ?_⟩
    change Level1.step ctx .instantiation (instantiate expr name proof).claim [proof.claim]
       (.substitution [(name, expr)]) && (proof.checkTree ctx && true) = true
    rw [exactClaim]
    have same : proof.claim.substitute [(name, expr)] = goal := exactClaim
    simp [Level1.step, goalSyntax, goalAt, substitutionOk, validName, exprSyntax, same, checked]

private theorem unzip_cons {first : Clause} {rest : Goals} {children : List Level1.Appeal}
    (matching : matchesGoals (first :: rest) children = true) :
    ∃ head tail, children = head :: tail ∧ clauseFormula first = some head.claim ∧
      matchesGoals rest tail = true := by
  have combined : goalFormulas (first :: rest) = some (children.map Level1.Appeal.claim) :=
    beq_iff_eq.mp matching
  cases headFormula : clauseFormula first <;> cases tailFormulas : goalFormulas rest <;>
    simp [goalFormulas, List.mapM_cons, headFormula,
      show List.mapM clauseFormula rest = _ from tailFormulas] at combined
  cases children with
  | nil => simp at combined
  | cons head tail =>
    simp at combined
    exact ⟨head, tail, rfl, by simp [combined.1], beq_iff_eq.mpr (tailFormulas.trans
      (congrArg some combined.2))⟩

theorem generalizeFirst_complete {ctx : Context} {expr : Term} {name : String} {old new : Goals}
    (oldOk : goalsOk ctx old = true)
    (guard : Tactic.sourceStepOk ctx (.generalizeFirst expr name) old new = true)
    (input : GoalVector ctx new) :
    ∃ output : GoalVector ctx old,
      (∃ first rest, input.proofs = first :: rest ∧
        output.proofs = instantiate expr name first :: rest) ∧
      output.proofs.drop 1 = input.proofs.drop 1 := by
  obtain ⟨first, rest, rfl, exprOk, nameOk, fresh, _, rfl⟩ := generalizeFirst_guard_iff.mp guard
  obtain ⟨head, tail, children, matched, tailMatches⟩ := unzip_cons input.matchesGoals_eq
  have tree : Level1.Appeal.checkForest ctx (head :: tail) = true := children ▸ input.checked
  have checks := Bool.and_eq_true_iff.mp tree
  obtain ⟨claim, checked⟩ :=
    instantiate_checked exprOk nameOk (goalsOk_cons oldOk).1 fresh matched checks.1
  let output := (⟨tail, tailMatches, checks.2⟩ : GoalVector ctx rest).push claim
    (⟨instantiate expr name head, rfl, checked⟩ : CheckedAppeal ctx (instantiate expr name head).claim)
  exact ⟨output, ⟨head, tail, children, rfl⟩, by simp [children, output, GoalVector.push]⟩

private theorem instantiate_all {ctx : Context} {expr : Term} {name : String} {old : Goals}
    {input : List Level1.Appeal} (oldOk : goalsOk ctx old = true)
    (validExpr : termAt ctx expr = true) (validName : variableName name = true)
    (fresh : old.any (fun clause => clause.any (occursFree name)) = false)
    (matched : matchesGoals (old.map (List.map (replaceTerm expr (.var name)))) input = true)
    (checked : Level1.Appeal.checkForest ctx input = true) :
    matchesGoals old (input.map (instantiate expr name)) = true ∧
      Level1.Appeal.checkForest ctx (input.map (instantiate expr name)) = true := by
  induction old generalizing input with
  | nil =>
    cases input with
    | nil => exact ⟨rfl, rfl⟩
    | cons head tail => simp [matchesGoals, goalFormulas] at matched
  | cons first rest ih =>
    obtain ⟨head, tail, rfl, claim, tailMatches⟩ := unzip_cons matched
    have wf := goalsOk_cons oldOk
    have f := Bool.or_eq_false_iff.mp fresh
    have checks := Bool.and_eq_true_iff.mp checked
    obtain ⟨restored, tree⟩ := instantiate_checked validExpr validName wf.1 f.1 claim checks.1
    obtain ⟨tailOk, tailForest⟩ := ih wf.2 f.2 tailMatches checks.2
    exact ⟨join_matches (front := [first]) (left := [instantiate expr name head])
      (by simp [matchesGoals, goalFormulas, List.mapM_cons, restored]) tailOk,
      Bool.and_eq_true_iff.mpr ⟨tree, tailForest⟩⟩

theorem generalizeAll_complete {ctx : Context} {expr : Term} {name : String} {old new : Goals}
    (oldOk : goalsOk ctx old = true)
    (guard : Tactic.sourceStepOk ctx (.generalizeAll expr name) old new = true)
    (input : GoalVector ctx new) :
    ∃ output : GoalVector ctx old,
      output.proofs = input.proofs.map (instantiate expr name) := by
  obtain ⟨_, validExpr, validName, fresh, rfl⟩ := generalizeAll_guard_iff.mp guard
  have checks := instantiate_all oldOk validExpr validName fresh input.matchesGoals_eq input.checked
  exact ⟨⟨_, checks.1, checks.2⟩, rfl⟩

private theorem checkedForest_member {ctx : Context} {proof : Level1.Appeal}
    {proofs : List Level1.Appeal} (checked : Level1.Appeal.checkForest ctx proofs = true)
    (member : proof ∈ proofs) : proof.checkTree ctx = true := by
  induction proofs with
  | nil => cases member
  | cons head tail ih =>
    have checks := Bool.and_eq_true_iff.mp checked
    rcases List.mem_cons.mp member with eq | inTail
    · exact eq ▸ checks.1
    · exact ih checks.2 inTail

theorem compileCore_checked {ctx : Context} {env : Option (Induct.FormulaEnvironment ctx)}
    {input : Input} {proof : Level1.Appeal}
    (compiled : compileCore ctx env input = some proof) :
    input.sourceOk ctx = true ∧ Level1.level.Accepts ctx proof input.claim := by
  by_cases source : input.sourceOk ctx = true
  · refine ⟨source, Level1.accepts_iff.mpr ?_⟩
    cases history : input.skeleton.compileHistory ctx env input.children with
    | none => simp [compileCore, source, history] at compiled
    | some original =>
      by_cases checked : Level1.Appeal.checkForest ctx original = true
      · have selected : original.find? (fun p => p.claim == input.claim) = some proof := by
          simp [compileCore, source, history, checked] at compiled
          exact compiled.2
        have exactClaim := List.find?_some selected
        exact ⟨checkedForest_member checked (List.mem_of_find?_eq_some selected), beq_iff_eq.mp exactClaim⟩
      · simp [compileCore, source, history, checked] at compiled
  · simp [compileCore, source] at compiled

theorem compile_checked {ctx : Context} {input : Input} {proof : Level1.Appeal}
    (compiled : compile ctx input = some proof) :
    input.sourceOk ctx = true ∧ Level1.level.Accepts ctx proof input.claim :=
  compileCore_checked compiled

def level_refines : level.Refines Level1.level where
  reduce := compile
  preserves := by
    intro ctx input conclusion accepts
    change (compile ctx input).map (fun _ => input.claim) = some conclusion at accepts
    cases compiled : compile ctx input with
    | none => simp [compiled] at accepts
    | some proof =>
      simp only [compiled, Option.map_some, Option.some.injEq] at accepts
      subst conclusion
      exact ⟨proof, rfl, (compile_checked compiled).2⟩

end Silmaril.Milawa.Level11.Proofs
