module

public import Silmaril.Logic.Milawa.Level11.Distribute.Compiler.Defs
import Silmaril.Logic.Milawa.Level11.Goals.Partitions.Thms

public section

namespace Silmaril.Milawa.Level11.Distribute.Proofs

open Level1 (Appeal)

private theorem substitution_iff {name : String} {expr : Term} {extra : Fertilize.Extras} :
    substitution name expr = some extra ↔
      extra = ⟨.var name, expr⟩ ∧ variableName name = true ∧ occursFree name expr = false := by
  simp [substitution, Bool.and_eq_true]
  exact ⟨fun ⟨conditions, eq⟩ => ⟨eq.symm, conditions⟩,
    fun ⟨eq, conditions⟩ => ⟨conditions, eq.symm⟩⟩

theorem candidate_iff {kind : Kind} {literal : Term} {extra : Fertilize.Extras} :
    candidate kind literal = some extra ↔ Candidate kind literal extra := by
  constructor
  · intro found
    unfold candidate at found
    split at found <;> try contradiction
    all_goals
      obtain ⟨rfl, valid, free⟩ := substitution_iff.mp found
      exact ⟨_, _, rfl, rfl, valid, free⟩
  · rintro ⟨name, expr, rfl, rfl, valid, free⟩
    cases kind <;> exact substitution_iff.mpr ⟨rfl, valid, free⟩

theorem first_iff {kind : Kind} {clause : Clause} {extra : Fertilize.Extras} :
    firstOfKind kind clause = some extra ↔ First kind clause extra := by
  simp [firstOfKind, First, List.findSome?_eq_some_iff, candidate_iff]

theorem select_iff {clause : Clause} {extra : Fertilize.Extras} :
    select clause = some extra ↔ Selection clause extra := by
  cases h : firstOfKind .type1 clause with
  | none =>
    have allNone : ∀ t ∈ clause, candidate .type1 t = none := List.findSome?_eq_none_iff.mp h
    simp [select, h, Selection, ← first_iff]
    exact fun _ => allNone
  | some chosen =>
    have notAll : ¬∀ t ∈ clause, candidate .type1 t = none := by
      intro blocked
      have impossible := List.findSome?_eq_none_iff.mpr blocked
      rw [← firstOfKind, h] at impossible
      contradiction
    simp [select, h, Selection, ← first_iff, notAll]

theorem advance_iff {old current : GoalSpines} :
    advance old = some current ↔ old ≠ [] ∧ old ≠ distribute old ∧ current = distribute old := by
  cases old with
  | nil => simp [advance]
  | cons clause rest =>
    change (if clause :: rest == distribute (clause :: rest) then none
      else some (distribute (clause :: rest))) = some current ↔ _
    split
    · rename_i same
      exact ⟨fun h => by contradiction, fun h => False.elim (h.2.1 (beq_iff_eq.mp same))⟩
    · rename_i changed
      exact ⟨fun h => ⟨by simp, fun eq => changed (beq_iff_eq.mpr eq), (Option.some.inj h).symm⟩,
        fun h => congrArg some h.2.2.symm⟩

theorem sourceOk_iff {method : String} {extras : Object} {old current : GoalSpines} :
    sourceOk method extras old current = true ↔ SourceGuard method extras old current := by
  simp [sourceOk, SourceGuard, Bool.and_eq_true, and_assoc]

theorem builderOk_iff {ctx : Context} : builderOk ctx = true ↔ Environment ctx := by
  simp only [Fertilize.builderOk, Bool.and_eq_true, Fertilize.sourceObligations_iff]
  exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩⟩

theorem terms_distribute (old : GoalSpines) : terms (distribute old) = distributeGoals (terms old) := by
  have clauseEq (clause : ClauseSpine) :
      (distributeSpine clause).terms = distributeClause clause.terms := by
    cases h : select clause.terms <;> simp [distributeSpine, distributeClause, h]
  simp [terms, distribute, distributeGoals, List.map_map, Function.comp_def, clauseEq]

private theorem selected_literal {clause : Clause} {extra : Fertilize.Extras}
    (selected : select clause = some extra) :
    Fertilize.negativeEquality extra.target extra.replacement ∈ clause ∨
      Fertilize.negativeEquality extra.replacement extra.target ∈ clause := by
  rcases select_iff.mp selected with first | ⟨_, first⟩
  · obtain ⟨before, literal, after, rfl, ⟨_, _, _, rfl, _, _⟩, _⟩ := first
    exact .inl (by simp [Kind.literal])
  · obtain ⟨before, literal, after, rfl, ⟨_, _, _, rfl, _, _⟩, _⟩ := first
    exact .inr (by simp [Kind.literal])

variable {ctx : Context}

theorem compileClausesWith_position {env : Environment ctx} {old : Goals}
    {children prior : List Appeal} {index : Nat} {clause : Clause} {child : Appeal}
    (compiled : compileClausesWith ctx env old children = some prior)
    (goalAt : old[index]? = some clause) (childAt : children[index]? = some child) :
    ∃ appeal, prior[index]? = some appeal ∧ compileClauseWith ctx env clause child = some appeal := by
  induction old generalizing children prior index with
  | nil => simp at goalAt
  | cons head tail ih =>
    cases children with
    | nil => contradiction
    | cons first rest =>
      obtain ⟨firstOut, firstBuilt, tailResult⟩ := Option.bind_eq_some_iff.mp compiled
      obtain ⟨tailOut, tailBuilt, assembled⟩ := Option.bind_eq_some_iff.mp tailResult
      have outputEq : firstOut :: tailOut = prior := Option.some.inj assembled
      subst prior
      cases index with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at goalAt childAt
        subst clause child
        exact ⟨firstOut, rfl, firstBuilt⟩
      | succ _ =>
        simp only [List.getElem?_cons_succ] at goalAt childAt ⊢
        exact ih tailBuilt goalAt childAt

private theorem equality_terms (env : Environment ctx) {a b : Term}
    (wf : termAt ctx (Fertilize.negativeEquality a b) = true) :
    termAt ctx a = true ∧ termAt ctx b = true := by
  simpa [Fertilize.negativeEquality, unary, termAt, Term.wellFormed, Arguments.wellFormed,
    Arguments.length, functionName, env.equalArity, env.notArity] using wf

private theorem compileClause_complete (env : Environment ctx) (old : Clause) (child : Appeal)
    (oldOk : goalsOk ctx [old] = true) (currentOk : goalsOk ctx [distributeClause old] = true)
    (matched : matchesGoals [distributeClause old] [child] = true)
    (checked : Appeal.checkForest ctx [child] = true) :
    ∃ prior, compileClauseWith ctx env old child = some prior ∧
      matchesGoals [old] [prior] = true ∧ Appeal.checkForest ctx [prior] = true := by
  cases chosen : select old with
  | none =>
    exact ⟨child, by simp [compileClauseWith, chosen],
      by simpa [distributeClause, chosen] using matched, checked⟩
  | some extra =>
    have hmem := selected_literal chosen
    have checkedTerms : old.all (termAt ctx) = true :=
      (Bool.and_eq_true_iff.mp (show (!old.isEmpty && old.all (termAt ctx)) = true from
        by simpa [goalsOk] using oldOk)).2
    have termsOk : termAt ctx extra.target = true ∧ termAt ctx extra.replacement = true := by
      rcases hmem with h | h
      · exact equality_terms env (List.all_eq_true.mp checkedTerms _ h)
      · exact (equality_terms env (List.all_eq_true.mp checkedTerms _ h)).symm
    have targetSyntax : extra.target.syntaxOk = true := termSyntax_of_arity termsOk.1
    have replacementSyntax : extra.replacement.syntaxOk = true := termSyntax_of_arity termsOk.2
    have currentEq : distributeClause old = replaceClause extra old := by simp [distributeClause, chosen]
    rw [currentEq] at currentOk matched
    have newTerms : goalsOk ctx [old.map (replaceTerm extra.target extra.replacement)] = true := currentOk
    have guard : Fertilize.sourceStepOk ctx extra [old] [replaceClause extra old] = true := by
      simp [Fertilize.sourceStepOk, Fertilize.shapeOk, Fertilize.envOk, replaceClause,
        targetSyntax, replacementSyntax, hmem, termsOk.1, termsOk.2, oldOk, newTerms]
    obtain ⟨prior, built⟩ := Fertilize.compileStepWith_complete env guard (beq_iff_eq.mp matched) checked
    obtain ⟨_, outputGoals, outputChecked, first, rfl⟩ := Fertilize.compileStepWith_checked built
    exact ⟨first, by simp [compileClauseWith, chosen, built],
      beq_iff_eq.mpr outputGoals, outputChecked⟩

private theorem goalsOk_cons (clause : Clause) (rest : Goals) :
    goalsOk ctx (clause :: rest) = (goalsOk ctx [clause] && goalsOk ctx rest) := by
  simp [goalsOk]

private theorem clauses_complete (env : Environment ctx) (old : Goals)
    (children : List Appeal) (oldOk : goalsOk ctx old = true)
    (currentOk : goalsOk ctx (distributeGoals old) = true)
    (matched : matchesGoals (distributeGoals old) children = true)
    (checked : Appeal.checkForest ctx children = true) :
    ∃ prior, compileClausesWith ctx env old children = some prior ∧
      matchesGoals old prior = true ∧ Appeal.checkForest ctx prior = true := by
  induction old generalizing children with
  | nil =>
    cases children with
    | nil => exact ⟨[], rfl, rfl, rfl⟩
    | cons child children => simp [matchesGoals, distributeGoals, goalFormulas] at matched
  | cons clause rest ih =>
    cases children with
    | nil =>
      let input : GoalVector ctx (distributeGoals (clause :: rest)) := ⟨[], matched, checked⟩
      have length := input.proofs_length
      simp [input, distributeGoals] at length
    | cons child children =>
      have ⟨frontOk, backOk⟩ := split_matches (front := [distributeClause clause])
        (back := distributeGoals rest) matched
      have pairChecked : Appeal.checkForest ctx ([child] ++ children) = true := checked
      rw [checkForest_append] at pairChecked
      have ⟨frontChecked, backChecked⟩ := Bool.and_eq_true_iff.mp pairChecked
      change goalsOk ctx (distributeClause clause :: distributeGoals rest) = true at currentOk
      rw [goalsOk_cons] at oldOk currentOk
      have ⟨oldFront, oldBack⟩ := Bool.and_eq_true_iff.mp oldOk
      have ⟨currentFront, currentBack⟩ := Bool.and_eq_true_iff.mp currentOk
      obtain ⟨first, firstBuilt, firstMatches, firstChecked⟩ :=
        compileClause_complete env clause child oldFront currentFront frontOk frontChecked
      obtain ⟨tail, tailBuilt, tailMatches, tailChecked⟩ :=
        ih children oldBack currentBack backOk backChecked
      refine ⟨first :: tail, by simp [compileClausesWith, firstBuilt, tailBuilt],
        join_matches firstMatches tailMatches, ?_⟩
      change Appeal.checkForest ctx ([first] ++ tail) = true
      rw [checkForest_append, firstChecked, tailChecked]
      rfl

theorem compileStepWith_complete {method : String} {extras : Object} {old current : GoalSpines}
    (env : Environment ctx) (guard : sourceOk method extras old current = true)
    (oldOk : goalsOk ctx (terms old) = true) (currentOk : goalsOk ctx (terms current) = true)
    (input : GoalVector ctx (terms current)) :
    ∃ output : GoalVector ctx (terms old),
      compileStepWith ctx env method extras old current input = some output := by
  have currentEq := (sourceOk_iff.mp guard).2.2
  have order : terms current = distributeGoals (terms old) := currentEq ▸ terms_distribute old
  obtain ⟨appeals, lowered, matched, checked⟩ := clauses_complete env (terms old) input.proofs oldOk
    (by simpa only [order] using currentOk) (by simpa only [order] using input.matchesGoals_eq) input.checked
  obtain ⟨output, built, _⟩ := GoalVector.check_complete matched checked
  exact ⟨output, by simp [compileStepWith, guard, oldOk, currentOk, lowered, built]⟩

theorem compileStep_complete {method : String} {extras : Object} {old current : GoalSpines}
    {children : List Appeal} (builder : builderOk ctx = true)
    (guard : sourceOk method extras old current = true)
    (oldOk : goalsOk ctx (terms old) = true) (currentOk : goalsOk ctx (terms current) = true)
    (matched : matchesGoals (terms current) children = true) (checked : Appeal.checkForest ctx children = true) :
    ∃ output : GoalVector ctx (terms old), compileStep ctx method extras old current children = some output := by
  obtain ⟨input, inputBuilt, _⟩ := GoalVector.check_complete matched checked
  simp only [compileStep, dite_eq_left builder, inputBuilt]
  exact compileStepWith_complete _ guard oldOk currentOk input

end Silmaril.Milawa.Level11.Distribute.Proofs
