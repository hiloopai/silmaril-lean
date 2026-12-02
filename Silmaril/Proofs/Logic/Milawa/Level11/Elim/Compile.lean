module

public import Silmaril.Proofs.Logic.Milawa.Level11.Elim.Clause

public section

namespace Silmaril.Milawa.Level11.Elim.Proofs

open Level1 (Appeal)

variable {ctx : Context}

theorem source_layout {variant : Variant} {names : Names} {old current : Goals}
    (guard : sourceStepOk ctx variant names old current = true) :
    nextGoals variant names old = some current :=
  beq_iff_eq.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp guard).1).1).2

private def restoreAll (env : Environment ctx) (names : Names) (namesValid : namesOk names = true)
    (old : Goals) (valid : goalsOk ctx old = true)
    (input : GoalVector ctx (old.flatMap (clauseGoals names))) : GoalVector ctx old :=
  match old with
  | [] => ⟨[], rfl, rfl⟩
  | [] :: _ => by cases valid
  | (head :: tail) :: rest =>
    have ok := Bool.and_eq_true_iff.mp valid
    have arity : (head :: tail).all (termAt ctx) = true := (Bool.and_eq_true_iff.mp ok.1).2
    let pieces := GoalVector.partition (left := clauseGoals names (head :: tail))
      (right := rest.flatMap (clauseGoals names)) input
    let proof := restoreClause env names namesValid head tail arity pieces.1
    let remaining := restoreAll env names namesValid rest ok.2 pieces.2
    remaining.push (ArityClause.ofTerms_eq head tail arity ▸
      (ArityClause.ofTerms head tail arity).formula_eq) proof

structure Compiled (ctx : Context) (variant : Variant) (names : Names) (old : Goals)
    (children : List Appeal) where
  previous : GoalVector ctx old
  exactTail : FirstTail variant names old children previous.proofs

private def compileValid (env : Environment ctx) (variant : Variant) (names : Names)
    (old current : Goals) (guard : sourceStepOk ctx variant names old current = true)
    (input : GoalVector ctx current) : Compiled ctx variant names old input.proofs := by
  have valid := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp guard).1).2
  have namesValid := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp guard).1).1).1
  have layout := source_layout guard
  cases variant with
  | all =>
    have eq : old.flatMap (clauseGoals names) = current := Option.some.inj layout
    exact ⟨restoreAll env names namesValid old valid (eq.symm ▸ input), trivial⟩
  | first =>
    cases old with
    | nil => cases layout
    | cons first rest =>
      cases first with
      | nil => cases valid
      | cons head tail =>
        have arity : (head :: tail).all (termAt ctx) = true :=
          (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp valid).1).2
        have eq : clauseGoals names (head :: tail) ++ rest = current := Option.some.inj layout
        subst current
        let parts := input.partition
        let proof := restoreClause env names namesValid head tail arity parts.1
        let previous := parts.2.push (ArityClause.ofTerms_eq head tail arity ▸
          (ArityClause.ofTerms head tail arity).formula_eq) proof
        exact ⟨previous, GoalVector.partition_drop input⟩

def compileStepWith (ctx : Context) (env : Environment ctx) (variant : Variant)
    (names : Names) (old current : Goals) (children : List Appeal) : Option (List Appeal) :=
  if guard : sourceStepOk ctx variant names old current = true then
    (GoalVector.check ctx current children).map
      (fun input => (compileValid env variant names old current guard input).previous.proofs)
  else none

theorem compileStepWith_complete {variant : Variant} {names : Names} {old current : Goals}
    {children : List Appeal} (env : Environment ctx)
    (source : sourceStepOk ctx variant names old current = true)
    (ordered : goalFormulas current = some (children.map Appeal.claim))
    (checked : Appeal.checkForest ctx children = true) :
    ∃ prior, compileStepWith ctx env variant names old current children = some prior := by
  obtain ⟨input, checkedInput, _⟩ := GoalVector.check_complete (beq_iff_eq.mpr ordered) checked
  simp only [compileStepWith, source, ↓reduceDIte, checkedInput, Option.map_some]
  exact ⟨_, rfl⟩

theorem compileStepWith_checked {variant : Variant} {names : Names} {old current : Goals}
    {children prior : List Appeal} {env : Environment ctx}
    (result : compileStepWith ctx env variant names old current children = some prior) :
    sourceStepOk ctx variant names old current = true ∧
      goalFormulas old = some (prior.map Appeal.claim) ∧ Appeal.checkForest ctx prior = true ∧
      FirstTail variant names old children prior := by
  unfold compileStepWith at result
  split at result
  next guard =>
    cases checked : GoalVector.check ctx current children with
    | none => simp [checked] at result
    | some input =>
      simp only [checked, Option.map_some, Option.some.injEq] at result
      let compiled := compileValid env variant names old current guard input
      subst prior
      have exactInput : input.proofs = children := by
        unfold GoalVector.check at checked
        split at checked
        · split at checked
          · cases checked
            rfl
          · cases checked
        · cases checked
      exact ⟨guard, beq_iff_eq.mp compiled.previous.matchesGoals_eq,
        compiled.previous.checked, exactInput ▸ compiled.exactTail⟩
  next => cases result

theorem compileStepWith_derives {variant : Variant} {names : Names} {old current : Goals}
    {children prior : List Appeal} {env : Environment ctx}
    (result : compileStepWith ctx env variant names old current children = some prior)
    {goal : Formula} (member : goal ∈ prior.map Appeal.claim) : Level1.Derives ctx goal := by
  have checked := (compileStepWith_checked result).2.2.1
  clear result
  obtain ⟨proof, mem, rfl⟩ := List.mem_map.mp member
  clear member
  apply Level1.level_contract (Level1.accepts_iff.mpr ⟨?_, rfl⟩)
  induction prior with
  | nil => cases mem
  | cons head tail ih =>
    have checks := Bool.and_eq_true_iff.mp checked
    rcases List.mem_cons.mp mem with rfl | inTail
    · exact checks.1
    · exact ih checks.2 inTail

end Silmaril.Milawa.Level11.Elim.Proofs
