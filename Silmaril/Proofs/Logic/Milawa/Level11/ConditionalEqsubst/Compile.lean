module

public import Silmaril.Proofs.Logic.Milawa.Level11.ConditionalEqsubst.Lemma

@[expose] public section

namespace Silmaril.Milawa.Level11.ConditionalEqsubst.Proofs

open Level1 (Appeal)
open GoalVector (partition singleProof)
open Fertilize.Proofs (lit clauseTransport)

local infix:60 " =ᶠ " => ArityFormula.eq
local infixr:55 " ∨ᶠ " => ArityFormula.disj

variable {ctx : Context}

structure RestoredClause (ctx : Context) (old : Clause) where
  claim : Formula
  exactClaim : clauseFormula old = some claim
  proof : CheckedAppeal ctx claim

def restoreClause (env : Environment ctx) (hyp lhs rhs : ArityTerm ctx)
    (equality : Proof ((hyp =ᶠ Bridge.n) ∨ᶠ (lhs =ᶠ rhs)))
    (old : Clause) (valid : (!old.isEmpty && old.all (termAt ctx)) = true)
    (applicability : GoalVector ctx [hyp.val :: old])
    (after : GoalVector ctx [old.map (replaceTerm lhs.val rhs.val)]) : RestoredClause ctx old := by
  cases old with
  | nil => cases valid
  | cons head tail =>
    let arity := (Bool.and_eq_true_iff.mp valid).2
    let original := ArityClause.ofTerms head tail arity
    have terms : original.terms = head :: tail := ArityClause.ofTerms_eq head tail arity
    let changed := clauseTransport (transportFacts env) lhs rhs equality original original (fun _ h => h)
    have changedTerms : changed.changed.terms = (head :: tail).map (replaceTerm lhs.val rhs.val) := by
      rw [changed.exactTerms, terms]
    have appliedClaim : clauseFormula (hyp.val :: head :: tail) =
        some ((lit hyp ∨ᶠ original.formula).val) := by
      have eq := (ArityClause.cons hyp original).formula_eq
      change clauseFormula (hyp.val :: original.terms) = _ at eq
      rw [terms] at eq
      exact eq
    let applicableProof := singleProof appliedClaim applicability
    let changedProof := singleProof (changedTerms ▸ changed.changed.formula_eq) after
    let conditional := Proof.mp (a := changed.changed.formula) changedProof changed.implication
    let restored := Proof.contract (Proof.cut conditional applicableProof)
    exact ⟨original.formula.val, terms ▸ original.formula_eq, restored⟩

def restoreAll (env : Environment ctx) (hyp lhs rhs : ArityTerm ctx)
    (equality : Proof ((hyp =ᶠ Bridge.n) ∨ᶠ (lhs =ᶠ rhs))) (extras : Extras)
    (hypEq : hyp.val = extras.hypothesis) (lhsEq : lhs.val = extras.lhs) (rhsEq : rhs.val = extras.rhs)
    (old : Goals) (valid : goalsOk ctx old = true)
    (applicability : GoalVector ctx (old.map (applicable extras)))
    (after : GoalVector ctx (old.map (replaced extras))) : GoalVector ctx old :=
  match old with
  | [] => ⟨[], rfl, rfl⟩
  | first :: rest =>
    let checks := Bool.and_eq_true_iff.mp valid
    let (firstApp, restApp) := partition (left := [applicable extras first])
      (right := rest.map (applicable extras)) applicability
    let (firstAfter, restAfter) := partition (left := [replaced extras first])
      (right := rest.map (replaced extras)) after
    let firstProof := restoreClause env hyp lhs rhs equality first checks.1
      (by simpa [applicable, hypEq] using firstApp)
      (by simpa [replaced, lhsEq, rhsEq] using firstAfter)
    let tail := restoreAll env hyp lhs rhs equality extras hypEq lhsEq rhsEq rest checks.2 restApp restAfter
    tail.push firstProof.exactClaim firstProof.proof

theorem source_layout {variant : Variant} {extras : Extras} {old current : Goals}
    (guard : sourceStepOk ctx variant extras old current = true) :
    nextGoals variant extras old = some current :=
  let shape := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp guard).1).1).1
  beq_iff_eq.mp (Bool.and_eq_true_iff.mp shape).2

structure Compiled (ctx : Context) (variant : Variant) (extras : Extras)
    (old : Goals) (children : List Appeal) where
  previous : GoalVector ctx old
  selection : SourceSelection variant extras old children
  exactTail : variant = .first → previous.proofs.drop 1 = children.drop 3

def compileValid (env : Environment ctx) (variant : Variant) (extras : Extras) (old current : Goals)
    (input : GoalVector ctx current) (valid : sourceStepOk ctx variant extras old current = true) :
    Compiled ctx variant extras old input.proofs := by
  have checks := Bool.and_eq_true_iff.mp valid
  have oldOk := (Bool.and_eq_true_iff.mp checks.1).2
  have arities := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checks.1).1).2
  have ⟨⟨hh, hl⟩, hr⟩ := Bool.and_eq_true_iff.mp arities |>.imp Bool.and_eq_true_iff.mp id
  let hyp : ArityTerm ctx := ⟨extras.hypothesis, hh⟩
  let lhs : ArityTerm ctx := ⟨extras.lhs, hl⟩
  let rhs : ArityTerm ctx := ⟨extras.rhs, hr⟩
  have rightShape := source_layout valid
  have correctClaim : clauseFormula (correctness extras) =
      some ((lit (notCall env hyp) ∨ᶠ lit (equalCall env lhs rhs)).val) := rfl
  cases variant with
  | first =>
    cases old with
    | nil => cases rightShape
    | cons first rest =>
      have cur : correctness extras :: applicable extras first :: replaced extras first :: rest =
          current := Option.some.inj rightShape
      subst current
      let firstSplit := partition (left := [correctness extras])
        (right := applicable extras first :: replaced extras first :: rest) input
      let correct := firstSplit.1
      let secondSplit := partition (left := [applicable extras first])
        (right := replaced extras first :: rest) firstSplit.2
      let applies := secondSplit.1
      let thirdSplit := partition (left := [replaced extras first])
        (right := rest) secondSplit.2
      let changed := thirdSplit.1
      let untouched := thirdSplit.2
      let equality := correctnessProof env hyp lhs rhs (singleProof correctClaim correct)
      let restored := restoreClause env hyp lhs rhs equality first
        (Bool.and_eq_true_iff.mp oldOk).1 applies changed
      refine ⟨untouched.push restored.exactClaim restored.proof, ?_, ?_⟩
      · have post := changed.matchesGoals_eq
        have tail := untouched.matchesGoals_eq
        simp only [changed, thirdSplit, GoalVector.partition_take, secondSplit,
          firstSplit, GoalVector.partition_drop, List.length_cons, List.length_nil] at post
        simp only [untouched, thirdSplit, secondSplit, firstSplit, GoalVector.partition_drop,
          List.length_cons, List.length_nil] at tail
        refine ⟨?_, ?_, by simpa only [List.drop_drop] using post,
          by simpa only [List.drop_drop] using tail⟩
        · simpa [correct, firstSplit, GoalVector.partition_take] using correct.matchesGoals_eq
        · simpa [applies, secondSplit, firstSplit, GoalVector.partition_take, GoalVector.partition_drop]
            using applies.matchesGoals_eq
      · intro _
        change untouched.proofs = input.proofs.drop 3
        simp [untouched, thirdSplit, secondSplit, firstSplit, GoalVector.partition_drop, List.drop_drop]
  | all =>
    have cur : correctness extras :: (old.map (applicable extras) ++ old.map (replaced extras)) =
        current := Option.some.inj rightShape
    subst current
    let firstSplit := partition (left := [correctness extras])
      (right := old.map (applicable extras) ++ old.map (replaced extras)) input
    let correct := firstSplit.1
    let restSplit := partition firstSplit.2
    let applies := restSplit.1
    let changed := restSplit.2
    let equality := correctnessProof env hyp lhs rhs (singleProof correctClaim correct)
    refine ⟨restoreAll env hyp lhs rhs equality extras rfl rfl rfl old oldOk applies changed, ?_, ?_⟩
    · have app := applies.matchesGoals_eq
      have post := changed.matchesGoals_eq
      simp only [applies, restSplit, GoalVector.partition_take, firstSplit, GoalVector.partition_drop,
        List.length_cons, List.length_nil] at app
      simp only [changed, restSplit, firstSplit, GoalVector.partition_drop,
        List.length_cons, List.length_nil] at post
      exact ⟨by simpa [correct, firstSplit, GoalVector.partition_take] using correct.matchesGoals_eq,
        by simpa only [List.length_map] using app,
        by simpa only [List.length_map] using post⟩
    · intro h
      cases h

def compileStepWith (ctx : Context) (env : Environment ctx) (variant : Variant) (extras : Extras)
    (old current : Goals) (children : List Appeal) : Option (List Appeal) :=
  if source : sourceStepOk ctx variant extras old current = true then
    (GoalVector.check ctx current children).map fun vector =>
      (compileValid env variant extras old current vector source).previous.proofs
  else none

def compileStep (ctx : Context) (variant : Variant) (extras : Extras)
    (old current : Goals) (children : List Appeal) : Option (List Appeal) :=
  if builder : builderOk ctx = true then
    compileStepWith ctx (environment_of_ok builder) variant extras old current children
  else none

variable {variant : Variant} {extras : Extras} {old current : Goals} {children prior : List Appeal}
  {env : Environment ctx}

theorem compileStepWith_complete (env : Environment ctx)
    (source : sourceStepOk ctx variant extras old current = true)
    (ordered : goalFormulas current = some (children.map Appeal.claim))
    (checked : Appeal.checkForest ctx children = true) :
    ∃ prior, compileStepWith ctx env variant extras old current children = some prior := by
  obtain ⟨vector, hv, _⟩ := GoalVector.check_complete (beq_iff_eq.mpr ordered) checked
  simp [compileStepWith, source, hv]

theorem check_preserves_input
    {goals : Goals} {proofs : List Appeal} {v : GoalVector ctx goals}
    (h : GoalVector.check ctx goals proofs = some v) : v.proofs = proofs := by
  unfold GoalVector.check at h
  split at h
  · split at h
    · cases h
      rfl
    · cases h
  · cases h

theorem compileStepWith_checked
    (result : compileStepWith ctx env variant extras old current children = some prior) :
    sourceStepOk ctx variant extras old current = true ∧
      goalFormulas old = some (prior.map Appeal.claim) ∧ Appeal.checkForest ctx prior = true ∧
      SourceSelection variant extras old children ∧
      (variant = .first → prior.drop 1 = children.drop 3) := by
  unfold compileStepWith at result
  split at result
  next source =>
    cases h : GoalVector.check ctx current children with
    | none => simp [h] at result
    | some vector =>
      have inputEq := check_preserves_input h
      let restored := compileValid env variant extras old current vector source
      simp only [h, Option.map_some, Option.some.injEq] at result
      change restored.previous.proofs = prior at result
      rw [← result, ← inputEq]
      exact ⟨source, beq_iff_eq.mp restored.previous.matchesGoals_eq, restored.previous.checked,
        restored.selection, restored.exactTail⟩
  next => cases result

theorem compileStep_checked
    (result : compileStep ctx variant extras old current children = some prior) :
    builderOk ctx = true ∧ sourceStepOk ctx variant extras old current = true ∧
      goalFormulas old = some (prior.map Appeal.claim) ∧ Appeal.checkForest ctx prior = true ∧
      SourceSelection variant extras old children ∧
      (variant = .first → prior.drop 1 = children.drop 3) := by
  unfold compileStep at result
  split at result
  next ok => exact ⟨ok, compileStepWith_checked result⟩
  next => cases result

theorem compileStepWith_derives
    (result : compileStepWith ctx env variant extras old current children = some prior)
    {goal : Formula} (member : goal ∈ prior.map Appeal.claim) : Level1.Derives ctx goal := by
  have checked := (compileStepWith_checked result).2.2.1
  clear result
  obtain ⟨appeal, mem, rfl⟩ := List.mem_map.mp member
  clear member
  apply Level1.level_contract (Level1.accepts_iff.mpr ⟨?_, rfl⟩)
  induction prior with
  | nil => cases mem
  | cons first rest ih =>
    have checks := Bool.and_eq_true_iff.mp checked
    rcases List.mem_cons.mp mem with rfl | mem
    · exact checks.1
    · exact ih checks.2 mem

end Silmaril.Milawa.Level11.ConditionalEqsubst.Proofs
