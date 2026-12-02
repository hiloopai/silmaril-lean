module

public import Silmaril.Logic.Milawa.Level11.Cleanup.Guard.Thms
public import Silmaril.Logic.Milawa.Level11.Cleanup.Discharge

@[expose] public section

namespace Silmaril.Milawa.Level11

structure ProvedSubclause (ctx : Context) (target : Clause) where
  clause : ArityClause ctx
  subset : clause.terms ⊆ target
  proof : Proof clause.formula

theorem goalsOk_cons {ctx : Context} {first : Clause} {rest : Goals}
    (ok : goalsOk ctx (first :: rest) = true) :
    (first ≠ [] ∧ first.all (termAt ctx) = true) ∧ goalsOk ctx rest = true := by
  simpa [goalsOk] using ok

/-- Choose the first residual that subsumes this clause in the exact current
vector. Coverage comes from the source cleanup computation. -/
def GoalVector.findSubclause {ctx : Context} (target : Clause) (goals : Goals)
    (ok : goalsOk ctx goals = true) (vector : GoalVector ctx goals)
    (coverage : ∃ small ∈ goals, small ⊆ target) : ProvedSubclause ctx target :=
  match goals with
  | [] => False.elim (by simp at coverage)
  | [] :: _ => False.elim ((goalsOk_cons ok).1.1 rfl)
  | (head :: tail) :: rest =>
    let wf := goalsOk_cons ok
    let current := ArityClause.ofTerms head tail wf.1.2
    have terms : current.terms = head :: tail := ArityClause.ofTerms_eq head tail wf.1.2
    let parts := vector.pop (terms ▸ current.formula_eq)
    if fits : (head :: tail).all target.contains = true then
      ⟨current, by
        intro term present
        exact List.contains_iff_mem.mp (List.all_eq_true.mp fits term (terms ▸ present)),
       parts.1⟩
    else
      let tailCover : ∃ small ∈ rest, small ⊆ target := by
        obtain ⟨small, selected, sub⟩ := coverage
        rcases List.mem_cons.mp selected with same | later
        · subst small
          exact False.elim (fits (List.all_eq_true.mpr (fun _ h => List.contains_iff_mem.mpr (sub h))))
        · exact ⟨small, later, sub⟩
      findSubclause target rest wf.2 parts.2 tailCover

def cleanupClause {ctx : Context} (env : Bridge.CleanupEnv ctx) (clause : ArityClause ctx)
    (current : Goals) (currentOk : goalsOk ctx current = true) (input : GoalVector ctx current)
    (coverage : ∀ normalized : Clause, normalized = clause.terms.map (normalizeNots false) →
      normalized.any obvious = false → hasComplement normalized = false →
      ∃ small ∈ current, small ⊆ normalized) : Proof clause.formula :=
  let normalized := clause.normalize env
  let clause := normalized.clause
  let proved : Proof clause.formula :=
    if obvious : clause.terms.any obvious = true then clause.proveObvious env obvious
    else if complement : hasComplement clause.terms = true then clause.proveComplement env complement
    else
      let sub := input.findSubclause clause.terms current currentOk
        (coverage clause.terms normalized.exactTerms (by simpa using obvious)
          (by simpa using complement))
      sub.clause.weaken clause sub.subset sub.proof
  Proof.mp proved normalized.transport

/-- Assemble an exact backward vector from one checked proof per old clause,
in the order and multiplicity of the old vector. -/
def GoalVector.reconstruct {ctx : Context} (old : Goals) (oldOk : goalsOk ctx old = true)
    (build : ∀ clause : ArityClause ctx, clause.terms ∈ old → Proof clause.formula) :
    GoalVector ctx old :=
  match old with
  | [] => ⟨[], rfl, rfl⟩
  | [] :: _ => False.elim ((goalsOk_cons oldOk).1.1 rfl)
  | (head :: tail) :: rest =>
    let wf := goalsOk_cons oldOk
    let clause := ArityClause.ofTerms head tail wf.1.2
    have terms : clause.terms = head :: tail := ArityClause.ofTerms_eq head tail wf.1.2
    let proved := build clause (terms ▸ List.mem_cons_self)
    let tailProofs := reconstruct rest wf.2
      (fun raw present => build raw (List.mem_cons_of_mem _ present))
    tailProofs.push (terms ▸ clause.formula_eq) proved

/-- The complete backwards builder for the exact source vector. -/
def cleanupBackward {ctx : Context} (env : Bridge.CleanupEnv ctx) (current : Goals)
    (currentOk : goalsOk ctx current = true) (input : GoalVector ctx current) (old : Goals)
    (oldOk : goalsOk ctx old = true) (coverage : CleanupCover old current) : GoalVector ctx old :=
  GoalVector.reconstruct old oldOk (fun clause present =>
    cleanupClause env clause current currentOk input (by
      intro normalized exactTerms
      rw [exactTerms]
      exact coverage clause.terms present))

def compileCleanup (ctx : Context) (old current : Goals) (proofs : List Level1.Appeal) :
    Option (List Level1.Appeal) := do
  if env : Bridge.cleanupEnvOk ctx = true then
    if oldOk : goalsOk ctx old = true then
      if currentOk : goalsOk ctx current = true then
        if result : cleanupGoals old = some current then
          let vector ← GoalVector.check ctx current proofs
          return (cleanupBackward (Bridge.cleanupEnv_of_ok env) current currentOk vector old oldOk
            (cleanup_cover result)).proofs
        else none
      else none
    else none
  else none

def subsumed (old current : Goals) : Bool :=
  old.all (fun clause => current.any (fun candidate => candidate.all clause.contains))

theorem subsumed_cover {old current : Goals} (covered : subsumed old current = true)
    {clause : Clause} (present : clause ∈ old) : ∃ small ∈ current, small ⊆ clause := by
  obtain ⟨small, selected, subset⟩ := List.any_eq_true.mp (List.all_eq_true.mp covered clause present)
  exact ⟨small, selected, fun _ mem => List.contains_iff_mem.mp (List.all_eq_true.mp subset _ mem)⟩

/-- The propositional subclause case can also run without the source
normalization and discharge entries. -/
def compileCleanupSubsumed (ctx : Context) (old current : Goals)
    (proofs : List Level1.Appeal) : Option (List Level1.Appeal) := do
  if ok : goalsOk ctx old = true ∧ goalsOk ctx current = true ∧ subsumed old current = true then
    let vector ← GoalVector.check ctx current proofs
    return (GoalVector.reconstruct old ok.1 (fun clause present =>
      let sub := vector.findSubclause clause.terms current ok.2.1 (subsumed_cover ok.2.2 present)
      sub.clause.weaken clause sub.subset sub.proof)).proofs
  else none

end Silmaril.Milawa.Level11
