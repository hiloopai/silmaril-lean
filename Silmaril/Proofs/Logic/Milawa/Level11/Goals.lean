module

public import Silmaril.Logic.Milawa.Level11.Goals.Defs

public section

namespace Silmaril.Milawa.Level11.Proofs

theorem clauseFormula_arity {ctx : Context} {clause : Clause} {f : Formula}
    (terms : clause.all (termAt ctx) = true) (claim : clauseFormula clause = some f) :
    f.wellFormed ctx.hasArity = true := by
  cases clause with
  | nil => cases claim
  | cons head tail =>
    have headTail := Bool.and_eq_true_iff.mp terms
    cases tail with
    | nil =>
      cases claim
      simpa [literal, Formula.wellFormed, Term.wellFormed, termAt, Level1.disjoin] using headTail.1
    | cons next tail =>
      cases claim
      simp only [List.map_cons, Level1.disjoin, Formula.wellFormed, Bool.and_eq_true_iff]
      exact ⟨by simpa [literal, Formula.wellFormed, Term.wellFormed, termAt] using headTail.1,
        clauseFormula_arity (clause := next :: tail) headTail.2 rfl⟩

open Level1 (Appeal)

variable {ctx : Context}

theorem goalsLength {goals : Goals} {claims : List Formula}
    (ordered : goalFormulas goals = some claims) : claims.length = goals.length := by
  induction goals generalizing claims with
  | nil => cases ordered; rfl
  | cons first rest ih =>
    unfold goalFormulas at ordered
    rw [List.mapM_cons] at ordered
    cases firstClaim : clauseFormula first <;> cases restClaims : goalFormulas rest <;>
      simp [firstClaim, show List.mapM clauseFormula rest = _ from restClaims] at ordered
    subst claims
    have h := ih restClaims
    simp [h]

theorem checkedTake {proofs : List Appeal} (checked : Appeal.checkForest ctx proofs = true)
    (n : Nat) : Appeal.checkForest ctx (proofs.take n) = true := by
  induction n generalizing proofs with
  | zero => rfl
  | succ n ih =>
    cases proofs with
    | nil => rfl
    | cons first rest =>
      have h := Bool.and_eq_true_iff.mp checked
      exact Bool.and_eq_true_iff.mpr ⟨h.1, ih h.2⟩

theorem checkedDrop {proofs : List Appeal} (checked : Appeal.checkForest ctx proofs = true)
    (n : Nat) : Appeal.checkForest ctx (proofs.drop n) = true := by
  induction n generalizing proofs with
  | zero => exact checked
  | succ n ih =>
    cases proofs with
    | nil => rfl
    | cons first rest =>
      exact ih (Bool.and_eq_true_iff.mp checked).2

theorem matchedSplit {left right : Goals} {proofs : List Appeal}
    (matched : matchesGoals (left ++ right) proofs = true) :
    matchesGoals left (proofs.take left.length) = true ∧
      matchesGoals right (proofs.drop left.length) = true := by
  have ordered := beq_iff_eq.mp matched
  unfold goalFormulas at ordered
  rw [List.mapM_append] at ordered
  cases hl : goalFormulas left <;> cases hr : goalFormulas right <;>
    simp [show List.mapM clauseFormula left = _ from hl, show List.mapM clauseFormula right = _ from hr] at ordered
  rename_i ls rs
  have len := goalsLength hl
  constructor
  · apply beq_iff_eq.mpr
    rw [hl, List.map_take, ← ordered, ← len]
    simp
  · apply beq_iff_eq.mpr
    rw [hr, List.map_drop, ← ordered, ← len]
    simp

end Silmaril.Milawa.Level11.Proofs
