module

public import Silmaril.Logic.Milawa.Level10.Premises.Defs
public import Silmaril.Logic.Milawa.ClauseRewrite.Thms

public section

namespace Silmaril.Milawa.Level10.PremiseProofs

open ClauseRewrite
open Level1 (Appeal)

theorem keepLast_mem {f : Formula} {goals : List Formula} : f ∈ keepLast goals ↔ f ∈ goals := by
  induction goals with
  | nil => rfl
  | cons head tail ih =>
    by_cases seen : head ∈ tail
    · simp only [keepLast, List.contains_iff_mem, seen, ↓reduceIte, ih, List.mem_cons]
      exact ⟨Or.inr, fun h => h.elim (fun eq => eq ▸ seen) id⟩
    · simp [keepLast, seen, ih]

private theorem find_forced {goal : Formula} {proofs : List Appeal}
    (available : goal ∈ proofs.map Appeal.claim) :
    ∃ proof, proofs.find? (fun proof => proof.claim == goal) = some proof ∧ proof.claim = goal := by
  have ⟨proof, hm, claim⟩ := List.mem_map.mp available
  cases eq : proofs.find? (fun proof => proof.claim == goal) with
  | none =>
    have fail := List.find?_eq_none.mp eq proof hm
    simp [claim] at fail
  | some found =>
    have matchOk := List.find?_some (p := fun (proof : Appeal) => proof.claim == goal) eq
    exact ⟨found, rfl, beq_iff_eq.mp matchOk⟩

theorem restoreForced_ok {occurrences : List Formula} {forced : List Appeal}
    (claims : forced.map Appeal.claim = keepLast occurrences) :
    ∃ restored, restoreForced occurrences forced = some restored ∧
      restored.map Appeal.claim = occurrences := by
  have available : ∀ goal ∈ occurrences, goal ∈ forced.map Appeal.claim := by
    intro goal member
    rw [claims]
    exact keepLast_mem.mpr member
  clear claims
  induction occurrences with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons goal rest ih =>
    obtain ⟨proof, selected, claim⟩ := find_forced (available goal List.mem_cons_self)
    obtain ⟨tail, restored, exactTail⟩ := ih (fun f member => available f (List.mem_cons_of_mem _ member))
    unfold restoreForced at restored
    exact ⟨proof :: tail, by simp [restoreForced, List.mapM_cons, selected, restored],
      by simp [claim, exactTail]⟩

theorem bind_spec {premises : PlanPremises} {children : List Appeal} {proofs : PlanProofs}
    (bound : premises.bind children = some proofs) :
    proofs.residual.map Appeal.claim = premises.residual ∧
    proofs.forced.map Appeal.claim = premises.forced ∧
    children = proofs.residual.toList ++ proofs.forced := by
  rcases premises with ⟨residual, forced⟩
  cases residual with
  | none =>
    simp [PlanPremises.bind] at bound
    rcases bound with ⟨claims, rfl⟩
    exact ⟨rfl, claims, rfl⟩
  | some goal =>
    cases children with
    | nil => contradiction
    | cons head tail =>
      simp [PlanPremises.bind] at bound
      rcases bound with ⟨⟨claim, claims⟩, rfl⟩
      exact ⟨congrArg some claim, claims, rfl⟩

theorem bind_exact (premises : PlanPremises) (children : List Appeal) :
    (premises.bind children).isSome = true ↔ children.map Appeal.claim = premises.formulas := by
  rcases premises with ⟨residual, forced⟩
  cases residual with
  | none =>
    by_cases matching : children.map Appeal.claim = forced <;>
      simp [PlanPremises.bind, PlanPremises.formulas, matching]
  | some goal =>
    cases children with
    | nil => simp [PlanPremises.bind, PlanPremises.formulas]
    | cons head tail =>
      by_cases first : head.claim = goal <;>
        by_cases rest : tail.map Appeal.claim = forced <;>
          simp [PlanPremises.bind, PlanPremises.formulas, first, rest]

private theorem lowerAtomicForced_spec {ctx : Context} {goal : Formula} {child witness : Appeal}
    (lowered : lowerAtomicForced ctx goal child = some witness) :
    (atomicForcedClause goal >>= clause) = some child.claim ∧
      Level1.level.Accepts ctx witness goal := by
  unfold lowerAtomicForced at lowered
  cases generated : atomicForcedCandidate goal child with
  | none => simp [generated] at lowered
  | some candidate =>
    refine ⟨?_, (checkWitness_iff.mp (by simpa [generated] using lowered)).2.2⟩
    cases goal with
    | pnot _ | por _ _ => contradiction
    | pequal lhs rhs =>
      by_cases claim : child.claim = literal (binary "EQUAL" lhs rhs)
      · simp [atomicForcedClause, clause, Level1.disjoin, claim]
      · simp [atomicForcedCandidate, claim] at generated

theorem lowerAtomicForcedList_spec {ctx : Context} {goals : List Formula} {children witnesses : List Appeal}
    (lowered : lowerAtomicForcedList ctx goals children = some witnesses) :
    goals.mapM (fun goal => atomicForcedClause goal >>= clause) = some (children.map Appeal.claim) ∧
    witnesses.map Appeal.claim = goals ∧ Appeal.checkForest ctx witnesses = true := by
  induction goals generalizing children witnesses with
  | nil =>
    cases children with
    | nil => cases lowered; exact ⟨rfl, rfl, rfl⟩
    | cons _ _ => contradiction
  | cons goal goals ih =>
    cases children with
    | nil => contradiction
    | cons proof proofs =>
      cases headEq : lowerAtomicForced ctx goal proof with
      | none => simp [lowerAtomicForcedList, headEq] at lowered
      | some head =>
        cases tailEq : lowerAtomicForcedList ctx goals proofs with
        | none => simp [lowerAtomicForcedList, headEq, tailEq] at lowered
        | some tail =>
          simp [lowerAtomicForcedList, headEq, tailEq] at lowered
          subst witnesses
          obtain ⟨headSource, headChecked⟩ := lowerAtomicForced_spec headEq
          have ⟨checked, claim⟩ := Level1.accepts_iff.mp headChecked
          obtain ⟨tailSource, tailClaims, tailChecked⟩ := ih tailEq
          simp only [Option.bind_eq_bind] at headSource tailSource
          exact ⟨by simp [List.mapM_cons, headSource, tailSource], by simp [claim, tailClaims],
            by simp [Appeal.checkForest, checked, tailChecked]⟩

end Silmaril.Milawa.Level10.PremiseProofs
