module

import Silmaril.Logic.Smt.DPLLT.Calculus.Thms

namespace Silmaril.Logic.Smt.DPLLT.Calculus.Tests

open Uflia (SortCode)

private inductive Symbol : (n : Nat) → (Fin n → SortCode Empty) → SortCode Empty → Type where
  | x : Symbol 0 Fin.elim0 .int

private def signature : Uflia.Signature Empty := ⟨Symbol⟩

private def x : Uflia.Term signature .int := .app (.uf Symbol.x) (fun i => i.elim0)

private def atoms : AtomMap signature := ⟨#[
  .app .lt (Fin.cases x (fun _ => Uflia.Term.integer 0)),
  .app .le (Fin.cases (Uflia.Term.integer 0) (fun _ => x))]⟩

private def below : Literal atoms := ⟨⟨0, by decide⟩, true⟩
private def above : Literal atoms := ⟨⟨1, by decide⟩, true⟩

private def atZero : Uflia.Model signature :=
  ⟨Uflia.Carriers.trivial Empty, fun symbol _ => match symbol with | .x => 0⟩

private def core : Trail atoms := [below, above]

private theorem impossible (M : Uflia.Model signature) : ¬ core.Holds M := by
  intro h
  have lt := h below (by simp [core])
  have le := h above (by simp [core])
  change decide (M.eval x < (0 : Int)) = true at lt
  change decide ((0 : Int) ≤ M.eval x) = true at le
  exact (Int.not_lt.mpr (of_decide_eq_true le)) (of_decide_eq_true lt)

private theorem refutation : (Uflia.room signature).Unsatisfiable (trailTheory core) :=
  fun ⟨M, hM⟩ => impossible M (holds_trailTheory.1 hM)

private noncomputable def oracle : TheoryOracle atoms := by
  classical
  exact fun σ => if h : σ = core then some (.unsat (h.symm ▸ refutation)) else none

private theorem oracleConflict : oracle.Refutes core :=
  ⟨refutation, by simp [oracle]⟩

private def satInput : Problem atoms := [[above]]
private def unsatInput : Problem atoms := [[below], [above]]

private theorem satLeaf : Derivation oracle satInput [above, opposite below] (.sat atZero) :=
  .model (project atoms atZero) (project_realizes atoms atZero)
    ((agrees_iff_eval_blockingClause_false _ _).2 (by decide)) (by decide)

/- The first decision is Boolean-consistent, but theory-inconsistent after the unit step.
Backtracking restores the parent trail, and the other polarity gives the model. -/
private theorem splitResult : Derivation oracle satInput [] (.sat atZero) := by
  apply Derivation.backtrack (l := below) (by decide)
  · apply Derivation.unit (C := [above]) (l := above) (by simp [satInput]) (by decide)
    apply Derivation.theoryConflict (core := core) _ oracleConflict
    intro k hk
    simpa [core, or_comm] using hk
  · exact .unit (C := [above]) (l := above) (by simp [satInput]) (by decide) satLeaf

example : (recompose atoms satInput).Holds atZero := splitResult.sat_model

example : Derivation oracle satInput [] (.sat atZero) :=
  .decideSat (l := opposite below) (by decide)
    (.unit (C := [above]) (l := above) (by simp [satInput]) (by decide) satLeaf)

/- The same oracle conflict forces the opposite of `below` from `above` alone. -/
private theorem propagatedResult : Derivation oracle satInput [above] (.sat atZero) := by
  apply Derivation.theoryPropagate (core := [above]) (l := opposite below) (by decide)
    (fun _ h => h) oracleConflict
  exact .model (project atoms atZero) (project_realizes atoms atZero)
    ((agrees_iff_eval_blockingClause_false _ _).2 (by decide)) (by decide)

example : (Outcome.sat atZero).Holds satInput [above] :=
  CheckedResult.sound (oracle := oracle) ⟨.sat atZero, propagatedResult⟩

/- A blocking clause learned before either unit is available throughout the subtree. -/
private theorem learnedResult : Derivation oracle unsatInput [] .unsat := by
  apply Derivation.learn (TheoryOracle.valid_blockingClause oracleConflict)
  apply Derivation.unit (C := [below]) (l := below) (by simp [unsatInput]) (by decide)
  apply Derivation.unit (C := [above]) (l := above) (by simp [unsatInput]) (by decide)
  exact .clauseConflict (C := core.blockingClause) (by simp) (by decide)

example : (recompose atoms unsatInput).Unsat := learnedResult.unsat

/- Both polarities of a Boolean contradiction close under a decision. -/
private def contradiction : Problem atoms := [[below], [opposite below]]

example : (recompose atoms contradiction).Unsat := by
  apply Derivation.unsat (oracle := oracle)
  refine .backtrack (l := below) (by decide) ?_ ?_
  · exact .clauseConflict (C := [opposite below]) (by simp [contradiction]) (by decide)
  · exact .clauseConflict (C := [below]) (by simp [contradiction]) (by decide)

example : ¬ Fresh [opposite below] below.atom := by decide
example : ¬ IsUnit [] [above, below] above := by decide
example : IsUnit [] [above, above] above := by decide
example : ¬ Falsifies [below] [below] := by decide
example : ¬ Realizes atoms atZero (fun _ => true) := fun h => Bool.noConfusion (h below.atom)

example : ¬ TheoryOracle.Refutes (atoms := atoms) (fun _ => none) core := by
  simp [TheoryOracle.Refutes]

/- With zero atoms the complete oracle is queried at the root. -/
private def emptyAtoms : AtomMap signature := ⟨#[]⟩

private def emptyOracle : TheoryOracle emptyAtoms :=
  fun _ => some (.sat atZero (holds_trailTheory.2 (fun l _ => l.atom.elim0)))

example : Derivation emptyOracle ([[]] : Problem emptyAtoms) [] .unsat := by
  apply (unsat_iff (oracle := emptyOracle) (fun _ _ => rfl) _).2
  rintro ⟨M, hM⟩
  exact Bool.noConfusion (hM (Uflia.Term.boolean false) (by simp [recompose, recomposeClause]))

end Silmaril.Logic.Smt.DPLLT.Calculus.Tests
