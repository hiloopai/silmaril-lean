module

import Silmaril.Logic.Smt.DPLLT.Clausification.Adapter.Thms
meta import Silmaril.Logic.Smt.DPLLT.Clausification.Adapter.Thms

namespace Silmaril.Logic.Smt.DPLLT.Clausification.Adapter.Tests

open Calculus
open Uflia (SortCode)

private inductive Symbol : (n : Nat) → (Fin n → SortCode Empty) → SortCode Empty → Type where
  | x : Symbol 0 Fin.elim0 .int

private def sig : Uflia.Signature Empty := ⟨Symbol⟩
private def x : Uflia.Term sig .int := .app (.uf Symbol.x) (fun i => i.elim0)
private def below : Uflia.Formula sig :=
  .app .lt (Fin.cases x (fun _ => Uflia.Term.integer 0))
private def above : Uflia.Formula sig :=
  .app .le (Fin.cases (Uflia.Term.integer 0) (fun _ => x))

private def neg (p : Uflia.Formula sig) : Uflia.Formula sig := .app .not (fun _ => p)

private def negOr (p q : Uflia.Formula sig) : Uflia.Formula sig :=
  neg (.app .or (Fin.cases p (fun _ => q)))

private def satisfiable : Uflia.Problem sig := [negOr below (neg above)]
private def incompatible : Uflia.Problem sig := [negOr (neg below) (neg above)]
private def satSkeleton := skeleton satisfiable
private def unsatSkeleton := skeleton incompatible

private def satQuery : Trail satSkeleton.atoms :=
  [⟨⟨1, by decide⟩, true⟩, ⟨⟨0, by decide⟩, false⟩]

private def unsatQuery : Trail unsatSkeleton.atoms :=
  [⟨⟨1, by decide⟩, true⟩, ⟨⟨0, by decide⟩, true⟩]

private instance {atoms : AtomMap sig} : DecidableEq (Literal atoms) := fun ⟨i, p⟩ ⟨j, q⟩ =>
  decidable_of_iff (i = j ∧ p = q) (by simp)

private def atZero : Uflia.Model sig :=
  ⟨Uflia.Carriers.trivial Empty, fun symbol _ => match symbol with | .x => 0⟩

private theorem holdsSatQuery : atZero ∈ (Uflia.room sig).modelsOf (trailTheory satQuery) := by
  apply holds_trailTheory.mpr
  intro l hl
  simp only [satQuery, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl
  · change decide ((0 : Int) ≤ 0) = true
    decide
  · change (!decide ((0 : Int) < 0)) = true
    decide

private theorem refutesUnsatQuery : (Uflia.room sig).Unsatisfiable (trailTheory unsatQuery) := by
  rintro ⟨M, holds⟩
  have h := holds_trailTheory.mp holds
  have hle := h _ List.mem_cons_self
  have hlt := h _ (List.mem_cons_of_mem _ List.mem_cons_self)
  change decide ((0 : Int) ≤ M.eval x) = true at hle
  change decide (M.eval x < (0 : Int)) = true at hlt
  exact (Int.not_lt.mpr (of_decide_eq_true hle)) (of_decide_eq_true hlt)

private def exactOracle {atoms : AtomMap sig} (query : Trail atoms)
    (cert : (Uflia.room sig).Certificate (trailTheory query)) : TheoryOracle atoms :=
  fun σ => if h : σ = query then some (h.symm ▸ cert) else none

private def satOracle : Oracle satisfiable := exactOracle satQuery (.sat atZero holdsSatQuery)
private def unsatOracle : Oracle incompatible := exactOracle unsatQuery (.unsat refutesUnsatQuery)

-- The relaxed CNF has the gate and both comparisons set to true. Refutation requires the oracle.
#guard unsatSkeleton.cnf.eval (fun _ => true)
#guard variableTable unsatSkeleton == [1, 2, 6]
#guard verdict (solve satisfiable none satOracle) == some true
#guard verdict (solve incompatible none unsatOracle) == some false
#guard (verdict (solve incompatible none (fun _ => none))).isNone

-- With no original atoms, a Boolean contradiction closes without any oracle answer.
private def tautology : Uflia.Formula sig := neg (Uflia.Term.boolean false)
#guard (proveEntailment [] tautology none (fun _ => none)).isSome

#print axioms dimacs_problem
#print axioms source_of_model
#print axioms model_of_source
#print axioms solve
#print axioms solve_sat_iff
#print axioms solve_unsat_iff
#print axioms proveEntailment

end Silmaril.Logic.Smt.DPLLT.Clausification.Adapter.Tests
