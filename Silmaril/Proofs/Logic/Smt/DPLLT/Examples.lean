module

public import Silmaril.Logic.Smt.DPLLT.Thms
import Silmaril.Logic.SAT.LRAT.Thms

/-! Kernel-checked examples over integer comparisons on a shared SMT constant. -/

@[expose] public section

namespace Silmaril.Logic.Smt.DPLLT.Examples

open Uflia (SortCode)

inductive Symbol : (n : Nat) → (Fin n → SortCode Empty) → SortCode Empty → Type where
  | x : Symbol 0 Fin.elim0 .int

def signature : Uflia.Signature Empty := ⟨Symbol⟩

def x : Uflia.Term signature .int := .app (.uf Symbol.x) (fun i => i.elim0)

def atoms : AtomMap signature := ⟨#[
  .app .lt (Fin.cases x (fun _ => Uflia.Term.integer 0)),
  .app .le (Fin.cases (Uflia.Term.integer 0) (fun _ => x))]⟩

def belowZero : Literal atoms := ⟨⟨0, by decide⟩, true⟩
def atLeastZero : Literal atoms := ⟨⟨1, by decide⟩, true⟩
def notBelowZero : Literal atoms := ⟨belowZero.atom, false⟩

def satProblem : Problem atoms := [[notBelowZero, atLeastZero]]
def unsatProblem : Problem atoms := [[belowZero], [atLeastZero]]
def conflict : Trail atoms := [belowZero, atLeastZero]

def model (value : Int) : Uflia.Model signature :=
  ⟨Uflia.Carriers.trivial Empty, fun symbol _ => match symbol with | .x => value⟩

/-- The SAT abstraction of `¬(x < 0) ∨ 0 ≤ x` has a realization at `x = 0`. -/
theorem smt_sat : (recompose atoms satProblem).Sat :=
  (sat_iff satProblem).2 ⟨project atoms (model 0), by decide, model 0, project_realizes atoms _⟩

/-- Both positive unit clauses can be set to true on the Boolean side. -/
theorem boolean_sat : SAT.CNF.Sat (abstract atoms unsatProblem) := ⟨fun _ => true, by decide⟩

theorem conflict_inconsistent (M : Uflia.Model signature) : ¬ conflict.Holds M := by
  intro h
  have hlt := h belowZero (by simp [conflict])
  have hle := h atLeastZero (by simp [conflict])
  change decide (M.eval x < (0 : Int)) = true at hlt
  change decide ((0 : Int) ≤ M.eval x) = true at hle
  exact (Int.not_lt.mpr (of_decide_eq_true hle)) (of_decide_eq_true hlt)

theorem boolean_assignment_unrealizable : ¬ Realizable atoms (fun _ => true) := by
  rintro ⟨M, hr⟩
  apply conflict_inconsistent M
  exact (holds_trail_iff hr conflict).2
    ((agrees_iff_eval_blockingClause_false conflict (fun _ => true)).2 (by decide))

theorem learned_valid : ValidClause atoms conflict.blockingClause :=
  (valid_blockingClause_iff conflict).2 conflict_inconsistent

/-- The learned clause `[-1, -2]` closes the two Boolean units by RUP. -/
theorem smt_unsat : (recompose atoms unsatProblem).Unsat := by
  apply unsat_of_learned_unsat (G := [conflict.blockingClause])
  · intro C hC
    exact (List.mem_singleton.mp hC) ▸ learned_valid
  · exact SAT.LRAT.check_sound (proof := [.add 4 [] [1, 2, 3]]) (by decide)

end Silmaril.Logic.Smt.DPLLT.Examples
