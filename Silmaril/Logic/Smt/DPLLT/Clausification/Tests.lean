module

import Silmaril.Logic.Smt.DPLLT.Clausification.Thms
import Silmaril.Logic.Smt.DPLLT.Thms
import Silmaril.Logic.SAT.LRAT.Thms
import Silmaril.Logic.Reduction.Thms
meta import Silmaril.Logic.Smt.DPLLT.Clausification.Defs
meta import Silmaril.Logic.SAT.LRAT.Defs

/-! Checked examples of model extension and refutation lifting, with executable
goldens for the generated DIMACS and the accepted LRAT evidence. -/

namespace Silmaril.Logic.Smt.DPLLT.Clausification.Tests

open Uflia (SortCode)

inductive Symbol : (n : Nat) → (Fin n → SortCode Empty) → SortCode Empty → Type where
  | x : Symbol 0 Fin.elim0 .int
  | flag : Symbol 0 Fin.elim0 .bool

def signature : Uflia.Signature Empty := ⟨Symbol⟩

abbrev Formula := Uflia.Formula signature

def x : Uflia.Term signature .int := .app (.uf Symbol.x) (fun i => i.elim0)
def flag : Formula := .app (.uf Symbol.flag) (fun i => i.elim0)

def belowZero : Formula := .app .lt (Fin.cases x (fun _ => Uflia.Term.integer 0))
def atLeastZero : Formula := .app .le (Fin.cases (Uflia.Term.integer 0) (fun _ => x))

def mkNot (p : Formula) : Formula := .app .not (fun _ => p)
def mkOr (p q : Formula) : Formula := .app .or (Fin.cases p (fun _ => q))
def mkEq (p q : Formula) : Formula := .app (.eq .bool) (Fin.cases p (fun _ => q))
def mkIf (c p q : Formula) : Formula :=
  .app (.ite .bool) (Fin.cases c (Fin.cases p (fun _ => q)))

def model (value : Int) (b : Bool) : Uflia.Model signature :=
  ⟨Uflia.Carriers.trivial Empty, fun symbol _ =>
    match symbol with
    | .x => value
    | .flag => b⟩

/-- `¬(¬(x < 0) ∨ ¬(0 ≤ x))` gives a Boolean model but no theory model. -/
def incompatible : Uflia.Problem signature := [mkNot (mkOr (mkNot belowZero) (mkNot atLeastZero))]
def incompat : Skeleton signature := skeleton incompatible

/-- At least one of the comparisons holds at zero, and the Boolean branches disagree. -/
def satisfiable : Uflia.Problem signature :=
  [mkNot (mkEq (mkIf belowZero (Uflia.Term.boolean true) atLeastZero) (Uflia.Term.boolean false))]

def satInput : Skeleton signature := skeleton satisfiable
def satWitness : Assignment := fun i => decide (i = 2)

private theorem satModel_holds : satisfiable.Holds (model 0 false) := by
  intro p hp
  have hp' := List.mem_singleton.mp hp
  subst p
  have hIf : (model 0 false).eval (mkIf belowZero (Uflia.Term.boolean true) atLeastZero) = true := by
    change @ite Bool (decide ((0 : Int) < 0) = true) (Classical.propDecidable _)
      true (decide ((0 : Int) ≤ 0)) = true
    rw [ite_eq_right (by decide)]
    rfl
  change Bool.not (@decide
    ((model 0 false).eval (mkIf belowZero (Uflia.Term.boolean true) atLeastZero) = false)
    (Classical.propDecidable _)) = true
  rw [hIf]
  simp

theorem ground_sat : satisfiable.Sat := ⟨model 0 false, satModel_holds⟩

/-- The source witness gives a checked Boolean witness through the canonical extension. -/
theorem ground_sat_extension :
    satInput.cnf.eval (satInput.extend (project satInput.atoms (model 0 false))) = true :=
  (holds_iff_eval_extend (Γ := satisfiable) (test := none) (project_realizes satInput.atoms _)).1
    satModel_holds

#guard !(satInput.cnf.eval satWitness)
#guard satInput.cnf.eval (satInput.extend satWitness)

/-- Project a mixed Boolean trail to the existing theory oracle's signed assumptions. -/
def conflict : Trail incompat.atoms := incompat.projectTrail [6, 1, 2]

theorem conflict_inconsistent (M : Uflia.Model signature) : ¬ conflict.Holds M := by
  intro h
  let i : Literal incompat.atoms := ⟨⟨0, by decide⟩, true⟩
  let j : Literal incompat.atoms := ⟨⟨1, by decide⟩, true⟩
  have hi := h i List.mem_cons_self
  have hj := h j (List.mem_cons_of_mem _ List.mem_cons_self)
  change decide (M.eval x < (0 : Int)) = true at hi
  change decide ((0 : Int) ≤ M.eval x) = true at hj
  exact (Int.not_lt.mpr (of_decide_eq_true hj)) (of_decide_eq_true hi)

theorem ground_unsat : incompatible.Unsat := by
  rintro ⟨M, h⟩
  have he := h _ List.mem_cons_self
  change !(!(decide (M.eval x < (0 : Int))) || !(decide ((0 : Int) ≤ M.eval x))) = true at he
  have both (a b : Bool) : (!(!a || !b)) = true → a = true ∧ b = true := by
    cases a <;> cases b <;> decide
  obtain ⟨hlt, hle⟩ := both _ _ he
  exact (Int.not_lt.mpr (of_decide_eq_true hle)) (of_decide_eq_true hlt)

def learnedInput : SAT.CNF := incompat.cnf ++ abstract incompat.atoms [conflict.blockingClause]
def learnedProof : List SAT.LRAT.Step := [.add 6 [] [4, 1, 2, 5]]

/-- An accepted refutation of the generated CNF and the checked conflict certifies the source. -/
theorem ground_unsat_from_check (h : SAT.LRAT.check learnedInput learnedProof = true) : incompatible.Unsat :=
  unsat_of_learned_unsat (Γ := incompatible) (test := none) (G := [conflict.blockingClause])
    (fun _ h => (List.mem_singleton.mp h) ▸ (valid_blockingClause_iff conflict).2 conflict_inconsistent)
    (SAT.LRAT.check_sound h)

-- The gate is variable 6, and both theory variables are true in the relaxed CNF.
#guard SAT.Dimacs.write incompat.cnf == [-6, 1, 0, -6, 2, 0, 6, -1, -2, 0, 6, 0]
#guard incompat.cnf.eval (fun _ => true)
#guard conflict.map (abstractLiteral incompat.atoms) == [1, 2]
#guard SAT.LRAT.check learnedInput learnedProof

private def isFlag {s : SortCode Empty} (p : Uflia.Term signature s) : Bool :=
  match p with
  | .app (.uf .flag) _ => true
  | _ => false

private theorem eq_flag (p : Formula) (h : isFlag p = true) : p = flag := by
  suffices ∀ {s : SortCode Empty} (p : Uflia.Term signature s) (hs : s = .bool),
      isFlag p = true → cast (congrArg (Uflia.Term signature) hs) p = flag from this p rfl h
  intro s p hs h
  cases p with
  | var i => exact i.elim0
  | app op args =>
    change Uflia.Operation signature _ _ _ at op
    cases op with
    | uf symbol =>
      change Symbol _ _ _ at symbol
      cases symbol with
      | x => cases hs
      | flag =>
        cases hs
        change (.app (.uf Symbol.flag) args : Formula) = flag
        congr 1
        funext i
        exact i.elim0
    | boolean | integer | add | sub | scale | le | lt | eq | not | and | or | ite =>
      simp [isFlag] at h

private def flagTest : AtomTest signature :=
  ⟨fun p q => isFlag p && isFlag q, fun h =>
    let ⟨hp, hq⟩ := Bool.and_eq_true_iff.mp h
    (eq_flag _ hp).trans (eq_flag _ hq).symm⟩

def contradiction : Uflia.Problem signature := [mkNot (mkOr flag (mkNot flag))]
def shared : Skeleton signature := skeleton contradiction (some flagTest)

#guard (skeleton contradiction).atoms.formulas.size == 2
#guard shared.atoms.formulas.size == 1
#guard shared.cnf == [[-2], [2]]

def propositionalProof : List SAT.LRAT.Step := [.add 3 [] [1, 2]]

theorem propositional_unsat_from_check
    (accepted : SAT.LRAT.check shared.cnf propositionalProof = true) : contradiction.Unsat := by
  let reduction := unsatReduction (some flagTest)
  let checker : SoundChecker SAT.CNF.Unsat (fun _ => List SAT.LRAT.Step) :=
    ⟨SAT.LRAT.check, SAT.LRAT.check_sound⟩
  apply reduction.certifyChecked checker
  intro F hF
  refine ⟨propositionalProof, ?_⟩
  change SAT.LRAT.check F propositionalProof = true
  rw [show F = shared.cnf from Set.mem_singleton_iff.mp hF]
  exact accepted

#guard SAT.LRAT.check shared.cnf propositionalProof
#guard (skeleton ([] : Uflia.Problem signature)).cnf == [[-1], [-1]]
#guard (skeleton [Uflia.Term.boolean (A := signature) false]).cnf == [[-1], [1]]

end Silmaril.Logic.Smt.DPLLT.Clausification.Tests
