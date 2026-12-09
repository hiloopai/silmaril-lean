module

import Silmaril.Logic.Smt.DPLLT.Clausification.Direct.Thms
import Silmaril.Logic.SAT.LRAT.Thms
import Silmaril.Logic.Reduction.Thms

/-! Kernel-checked goldens for the direct encoder: every gate kind, atom sharing by structural
identity, and a propositional refutation through `Direct.unsatReduction`. -/

namespace Silmaril.Logic.Smt.DPLLT.Clausification.Direct.Tests

open Uflia (SortCode)

inductive Symbol : (n : Nat) → (Fin n → SortCode Empty) → SortCode Empty → Type where
  | x : Symbol 0 Fin.elim0 .int
  | flag : Symbol 0 Fin.elim0 .bool

def Symbol.code {n inputs output} : Symbol n inputs output → Nat
  | .x => 0
  | .flag => 1

def signature : Uflia.Signature Empty := ⟨Symbol⟩

abbrev Formula := Uflia.Formula signature

def x : Uflia.Term signature .int := .app (.uf Symbol.x) (fun i => i.elim0)
def flag : Formula := .app (.uf Symbol.flag) (fun i => i.elim0)
def belowZero : Formula := .app .lt (Fin.cases x (fun _ => Uflia.Term.integer 0))

def mkNot (p : Formula) : Formula := .app .not (fun _ => p)
def mkAnd (p q : Formula) : Formula := .app .and (Fin.cases p (fun _ => q))
def mkEq (p q : Formula) : Formula := .app (.eq .bool) (Fin.cases p (fun _ => q))
def mkIf (c p q : Formula) : Formula :=
  .app (.ite .bool) (Fin.cases c (Fin.cases p (fun _ => q)))

def symbols : Uflia.SymbolTest signature :=
  ⟨fun f g => Symbol.code f == Symbol.code g, fun {_ _ _ _ _ _ f g} h => by
    cases f <;> cases g <;> simp [Symbol.code] at h ⊢ <;> exact .rfl⟩

def test : AtomTest signature := .structural symbols

/-- `(if flag then true else flag) = ¬flag`: Boolean `ite`, `=`, a literal and negation. -/
def contradiction : Uflia.Problem signature :=
  [mkEq (mkIf flag (Uflia.Term.boolean true) flag) (mkNot flag)]

/-- `flag` is variable 1; gates `true`, `ite` and `=` are 2, 3 and 4. -/
theorem contradiction_cnf : (encode (some test) contradiction).cnf =
    [[2], [-3, -1, 2], [-3, 1, 1], [3, -1, -2], [3, 1, -1],
      [-4, -3, -1], [-4, 3, 1], [4, 3, -1], [4, -3, 1], [4]] := by
  decide +kernel

/-- Without an atom test, each occurrence of `flag` is a separate variable. -/
example : (encode none contradiction).atoms.formulas.size = 3 := by decide +kernel
example : (encode (some test) contradiction).atoms.formulas.size = 1 := by decide +kernel
/-- `SymbolTest.none` matches interpreted structure only, so UF constants are not shared. -/
example : (encode (some (.structural .none)) contradiction).atoms.formulas.size = 3 := by
  decide +kernel

/-- `flag` (from the `=` unit, its definition and the `ite` definition), then a conflict. -/
def proof : List SAT.LRAT.Step := [.add 11 [1] [10, 7, 3], .add 12 [] [11, 10, 1, 4, 6]]

theorem proof_checks : SAT.LRAT.check (encode (some test) contradiction).cnf proof = true := by
  decide +kernel

theorem contradiction_unsat : contradiction.Unsat := by
  apply (unsatReduction (some test)).certifyChecked ⟨SAT.LRAT.check, SAT.LRAT.check_sound⟩
  intro F hF
  exact ⟨proof, (Set.mem_singleton_iff.mp hF) ▸ proof_checks⟩

/-- Unshared, the CNF is satisfiable and the same proof is rejected. -/
example : SAT.LRAT.check (encode none contradiction).cnf proof = false := by decide +kernel

/-- `x < 0 ∧ ¬(x < 0)`: the two occurrences of the comparison are one atom, structurally. -/
theorem shared_comparison :
    (encode (some test) [mkAnd belowZero (mkNot belowZero)]).cnf =
      [[-2, 1], [-2, -1], [2, -1, 1], [2]] := by
  decide +kernel

end Silmaril.Logic.Smt.DPLLT.Clausification.Direct.Tests
