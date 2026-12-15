module

public import Silmaril.Machine.MachineIR.LambdaSSA
import Silmaril.SSA.Isotope.LambdaSSA.Thms

public section
namespace Silmaril.Proofs.Machine.MachineIR
open Silmaril.Machine.MachineIR
open Silmaril.Machine.MachineIR.SSA
open Silmaril.Isotope (Value)
open Silmaril.Isotope.LambdaSSA
open Silmaril.Isotope.LambdaSSA.Semantics (Env extend InstrDeterministic)

theorem dispatch_typed (table : Table) (Γ : List (Silmaril.Ty Base)) :
    Tm.HasType (inputTy :: Γ) (dispatch table) outputTy := by
  induction table generalizing Γ with
  | nil => exact .op (.var rfl)
  | cons head rest ih =>
    obtain ⟨pc, row⟩ := head
    exact .case (A := inputTy) (B := inputTy) (.op (.var rfl)) (.op (.var rfl)) (ih _)

theorem program_typed (table : Table) (k : Nat) (Γ : List (Silmaril.Ty Base)) :
    Tm.HasType (inputTy :: Γ) (program table k) outputTy := by
  induction k generalizing Γ with
  | zero => exact .inl (.var rfl)
  | succ k ih =>
    exact .case (A := inputTy) (B := .base .failure) (dispatch_typed table Γ) (ih _)
      (.inr (.var rfl))

private theorem atom_eval (op : Atom) (env : Env Datum) (s : State) (h : env 0 = .atom (.state s)) :
    Semantics.Tm.Eval instr env (.op op (.var 0)) () (applyAtom op s) () :=
  .op (.var_of_eq h) ⟨s, rfl, rfl⟩

private theorem dispatch_eval (table : Table) (env : Env Datum) (s : State)
    (h : env 0 = .atom (.state s)) :
    Semantics.Tm.Eval instr env (dispatch table) () (result (checkedStep (lookup table) s)) () := by
  induction table generalizing env with
  | nil => exact atom_eval .miss env s h
  | cons head rest ih =>
    obtain ⟨pc, row⟩ := head
    have ht := atom_eval (.test pc) env s h
    by_cases he : s.cpu.core.rip = pc
    · simp only [applyAtom, ite_eq_left he] at ht
      apply Semantics.Tm.Eval.case_inl ht
      simpa only [applyAtom, checkedStep, checkedWith, lookup, ite_eq_left he] using
        atom_eval (.execute row) (extend env (.atom (.state s))) s rfl
    · simp only [applyAtom, ite_eq_right he] at ht
      apply Semantics.Tm.Eval.case_inr ht
      simpa only [checkedStep, checkedWith, lookup, ite_eq_right he] using ih (extend env (.atom (.state s))) rfl

private theorem program_eval (table : Table) (k : Nat) (env : Env Datum) (s : State)
    (h : env 0 = .atom (.state s)) :
    Semantics.Tm.Eval instr env (program table k) ()
      (result (run (checkedStep (lookup table)) k s)) () := by
  induction k generalizing env s with
  | zero => exact .inl (.var_of_eq h)
  | succ k ih =>
    have ht := dispatch_eval table env s h
    rw [program, run]
    cases hs : checkedStep (lookup table) s with
    | error r =>
      rw [hs] at ht
      exact .case_inr ht (.inr .var)
    | ok r =>
      rw [hs] at ht
      cases r with
      | error f => exact .case_inr ht (.inr .var)
      | ok t => exact .case_inl ht (ih _ t rfl)

private theorem deterministic : InstrDeterministic instr := by
  rintro op a _ b _ c _ ⟨s, rfl, rfl⟩ ⟨t, ht, rfl⟩
  cases ht
  exact ⟨rfl, rfl⟩

theorem program_iff (table : Table) (k : Nat) (env : Env Datum) (s : State)
    (h : env 0 = .atom (.state s)) (v : Value Datum) :
    Semantics.Tm.Eval instr env (program table k) () v () ↔
      v = result (run (checkedStep (lookup table)) k s) := by
  have hex := program_eval table k env s h
  exact ⟨fun hv => (hv.deterministic deterministic hex).1, fun e => e.symm ▸ hex⟩

end Silmaril.Proofs.Machine.MachineIR
