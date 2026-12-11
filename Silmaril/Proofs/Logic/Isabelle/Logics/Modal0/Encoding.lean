module

public import Silmaril.Logic.Isabelle.Logics.Modal0.Encoding

public section

namespace Silmaril.Proofs.Logic.Isabelle.Logics.Modal0

open Silmaril.Logic.Isabelle.Logics.Modal0 Encode

private theorem put_eq (x y t u : Nat) : put x t = put y u ↔ x = y ∧ t = u := by
  induction x generalizing y with
  | zero => cases y <;> simp [put] <;> omega
  | succ x ih =>
    cases y with
    | zero => simp [put]; omega
    | succ y => simp only [put, Nat.succ.injEq, ← ih y]; omega

theorem formula_eq (x y : Formula) (t u : Nat) :
    formula x t = formula y u ↔ x = y ∧ t = u := by
  induction x generalizing y t u <;> cases y <;> simp [formula, put_eq, *, and_assoc]

private theorem context_eq (x y : Context) (t u : Nat) :
    context x t = context y u ↔ x = y ∧ t = u := by
  induction x generalizing y t u <;> cases y <;>
    simp [context, put_eq, formula_eq, *, and_assoc]

theorem injective : Function.Injective Encode.judgment := by
  intro x y
  cases x <;> cases y <;> (repeat' cases_type Side) <;>
    simp [Encode.judgment, put_eq, context_eq]

end Silmaril.Proofs.Logic.Isabelle.Logics.Modal0
