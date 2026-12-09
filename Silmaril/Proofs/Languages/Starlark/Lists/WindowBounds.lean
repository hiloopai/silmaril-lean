module

public import Silmaril.Languages.Starlark.Lists.Operational.Defs

public section

namespace Silmaril.Proofs.Languages.Starlark.Lists

open Silmaril.Languages.Starlark.Lists

private theorem bound_eq {typeError : Value → Error} {overflow : Int → Error} {length default : Nat}
    {value : Option Value} {out : Except Error Nat}
    (ran : WindowBounds typeError overflow length default value out) :
    checkedWindowBound typeError overflow length default value = out := by
  cases ran with
  | omitted | noneValue => rfl
  | @invalid value notNone notInt =>
    cases value with
    | scalar scalar =>
      cases scalar <;> first | exact (notNone rfl).elim | exact (notInt _ rfl).elim | rfl
    | _ => rfl
  | overflow outside => simp [checkedWindowBound, outside]
  | valid fits => simp [checkedWindowBound, fits]

private theorem bound_run (typeError : Value → Error) (overflow : Int → Error)
    (length default : Nat) (value : Option Value) :
    WindowBounds typeError overflow length default value (checkedWindowBound typeError overflow length default value) := by
  cases value with
  | none => exact .omitted
  | some value =>
    cases value with
    | scalar scalar =>
      cases scalar with
      | none => exact .noneValue
      | int n =>
        by_cases fits : -2147483648 ≤ n ∧ n ≤ 2147483647
        · simpa only [checkedWindowBound, ite_eq_left fits] using
            (WindowBounds.valid (typeError := typeError) (overflow := overflow) (length := length) (default := default) fits)
        · simpa only [checkedWindowBound, ite_eq_right fits] using
            (WindowBounds.overflow (typeError := typeError) (overflow := overflow) (length := length) (default := default) fits)
      | _ => exact .invalid (by intro same; cases same) (by intro _ same; cases same)
    | _ => exact .invalid (by intro same; cases same) (by intro _ same; cases same)

theorem windowBounds_iff_checkedWindowBound (typeError : Value → Error) (overflow : Int → Error)
    (length default : Nat) (value : Option Value) (out : Except Error Nat) :
    WindowBounds typeError overflow length default value out ↔ checkedWindowBound typeError overflow length default value = out :=
  ⟨bound_eq, fun eq => eq ▸ bound_run typeError overflow length default value⟩

end Silmaril.Proofs.Languages.Starlark.Lists
