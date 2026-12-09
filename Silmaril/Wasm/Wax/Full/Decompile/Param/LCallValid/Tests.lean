module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LCallValid.Thms

/-! # Checks: resolution and Wax's validator on the `LCall` family

* **Accepted:** in `good`, `f_0` has one declared local, `x_2`:
  `x_2 := x_0 + f_1(x_1, 7); return x_2 * x_0`. `f_1` is `return x_0 - f_0(x_1, x_0)`. Both are
  `i32`, mutually recursive, and have distinct names.
* **Rejected, duplicate exports:** `dup` is `good` with both functions named `"run"`.
* **Rejected, cross-width call:** in `bad`, `f_0 : (i32, i32) → i32` writes `x_2` from a call
  to `f_1 : (i64, i64) → i64`. The call index is below the function count, so it **resolves**,
  but it is not typed, and production `checkModule` rejects the payload for either value of the
  custom descriptors flag (`decide +kernel` on the production checker, not on the theorems).
  This is a single negative fixture, not a general converse: no theorem says every untyped
  family is rejected.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.LCallValidTests

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Validate
open Silmaril.Wasm.Wax.Full.Decompile.Param

/-- `x_2 := x_0 + f_j(x_1, 7); return x_2 * x_0`, at width `t`. -/
def g (t : Silmaril.Wasm.IntType) (j : Nat) : LCFn where
  t := t
  nl := 1
  ws := [(2, .bin .add (.local 0) (.call j (.local 1) (.lit 7)))]
  e := .bin .mul (.local 2) (.local 0)
  bounded := by decide

/-- `return x_0 - f_j(x_1, x_0)`, at width `t`, with no declared locals. -/
def h (t : Silmaril.Wasm.IntType) (j : Nat) : LCFn where
  t := t
  nl := 0
  ws := []
  e := .bin .sub (.local 0) (.call j (.local 1) (.local 0))
  bounded := by decide

def good : List (String × LCFn) := [("f", g .i32 1), ("g", h .i32 0)]
def dup : List (String × LCFn) := [("run", g .i32 1), ("run", h .i32 0)]
def bad : List (String × LCFn) := [("f", g .i32 1), ("g", h .i64 0)]

theorem typed_good : LCTyped good := (lcTyped_iff _).2 (by decide)
theorem typed_dup : LCTyped dup := (lcTyped_iff _).2 (by decide)
theorem not_typed_bad : ¬ LCTyped bad := by rw [lcTyped_iff]; decide

/-- `good` resolves to `lcOutput good` and validates. -/
example (cd : Bool) : Resolve.module_ {} (multiLowered (lcFns good)) = .ok (lcOutput good) ∧
    Pipeline.validate cd (lcOutput good) = .ok () :=
  resolve_validate_lcFns good typed_good (by decide) cd

/-- `dup` resolves, and validation fails. -/
example (cd : Bool) : Pipeline.validate cd (lcOutput dup) ≠ .ok () := fun h =>
  absurd ((validate_lcOutput dup typed_dup cd).1 h) (by decide)

/-- **Independent check of acceptance**: production `checkModule` evaluated by the kernel on
`good`'s payload, for both values of the flag. -/
theorem accept_good (cd : Bool) : checkModule (lcPayload good) cd = .ok := by
  cases cd <;> decide +kernel

/-- `bad` resolves: its call index is below the function count. -/
theorem resolve_bad : Resolve.module_ {} (multiLowered (lcFns bad)) = .ok (lcOutput bad) :=
  resolve_lcFns bad fun p hp => by
    simp only [bad, List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl <;> decide

/-- Whether the validator's verdict is `ok`. -/
def accepted (v : ModVerdict) : Bool := match v with | .ok => true | _ => false

/-- **`bad` is rejected** by production `checkModule`, for either value of the custom
descriptors flag `cd`. -/
theorem reject_bad (cd : Bool) : accepted (checkModule (lcPayload bad) cd) = false := by
  cases cd <;> decide +kernel

/-- So production validation of `bad`'s resolved output fails. -/
example (cd : Bool) : Pipeline.validate cd (lcOutput bad) ≠ .ok () := by
  intro hv
  have h := reject_bad cd
  revert hv h
  simp only [Pipeline.validate, lcOutput]
  cases checkModule (lcPayload bad) cd <;> simp [accepted]

end Silmaril.Wasm.Wax.Full.Decompile.Param.LCallValidTests
