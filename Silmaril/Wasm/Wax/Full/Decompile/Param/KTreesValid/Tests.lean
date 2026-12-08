module

import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesValid.Thms

/-! # Wax's validator on resolved `KTree` modules: positive and negative checks

* `good`: two mutually recursive `i32` functions with distinct export names. It is typed, so
  it resolves and validates.
* `dup`: the same functions, both exported as `"run"`. It is typed and resolves, but
  validation fails.
* `bad`: an `i32` function calls an `i64` function. The call index is below the function count,
  so the module **resolves**, but the call is ill typed (`¬ KTreesTyped bad`), and the
  validator **rejects** the resolved payload. A kernel check on the explicit resolved payload
  shows this. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesValidTests

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param Silmaril.Wasm.Wax.Full.Validate

/-- `f_0(x_0, x_1) = f_1(x_0, 7)` and `f_1(x_0, x_1) = x_0 + f_0(x_1, x_0)`, both `i32`. -/
abbrev good : List (String × KFn) :=
  [("a", ⟨.i32, .call 1 (.param 0) (.lit 7)⟩),
   ("b", ⟨.i32, .bin .add (.param 0) (.call 0 (.param 1) (.param 0))⟩)]

abbrev dup : List (String × KFn) := good.map fun p => ("run", p.2)

theorem typed_good : KTreesTyped good := by
  intro p hp
  simp only [good, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> exact (kTreeTyped_iff _).2 rfl

theorem typed_dup : KTreesTyped dup := by
  intro p hp
  simp only [dup, good, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false] at hp
  rcases hp with rfl | rfl <;> exact (kTreeTyped_iff _).2 rfl

/-- **Accepted**: `good` resolves, and production validation succeeds. -/
example (cd : Bool) :
    ∃ o, Resolve.module_ {} (ktreesLowered good) = .ok o ∧ Pipeline.validate cd o = .ok () :=
  resolve_validate_ktrees good typed_good (by decide) cd

/-- **Rejected, duplicate exports**: `dup` resolves, and its validation fails. -/
example (cd : Bool) {o : Target.Output} (ho : Resolve.module_ {} (ktreesLowered dup) = .ok o) :
    Pipeline.validate cd o ≠ .ok () := by
  rw [Ne, validate_ktrees_iff dup typed_dup cd ho]
  decide

example : ∃ o, Resolve.module_ {} (ktreesLowered dup) = .ok o :=
  resolve_ktreesLowered_typed dup typed_dup

/-! ## A call across signatures -/

/-- `f_0 : (i32, i32) → i32` calls `f_1 : (i64, i64) → i64`. -/
abbrev bad : List (String × KFn) :=
  [("a", ⟨.i32, .call 1 (.param 0) (.param 1)⟩), ("b", ⟨.i64, .param 0⟩)]

/-- The call is ill typed: the callee's signature is not the caller's. -/
theorem not_typed_bad : ¬ KTreesTyped bad := fun h => by
  have := (kTreeTyped_iff _).1 (h _ (List.mem_cons_self ..))
  exact absurd this (by decide)

abbrev lg (k : Nat) : Target.TInstr := .localGet (.id (Convert.localName k))

/-- The resolved bodies, by width. -/
abbrev R (f : MFn) : List Target.BInstr :=
  match f.t with
  | .i32 => [.localGet 0] ++ [.localGet 1] ++ [.call 1]
  | .i64 => [.localGet 0]

/-- **`bad` resolves**: the call index `1` is below the function count. -/
theorem resolve_bad :
    Resolve.module_ {} (ktreesLowered bad) =
      .ok (multiOutput (bad.map fun p => (p.1, kmfn p.2)) R) := by
  rw [ktreesLowered_eq_multi]
  refine resolve_multiLowered_output _ R fun p hp => ?_
  simp only [bad, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false] at hp
  rcases hp with rfl | rfl
  · exact .append (.append (.ofL (.localGet (by decide))) (.ofL (.localGet (by decide))))
      (.call (by decide))
  · exact .ofL (.localGet (by decide))

/-- The validator's verdict is not `ok`. -/
def accepted (v : ModVerdict) : Bool := match v with | .ok => true | _ => false

/-- **`bad` is rejected**: the validator does not accept its resolved payload, for either value
of the custom descriptors flag `cd`. -/
theorem reject_bad (cd : Bool) :
    accepted (checkModule (multiPayload (bad.map fun p => (p.1, kmfn p.2)) R) cd) = false := by
  cases cd <;> decide +kernel

/-- So production validation of `bad`'s resolved output fails. -/
example (cd : Bool) {o : Target.Output} (ho : Resolve.module_ {} (ktreesLowered bad) = .ok o) :
    Pipeline.validate cd o ≠ .ok () := by
  rw [resolve_bad] at ho
  cases ho
  have h := reject_bad cd
  intro hv
  simp only [Pipeline.validate, multiOutput_payload] at hv
  split at hv <;> simp_all [accepted]

end Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesValidTests
