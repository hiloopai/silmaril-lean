module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.CanonDecl.Thms

/-! # Iso-recursive type equality, declaratively: tests

Each section passes `checkTypes` (kernel-evaluated); the production `eqv` (kernel-evaluated)
is then turned into, or refutes, `TypeEq` by `eqv_iff_typeEq_of_checkTypes`:

* two identical groups: equal;
* two groups that differ only in member and parameter names: equal;
* two groups that differ in a parameter type: not equal;
* two identical members of one group, at different positions: not equal;
* a one-member group and a two-member group with an identical first member: not equal;
* two struct types referring to distinct but equal earlier types: equal; referring to
  unequal earlier types: not equal;
* two self-referential struct groups: equal (references into the own group compare by
  position);
* two size-2 mutually recursive groups (each member refers to the other): equal at both
  positions; against a size-2 group whose members refer to themselves (same shapes, changed
  in-group target positions): not equal;
* an index past the end of the section: not equal, even to itself. -/

namespace Silmaril.Wasm.Wax.Full.Validate.CanonDeclTests

open Silmaril.Wasm.Wax.Full.Target Silmaril.Wasm.Wax.Full.Validate

theorem ok_of_toBool {e : Except String Unit} (h : e.toBool = true) : e = .ok () := by
  cases e with
  | error _ => simp [Except.toBool] at h
  | ok u => rfl

/-- A final function type `params → []`. -/
def fn (params : Array (Option String × BValType)) : BSubType :=
  { typ := .func ⟨params, #[]⟩, supertype := none, final := true }

/-- A final struct type with one immutable `(ref null h)` field. -/
def st (h : HeapType Nat) : BSubType :=
  { typ := .struct #[(none, ⟨false, .value (.ref ⟨true, h⟩)⟩)], supertype := none,
    final := true }

def same : List BRecType := [#[(none, fn #[])], #[(none, fn #[])]]
def named : List BRecType :=
  [#[(some "a", fn #[(some "p", .i32)])], #[(none, fn #[(none, .i32)])]]
def field : List BRecType := [#[(none, fn #[(none, .i32)])], #[(none, fn #[(none, .i64)])]]
def pos : List BRecType := [#[(none, fn #[]), (none, fn #[])]]
def size : List BRecType := [#[(none, fn #[])], #[(none, fn #[]), (none, fn #[])]]
def earlier : List BRecType :=
  [#[(none, fn #[])], #[(none, fn #[])], #[(none, st (.type 0))], #[(none, st (.type 1))]]
def earlierNe : List BRecType :=
  [#[(none, fn #[(none, .i32)])], #[(none, fn #[])], #[(none, st (.type 0))],
    #[(none, st (.type 1))]]
def selfRef : List BRecType := [#[(none, st (.type 0))], #[(none, st (.type 1))]]
/-- Groups `{0 ↦ 1, 1 ↦ 0}` and `{2 ↦ 3, 3 ↦ 2}`. -/
def mrec : List BRecType :=
  [#[(none, st (.type 1)), (none, st (.type 0))], #[(none, st (.type 3)), (none, st (.type 2))]]
/-- Groups `{0 ↦ 1, 1 ↦ 0}` and `{2 ↦ 2, 3 ↦ 3}`. -/
def mrecNe : List BRecType :=
  [#[(none, st (.type 1)), (none, st (.type 0))], #[(none, st (.type 2)), (none, st (.type 3))]]

theorem same_ok : checkTypes same = .ok () := ok_of_toBool (by decide +kernel)
theorem named_ok : checkTypes named = .ok () := ok_of_toBool (by decide +kernel)
theorem field_ok : checkTypes field = .ok () := ok_of_toBool (by decide +kernel)
theorem pos_ok : checkTypes pos = .ok () := ok_of_toBool (by decide +kernel)
theorem size_ok : checkTypes size = .ok () := ok_of_toBool (by decide +kernel)
theorem earlier_ok : checkTypes earlier = .ok () := ok_of_toBool (by decide +kernel)
theorem earlierNe_ok : checkTypes earlierNe = .ok () := ok_of_toBool (by decide +kernel)
theorem selfRef_ok : checkTypes selfRef = .ok () := ok_of_toBool (by decide +kernel)
theorem mrec_ok : checkTypes mrec = .ok () := ok_of_toBool (by decide +kernel)
theorem mrecNe_ok : checkTypes mrecNe = .ok () := ok_of_toBool (by decide +kernel)

example : TypeEq same 0 1 := (eqv_iff_typeEq_of_checkTypes same_ok 0 1).mp (by decide +kernel)
example : TypeEq named 0 1 :=
  (eqv_iff_typeEq_of_checkTypes named_ok 0 1).mp (by decide +kernel)
example : ¬ TypeEq field 0 1 := fun h =>
  absurd ((eqv_iff_typeEq_of_checkTypes field_ok 0 1).mpr h) (by decide +kernel)
example : ¬ TypeEq pos 0 1 := fun h =>
  absurd ((eqv_iff_typeEq_of_checkTypes pos_ok 0 1).mpr h) (by decide +kernel)
example : ¬ TypeEq size 0 1 := fun h =>
  absurd ((eqv_iff_typeEq_of_checkTypes size_ok 0 1).mpr h) (by decide +kernel)
example : TypeEq earlier 2 3 :=
  (eqv_iff_typeEq_of_checkTypes earlier_ok 2 3).mp (by decide +kernel)
example : ¬ TypeEq earlierNe 2 3 := fun h =>
  absurd ((eqv_iff_typeEq_of_checkTypes earlierNe_ok 2 3).mpr h) (by decide +kernel)
example : TypeEq selfRef 0 1 :=
  (eqv_iff_typeEq_of_checkTypes selfRef_ok 0 1).mp (by decide +kernel)
example : TypeEq mrec 0 2 :=
  (eqv_iff_typeEq_of_checkTypes mrec_ok 0 2).mp (by decide +kernel)
example : TypeEq mrec 1 3 :=
  (eqv_iff_typeEq_of_checkTypes mrec_ok 1 3).mp (by decide +kernel)
example : ¬ TypeEq mrec 0 3 := fun h =>
  absurd ((eqv_iff_typeEq_of_checkTypes mrec_ok 0 3).mpr h) (by decide +kernel)
example : ¬ TypeEq mrecNe 0 2 := fun h =>
  absurd ((eqv_iff_typeEq_of_checkTypes mrecNe_ok 0 2).mpr h) (by decide +kernel)
example : ¬ TypeEq mrecNe 1 3 := fun h =>
  absurd ((eqv_iff_typeEq_of_checkTypes mrecNe_ok 1 3).mpr h) (by decide +kernel)
example : ¬ TypeEq mrec 4 4 := fun h =>
  absurd ((eqv_iff_typeEq_of_checkTypes mrec_ok 4 4).mpr h) (by decide +kernel)
example : ¬ TypeEq mrec 0 4 := fun h =>
  absurd ((eqv_iff_typeEq_of_checkTypes mrec_ok 0 4).mpr h) (by decide +kernel)

end Silmaril.Wasm.Wax.Full.Validate.CanonDeclTests
