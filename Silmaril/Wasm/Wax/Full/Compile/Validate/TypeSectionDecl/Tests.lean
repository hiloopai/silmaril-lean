module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.TypeSectionDecl.Thms

/-! # The type section, with no Boolean subtyping: tests

Each section is decided by the production `checkTypes` (kernel-evaluated) and turned into, or
refuted as, `TypeSectionOkD` by `checkTypes_ok_iff_decl`:

* a struct with an immutable `(ref null struct)` field below one with `(ref null any)`:
  accepted (covariant depth, by `ValSub`);
* the same with both fields mutable: rejected (a mutable field is invariant, so it also needs
  `ValSub` from `any` back to `struct`);
* a continuation type over a function subtype, declared below the continuation type over its
  supertype: accepted, and its `cont` rule read as `DefSubD` (`contSub_defSub`);
* the same with the inner function types unrelated: rejected. -/

namespace Silmaril.Wasm.Wax.Full.Validate.TypeSectionDeclTests

open Silmaril.Wasm.Wax.Full.Target Silmaril.Wasm.Wax.Full.Validate

theorem ok_of_toBool {e : Except String Unit} (h : e.toBool = true) : e = .ok () := by
  cases e with
  | error _ => simp [Except.toBool] at h
  | ok u => rfl

theorem toBool_of_ok {e : Except String Unit} (h : e = .ok ()) : e.toBool = true := by
  subst h; rfl

/-! ## Field depth: covariant when immutable, invariant when mutable -/

/-- A one-field struct type with a nullable reference to `h`. -/
def refStruct (m : Bool) (h : HeapType Nat) (sup : Option Nat) : BSubType :=
  { typ := .struct #[(none, ⟨m, .value (.ref ⟨true, h⟩)⟩)], supertype := sup,
    final := false }

def depthTypes (m : Bool) : List BRecType :=
  [#[(none, refStruct m .any none)], #[(none, refStruct m .struct (some 0))]]

theorem immutable_depth : TypeSectionOkD (depthTypes false) :=
  (checkTypes_ok_iff_decl _).mp (ok_of_toBool (by decide +kernel))

theorem mutable_depth : ¬ TypeSectionOkD (depthTypes true) := fun h =>
  absurd (toBool_of_ok ((checkTypes_ok_iff_decl _).mpr h)) (by decide +kernel)

/-! ## Continuation supertypes: the wrapped function types must match -/

/-- `[] → []` with an optional supertype. -/
def fnT (sup : Option Nat) : BSubType :=
  { typ := .func ⟨#[], #[]⟩, supertype := sup, final := false }
/-- `[i32] → []`, with no supertype: not equivalent to `fnT none`, and not below it. -/
def fnI32 : BSubType :=
  { typ := .func ⟨#[(none, .i32)], #[]⟩, supertype := none, final := false }
def contT (f : Nat) (sup : Option Nat) : BSubType :=
  { typ := .cont f, supertype := sup, final := false }

/-- `0`: a function type; `1`: `cont 0`; `2`: a function type, declared below `0` when
`related` and otherwise unrelated to it (`fnI32`); `3`: `cont 2`, declared below `1`. -/
def contTypes (related : Bool) : List BRecType :=
  [#[(none, fnT none)], #[(none, contT 0 none)],
    #[(none, if related then fnT (some 0) else fnI32)], #[(none, contT 2 (some 1))]]

theorem contSub_ok : TypeSectionOkD (contTypes true) :=
  (checkTypes_ok_iff_decl _).mp (ok_of_toBool (by decide +kernel))

/-- In the accepted section, the `cont` rule of type 3 is the declared-supertype path from the
inner function type 2 to type 0. -/
theorem contSub_defSub : DefSubD (TypeEnv.ofGroups (contTypes true)) 2 0 := by
  obtain ⟨-, -, -, -, -, -, h3, -, -⟩ := contSub_ok
  obtain ⟨t, ht, -, hc, -⟩ := (h3 0 (by decide +kernel)).superExt 1 (by decide +kernel)
  have h1 : (TypeEnv.ofGroups (contTypes true)).types[1]? = some (contT 0 none) := by
    decide +kernel
  rw [h1, Option.some.injEq] at ht
  subst ht
  have he : ∀ h, ((eraseRec #[(none, contT 2 (some 1))])[0]'h).2.typ = .cont 2 :=
    by decide +kernel
  rw [he] at hc
  exact hc

theorem contSub_unrelated : ¬ TypeSectionOkD (contTypes false) := fun h =>
  absurd (toBool_of_ok ((checkTypes_ok_iff_decl _).mpr h)) (by decide +kernel)

end Silmaril.Wasm.Wax.Full.Validate.TypeSectionDeclTests
