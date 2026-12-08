module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.TypeDefs.Thms

/-! # Declarative type-definition rules: tests

Small type sections, checked by the production `checkTypeDefs` (kernel-evaluated) and
turned into, or refuted as, the declarative `TypeDefsOk` by `checkTypeDefs_ok_iff`. -/

namespace Silmaril.Wasm.Wax.Full.Validate.TypeDefsTests

open Target

/-- `[] → []`, open, optionally with a supertype. -/
def fnT (sup : Option Nat) (final : Bool) : BSubType :=
  { typ := .func ⟨#[], #[]⟩, supertype := sup, final := final }

/-- Two groups: an open function type, then a final subtype of it. -/
def good : List BRecType := [#[(none, fnT none false)], #[(none, fnT (some 0) true)]]

/-- A type that declares itself as its supertype. -/
def selfSuper : List BRecType := [#[(none, fnT (some 0) true)]]

/-- A continuation type that names a type after its recursion group. -/
def forwardRef : List BRecType :=
  [#[(none, { typ := .cont 1, supertype := none, final := true })], #[(none, fnT none true)]]

/-- A subtype of a final type. -/
def finalSuper : List BRecType := [#[(none, fnT none true)], #[(none, fnT (some 0) true)]]

theorem ok_of_toBool {e : Except String Unit} (h : e.toBool = true) : e = .ok () := by
  cases e <;> simp_all [Except.toBool]

theorem toBool_of_ok {e : Except String Unit} (h : e = .ok ()) : e.toBool = true := by
  subst h; rfl

theorem good_ok : TypeDefsOk good := checkTypeDefs_ok_iff.mp (ok_of_toBool (by decide +kernel))

theorem selfSuper_not : ¬ TypeDefsOk selfSuper := fun h => by
  have := toBool_of_ok (checkTypeDefs_ok_iff.mpr h)
  revert this; decide +kernel

theorem forwardRef_not : ¬ TypeDefsOk forwardRef := fun h => by
  have := toBool_of_ok (checkTypeDefs_ok_iff.mpr h)
  revert this; decide +kernel

theorem finalSuper_not : ¬ TypeDefsOk finalSuper := fun h => by
  have := toBool_of_ok (checkTypeDefs_ok_iff.mpr h)
  revert this; decide +kernel

/-- The rejections come from the rule each section breaks: `super` (the supertype is not
before the type), `bounded` (the index is after the group). -/
example : ¬ TypeDefOk (TypeEnv.ofGroups selfSuper) 1 0 (fnT (some 0) true) :=
  fun h => by have := (h.super 0 rfl).1; omega

example : ¬ TypeDefOk (TypeEnv.ofGroups forwardRef) 1 0
    { typ := .cont 1, supertype := none, final := true } :=
  fun h => by have := h.bounded 1 (by simp [subIdx]); omega

end Silmaril.Wasm.Wax.Full.Validate.TypeDefsTests
