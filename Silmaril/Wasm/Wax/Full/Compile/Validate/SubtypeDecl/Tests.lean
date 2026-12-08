module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.SubtypeDecl.Thms

/-! # Abstract and defined-type subtyping, declaratively: tests

Kernel-evaluated production checks (`absSub`, `defSub`, `checkTypes`), turned into or
refuted as the declarative judgements; and the executable counterexample to dropping
`Descends`. -/

namespace Silmaril.Wasm.Wax.Full.Validate.SubtypeDeclTests

open Silmaril.Wasm.Wax.Full.Target Silmaril.Wasm.Wax.Full.Validate

/-! ## Abstract heap types -/

example : AbsSub .i31 .any := absSub_iff.mp (by decide)
example : AbsSub .none .array := absSub_iff.mp (by decide)
example : AbsSub .noFunc .func := absSub_iff.mp (by decide)
/-- Separate hierarchies: `func` is not below `any`, `i31` not below `struct`. -/
example : ¬ AbsSub .func .any := fun h => absurd (absSub_iff.mpr h) (by decide)
example : ¬ AbsSub .i31 .struct := fun h => absurd (absSub_iff.mpr h) (by decide)
/-- Defined types are not abstract: no `AbsSub` reaches them, as `absSub` never does. -/
example : ¬ AbsSub (.type 0) (.type 0) := fun h => absurd (absSub_iff.mpr h) (by decide)

/-! ## Defined types, from a passing type section -/

theorem ok_of_toBool {e : Except String Unit} (h : e.toBool = true) : e = .ok () := by
  cases e with
  | error _ => simp [Except.toBool] at h
  | ok u => rfl

/-- `[] → []`, open, then a final subtype of it. -/
def fnT (sup : Option Nat) (final : Bool) : BSubType :=
  { typ := .func ⟨#[], #[]⟩, supertype := sup, final := final }
def subTypes : List BRecType := [#[(none, fnT none false)], #[(none, fnT (some 0) true)]]

theorem subTypes_ok : checkTypes subTypes = .ok () := ok_of_toBool (by decide +kernel)

/-- Type 1 is a subtype of type 0, by its declared edge. -/
theorem sub10 : ∃ z, TypeEnv.Up (TypeEnv.ofGroups subTypes) 1 z ∧
    (TypeEnv.ofGroups subTypes).eqv z 0 = true :=
  (defSub_iff_of_descends (descends_of_checkTypes subTypes_ok 1)).mp (by decide +kernel)

/-- Type 0 is not a subtype of type 1. -/
theorem not_sub01 : ¬ ∃ z, TypeEnv.Up (TypeEnv.ofGroups subTypes) 0 z ∧
    (TypeEnv.ofGroups subTypes).eqv z 1 = true := fun h =>
  absurd ((defSub_iff_of_descends (descends_of_checkTypes subTypes_ok 0)).mpr h) (by decide +kernel)

/-! ## Dropping `Descends`: an executable counterexample

`cycGroups` is a type section whose type 0 declares supertype 1 and type 1 declares
supertype 2: an increasing chain. `checkTypes` rejects it (`cycGroups_rejected`). In its own
environment `TypeEnv.ofGroups cycGroups` the path `0 → 1 → 2` exists, but `defSub 0 2` stops
after `0 + 1` steps and is `false`. So `Descends` cannot be dropped from
`defSub_iff_of_descends` in general; this does not say it is necessary for every `x` and `y`. -/

def cycGroups : List BRecType :=
  [#[(none, fnT (some 1) false)], #[(none, fnT (some 2) false)], #[(none, fnT none false)]]

abbrev cyc : TypeEnv := TypeEnv.ofGroups cycGroups

theorem cycGroups_rejected : (checkTypes cycGroups).toBool = false := by decide +kernel

theorem cyc_path : ∃ z, TypeEnv.Up cyc 0 z ∧ cyc.eqv z 2 = true :=
  ⟨2, .step (s := 1) (by decide +kernel) (.step (s := 2) (by decide +kernel) (.refl 2)),
    by decide +kernel⟩

theorem cyc_defSub : cyc.defSub 0 2 = false := by decide +kernel

theorem cyc_not_descends : ¬ Descends cyc 0 := fun h => by
  have := (defSub_iff_of_descends h).mpr cyc_path
  rw [cyc_defSub] at this; cases this

end Silmaril.Wasm.Wax.Full.Validate.SubtypeDeclTests
