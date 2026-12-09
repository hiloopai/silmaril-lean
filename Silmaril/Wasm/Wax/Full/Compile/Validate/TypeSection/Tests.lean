module

import Silmaril.Wasm.Wax.Full.Compile.Validate.TypeSection.Thms
import Silmaril.Wasm.Wax.Full.Compile.Validate.Types.Thms
meta import Silmaril.Wasm.Wax.Full.Compile.Validate.TypeSection.Thms

/-! # The type section, declaratively: examples

* `descTypes`: the recursion group `{ $s: struct (descriptor $d), $d: struct (describes $s) }`
  (as in `CompleteDesc.Tests`), then a function type. `descTypes_ok` derives
  `TypeSectionOk` from `checkTypes_ok_iff` and a kernel evaluation of `checkTypes`.
* `fnTypes`: one function type `[i32] → [i32]`. `fnTypes_ok` proves `TypeSectionOk` by hand
  and obtains `checkTypes fnTypes = .ok ()` from `checkTypes_ok_iff`.
* Negative controls: a supertype declared after its subtype (`laterSuper`) and a
  non-reciprocal descriptor clause (`badDesc`) are rejected, and `TypeSectionOk` fails.
-/

namespace Silmaril.Wasm.Wax.Full.Validate.TypeSectionTests

open Silmaril.Wasm.Wax.Full.Target Silmaril.Wasm.Wax.Full.Validate

def sT : BSubType where
  typ := .struct #[]
  supertype := none
  final := true
  descriptor := some 1
  describes := none

def dT : BSubType where
  typ := .struct #[]
  supertype := none
  final := true
  descriptor := none
  describes := some 0

def fnT : BSubType where
  typ := .func { params := #[(none, .i32)], results := #[.i32] }
  supertype := none
  final := true
  descriptor := none
  describes := none

def descTypes : List BRecType := [#[(none, sT), (none, dT)], #[(none, fnT)]]

def fnTypes : List BRecType := [#[(none, fnT)]]

/-- Type 0 names type 1, declared after it, as its supertype. -/
def laterSuper : List BRecType :=
  [#[(none, { fnT with supertype := some 1 })], #[(none, { fnT with final := false })]]

/-- `$s` names `$d` as its descriptor, but `$d` does not describe `$s`. -/
def badDesc : List BRecType := [#[(none, sT), (none, { dT with describes := none })]]

theorem ok_of_toBool {e : Except String Unit} (h : e.toBool = true) : e = .ok () := by
  cases e with
  | error _ => simp [Except.toBool] at h
  | ok u => rfl

/-- From the checker to the declarative judgement. -/
theorem descTypes_ok : TypeSectionOk descTypes :=
  (checkTypes_ok_iff _).1 (ok_of_toBool (by decide +kernel))

/-- From a hand-proved judgement to the checker. -/
theorem fnTypes_ok : TypeSectionOk fnTypes := by
  refine ⟨fun j hj => ?_, fun i h => descriptorClauseOk_of_none ?_ ?_, trivial⟩
  · obtain rfl : j = 0 := by simpa [fnTypes, eraseRec] using hj
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [eraseRec, eraseSub, fnT, subIdx, valIdx]
    · simp [eraseRec, eraseSub, fnT]
    · simp [eraseRec, eraseSub, fnT]
    · intro y hy; simp [eraseRec, eraseSub, fnT] at hy
    · intro y hy; simp [eraseRec, eraseSub, fnT] at hy
  · obtain rfl : i = 0 := by simpa [fnTypes, eraseRec] using h
    simp [eraseRec, eraseSub, fnT]
  · obtain rfl : i = 0 := by simpa [fnTypes, eraseRec] using h
    simp [eraseRec, eraseSub, fnT]

example : checkTypes fnTypes = .ok () := (checkTypes_ok_iff _).2 fnTypes_ok

/-- The supertype rule fails declaratively. -/
example : ¬ TypeSectionOk laterSuper := fun h =>
  absurd ((h.1 0 (by simp [eraseRec])).superBefore 1 (by simp [eraseRec, eraseSub])) (by decide)

/-- The descriptor-clause rule fails: the checker's verdict transfers to the judgement. -/
example : ¬ TypeSectionOk badDesc := fun h => by
  have hc : (checkTypes badDesc).toBool = false := by decide +kernel
  rw [(checkTypes_ok_iff _).2 h] at hc
  cases hc

meta section

#guard (checkTypes descTypes).toBool
#guard (checkTypes fnTypes).toBool

-- Negative control: a supertype declared later.
#guard !(checkTypes laterSuper).toBool

-- Negative control: a non-reciprocal descriptor clause.
#guard !(checkTypes badDesc).toBool

end

end Silmaril.Wasm.Wax.Full.Validate.TypeSectionTests
