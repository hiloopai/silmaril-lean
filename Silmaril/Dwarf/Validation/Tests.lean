module

import Silmaril.Dwarf.Validation.Thms

/-! A frame-relative local and a saved return address in one memory image. -/

open Silmaril.Dwarf Validation

private def fn : Bindings.Entity := ⟨⟨0, 12⟩, ⟨0, 12⟩⟩
private def x : Bindings.Entity := ⟨⟨0, 22⟩, ⟨0, 22⟩⟩
private def key : Bindings.Key := .instanceId x.die

private def debug : Debug where
  bindings := .ok [⟨x, .variable, some "x", .subprogram fn [⟨100, 110⟩], .whole⟩]
  plan id := if id = x.die then
    some ⟨.double, .single (.whole (.memory .cfa)), .single (Location.frameSlot (-12))⟩
    else none
  unwind := [⟨100, 110, .w64, 16, ⟨.base 7 16, fun r => if r = 16 then .offset (-8)
    else .undefined⟩⟩]

private def machine : Location.Machine where
  size := .double
  pc := 104
  reg r := if r = 7 then some 48 else none
  mem a :=
    if a = 52 then some 13
    else if a = 56 then some 99
    else if 57 ≤ a ∧ a < 64 then some 0
    else none
  cfa := some 64

private def expected (arg : Nat) : Expected :=
  ⟨⟨[fn], x, .variable, ⟨8, arg + 3, none⟩⟩, 64, ⟨64, 99, []⟩⟩

deriving instance DecidableEq for Except

example : Correct debug .w64 machine key (expected 10) := by
  apply (check_iff ..).mp
  decide +kernel

example : check debug .w64 machine key (expected 11) = .error .disagreement := by decide +kernel

example : check debug .w64 { machine with pc := 110 } key (expected 10) =
    .error (.frame .uncovered) := by decide +kernel

example : check debug .w64 { machine with cfa := none } key (expected 10) =
    .error .cfa := by decide +kernel

example : check debug .w64 { machine with mem := fun _ => none } key (expected 10) =
    .error (.frame (.recovery (.missingWord 56))) := by decide +kernel

example : check { debug with plan := fun _ => none } .w64 machine key (expected 10) =
    .error .missingPlan := by decide +kernel

example : Bindings.validateLocal debug.bindings key debug.storage machine
    (some (expected 10).frameBase) (.ok (expected 10).object) = .ok () :=
  check_local debug .w64 machine key (expected 10) (by decide +kernel)
