module

import Silmaril.Machine.ArchFragment.X86.X87State.Stack.Thms

/-! # Arbitrary surviving tags and a stale image in the overwritten slot -/

namespace Silmaril.Machine.ArchFragment.X87State

-- TOP is 1. R0 is empty with stale nonzero data. R1 is zero but tagged valid.
private def before : State :=
  ⟨⟨fun p => if p = 0 then ⟨1, 2⟩ else ⟨0, 0⟩⟩, 0x0800, 0x037F, 0xFFF3⟩

private def after := (before.push ⟨0xFFFF, 7⟩).pop

-- The stale valid tag survives. Restoring TOP and tags does not restore R0.
example : after.top = before.top ∧ after.tag = before.tag ∧ after.st 7 ≠ before.st 7 := by
  decide +kernel

/-- info: 'Silmaril.Machine.ArchFragment.X87State.pop_push_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pop_push_frame

/-- info: 'Silmaril.Machine.ArchFragment.X87State.pop_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pop_shift

/-- info: 'Silmaril.Machine.ArchFragment.X87State.push_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms push_shift

end Silmaril.Machine.ArchFragment.X87State
