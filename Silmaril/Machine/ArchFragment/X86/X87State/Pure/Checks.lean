module

import Silmaril.Machine.ArchFragment.X86.X87State.Pure.Thms

/-! # Local retirement, deferred faults and reserved precision -/

namespace Silmaril.Machine.ArchFragment.X87State

private def observe (o : Outcome) : Except Stop (BitVec 3 × Bool × Bool) :=
  o.map fun s => (s.top, s.empty 0, s.pending)

private def blank := project .reset
private def unmasked := { blank with control := 0x037E }

-- A masked underflow pushes the indefinite. An unmasked one holds the stack.
example : observe ((PureOp.fldSt 0).eval blank) = .ok (7, false, false) := by rfl
example : observe ((PureOp.fldSt 0).eval unmasked) = .ok (0, true, true) := by rfl

example : observe ((PureOp.fldSt 0).eval unmasked >>= PureOp.fwait.eval) =
    .error (.fault (.x87Exception 0x80C1)) := by rfl

example : observe ((PureOp.arithSt0 .add 1).eval { blank with control := 0x017F }) =
    .error .unmodeled := by rfl

example : ((PureOp.fchs.eval (blank.push ⟨0x7FFF, 7⟩)).map (·.st 0)) =
    .ok ⟨0xFFFF, 7⟩ := by rfl

-- FADDP ST(1), ST(0) leaves 2 at the new top.
private def ones := (blank.push ⟨0x3FFF, 0x8000000000000000⟩).push ⟨0x3FFF, 0x8000000000000000⟩

example : (((PureOp.arithSti .add 1 true).eval ones).map fun s => (s.top, s.st 0)) =
    .ok (7, ⟨0x4000, 0x8000000000000000⟩) := by rfl

/-- info: 'Silmaril.Machine.ArchFragment.X87State.fetched_fchs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fetched_fchs

/-- info: 'Silmaril.Machine.ArchFragment.X87State.pure_exec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pure_exec

end Silmaril.Machine.ArchFragment.X87State
