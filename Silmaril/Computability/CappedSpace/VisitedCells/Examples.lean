module

public import Silmaril.Computability.CappedSpace.VisitedCells.Thms

@[expose] public section

namespace Silmaril.Computability.CappedSpace.VisitedCells.Examples

/-- On a blank tape the head visits `0`, `-1`, then `0` again. Reading the
mark at zero halts in the accepting state. -/
def markLeft : BusyBeaver.Machine Bool Bool where
  transition
    | false, false => some ⟨true, .left, true⟩
    | true, false => some ⟨true, .right, true⟩
    | _, true => none

def haltAtStart : BusyBeaver.Machine Bool Bool := ⟨fun _ _ => none⟩

example : TapeWindow.decide ⟨0, 1⟩ markLeft id = false := by decide
example : decide markLeft id 1 = false := by decide
example : decide markLeft id 2 = true := by decide
example : AcceptsWithin markLeft id 2 := (decide_eq_true_iff id).mp (by decide)

example : decide haltAtStart (fun _ => true) 0 = false := by decide
example : decide haltAtStart (fun _ => true) 1 = true := by decide

end Silmaril.Computability.CappedSpace.VisitedCells.Examples
