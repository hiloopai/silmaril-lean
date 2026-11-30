module

public import Silmaril.Computability.CappedSpace.TapeWindow.Thms

@[expose] public section

namespace Silmaril.Computability.CappedSpace.TapeWindow.Examples

open Silmaril.Semantics.Operational (StepsN)

/-- Mark cell zero and visit a second cell. Turning left reads the mark at zero
and halts, while continuing right on blank cells eventually exits the window. -/
def mark (turn : Turing.Dir) : BusyBeaver.Machine Bool Bool where
  transition
    | false, false => some ⟨true, .right, true⟩
    | true, false => some ⟨true, turn, true⟩
    | _, true => none

example : count ⟨0, 1⟩ Bool Bool = 16 := by decide
example : decide ⟨0, 1⟩ (mark .left) id = true := by decide
example : decide ⟨0, 1⟩ (mark .left) (fun _ => false) = false := by decide
example : decide ⟨0, 0⟩ (mark .left) (fun _ => true) = false := by decide
example : decide ⟨1, 0⟩ (mark .left) id = false := by decide
example : decide ⟨0, 1⟩ (mark .right) (fun _ => true) = false := by decide

-- An instruction that turns left at the lower boundary reports overflow.
example : let w : Window := ⟨0, 1⟩
    step w (mark .left) ⟨true, w.origin, Vector.replicate w.width false⟩ = some none := rfl

example : ∃ n final, StepsN (WindowStep ⟨0, 1⟩ (mark .left)) n BusyBeaver.Machine.initial final ∧
    (mark .left).step final = none ∧ final.state = true :=
  (decide_eq_true_iff ⟨0, 1⟩ (mark .left) id).mp (by decide)

end Silmaril.Computability.CappedSpace.TapeWindow.Examples
