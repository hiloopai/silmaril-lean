module

public import Silmaril.Computability.CappedSpace.BinaryCountdown.Thms

@[expose] public section

namespace Silmaril.Computability.CappedSpace.BinaryCountdown.Examples

private def observe (width : Nat) (config : BusyBeaver.Config State Symbol) : State × Int × List Symbol :=
  (config.state, config.head,
    config.tape.nth (-1) :: (List.range (width + 1)).map (fun i => config.tape.nth i))

example : Fintype.card State = 5 ∧ Fintype.card Symbol = 5 := by decide

-- The width-two window with two states and symbols has cutoff 15.
example : cutoffBits (TapeWindow.count ⟨0, 1⟩ Bool Bool) = [true, true, true, true] := by decide

example : (machine.runFrom 2 (input (cutoffBits (TapeWindow.count ⟨0, 1⟩ Bool Bool)))).map (observe 4) =
    some (.done true, 1, [.lower, .bit false, .bit true, .bit true, .bit true, .upper]) := by decide

example : (machine.runFrom 6 (input [false, false, true])).map (observe 3) =
    some (.done true, 1, [.lower, .bit true, .bit true, .bit false, .upper]) := by decide

example : (machine.runFrom 6 (input [false, false])).map (observe 2) =
    some (.done false, 1, [.lower, .bit false, .bit false, .upper]) := by decide

end Silmaril.Computability.CappedSpace.BinaryCountdown.Examples
