module

public import Silmaril.Computability.CappedSpace.CountdownDriver.Thms

@[expose] public section

namespace Silmaril.Computability.CappedSpace.CountdownDriver.Examples

def mark : BusyBeaver.Machine Bool Bool where
  transition state _ := if state then none else some ⟨true, .right, true⟩

def halt : BusyBeaver.Machine Bool Bool := ⟨fun _ _ => none⟩

example : decideWindow ⟨0, 1⟩ mark id = true := by rw [decideWindow_eq]; decide
example : decideWindow ⟨0, 0⟩ mark (fun _ => true) = false := by rw [decideWindow_eq]; decide
example : runBits (TapeWindow.machine ⟨0, 1⟩ halt (fun _ => true)) 0
    (some (TapeWindow.initial ⟨0, 1⟩)) [false] = true := by rw [runBits_eq_simulate]; decide
example : runBits (TapeWindow.machine ⟨0, 1⟩ mark (fun _ => true)) 0
    (some (TapeWindow.initial ⟨0, 1⟩)) [false] = false := by rw [runBits_eq_simulate]; decide

-- Start from the native handoff's moved head at coordinate two. The
-- counter remains at coordinate one, which also contains the simulator mark.
example :
    let w := CountdownHandoff.workWindow 0 2 1
    let saved : Seek.Position w := ⟨2, by decide⟩
    let entry := Seek.counterEntry 0 2 1
    let seek := Seek.machine w (CountdownHandoff.Cell Bool)
    let advanced := (CountdownHandoff.machine ⟨0, 1⟩ 0 mark).runFrom 3
      (CountdownHandoff.prepare false [] [false, false] [true])
    (advanced.bind fun after =>
      (seek.runFrom 1 (Seek.positioned saved entry after.tape)).bind fun atCounter =>
        (seek.runFrom 1 (Seek.positioned entry saved atCounter.tape)).map
          fun returned => (atCounter.head, returned.head, Seek.cellAt returned 1)) =
      some (1, 2, (BinaryCountdown.Symbol.bit false, true)) := by decide

end Silmaril.Computability.CappedSpace.CountdownDriver.Examples
