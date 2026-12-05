module

public import Silmaril.Computability.CappedSpace.NativeController.Thms

@[expose] public section

namespace Silmaril.Computability.CappedSpace.NativeController.Examples

/-- Executes two simulated instructions, then halts on the mark from the
first instruction. -/
def markAndReturn : Simulator where
  transition
    | false, _ => some ⟨true, .right, true⟩
    | true, false => some ⟨true, .left, true⟩
    | true, true => none

def alternate : Simulator where
  transition state symbol := some ⟨symbol, (if state then .left else .right), !state⟩

def overflow : Simulator := ⟨fun _ _ => some ⟨true, .left, true⟩⟩

def haltAtStart : Simulator := ⟨fun _ _ => none⟩

/-- Observe a native halt during an executable regression. The clock is
external to the controller table. -/
def observe (m : Simulator) (accept : Bool → Bool) (clock : Nat) : Option Bool :=
  match (machine m accept).runFor clock initial with
  | .halted _ final => match final.state with
    | .halted result => some result
    | _ => none
  | .running _ => none

example : Fintype.card State = 62 := by decide
example : observe markAndReturn id 32 = some true := by decide
example : observe haltAtStart (fun _ => true) 2 = some true := by decide
example : observe overflow (fun _ => true) 2 = some false := by decide
example : observe alternate (fun _ => true) 200 = some false := by decide

end Silmaril.Computability.CappedSpace.NativeController.Examples
