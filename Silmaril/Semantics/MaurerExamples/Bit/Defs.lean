module

public import Silmaril.Semantics.MaurerMachine.Defs

/-! One Boolean memory cell. Operations are functions, actions are instructions. -/

@[expose] public section

namespace Silmaril.Semantics.MaurerExamples.Bit

open MaurerMachine

inductive Action where
  | read
  | flip
  | set (b : Bool)
  deriving DecidableEq, Repr

def applyBit : Action → Bool → Bool
  | .read, b => b
  | .flip, b => !b
  | .set b, _ => b

abbrev State := ↥(Set.univ : Set (Unit → Bool))

def state (b : Bool) : State := ⟨fun _ => b, Set.mem_univ _⟩

def exec (a : Action) (s : State) : State := state (applyBit a (s.val ()))

/-- The original four-tuple. All valuations are admissible. -/
abbrev computer : Computer where
  M := Unit
  B := Bool
  S := Set.univ
  O := Set.range exec
  base_nontrivial := inferInstance
  splice := fun _ _ _ _ => Set.mem_univ _
  finiteDiff := fun _ _ => Set.toFinite _

def operation (a : Action) : computer.Op := ⟨exec a, ⟨a, rfl⟩⟩

/-- Name each operation and observe the sole cell after the step. -/
abbrev machine : Machine where
  computer := computer
  memory_nonempty := ⟨()⟩
  A := Action
  interp a := (operation a, ())
  encode := id
  encode_injective := Function.injective_id
  reply_valid := fun _ s => ⟨s.val (), rfl⟩

end Silmaril.Semantics.MaurerExamples.Bit
