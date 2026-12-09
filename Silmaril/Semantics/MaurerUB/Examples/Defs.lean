module

public import Silmaril.Semantics.MaurerUB.Defs

/-! Two Boolean addresses hold an error flag and a success flag. Recording
an error is a defined operation. Clearing an absent error is undefined. -/

@[expose] public section

namespace Silmaril.Semantics.MaurerUB.Examples

abbrev Flags := ↥(Set.univ : Set (Bool → Bool))

def ok : Flags := ⟨id, Set.mem_univ _⟩
def fault : Flags := ⟨Bool.not, Set.mem_univ _⟩

inductive Op where
  | signal
  | clear
  deriving DecidableEq

def step : Op → Flags → Option Flags
  | .signal, _ => some fault
  | .clear, s => if s.val false then some ok else none

@[implicit_reducible] def computer : Computer where
  M := Bool
  B := Bool
  S := Set.univ
  Op := Op
  step := step
  base_nontrivial := inferInstance
  splice _ _ _ _ := Set.mem_univ _
  finiteDiff _ _ := Set.toFinite _

inductive Action where
  | signal
  | signalAndCheckError
  | clear
  deriving DecidableEq

/-- Two names signal the same error but read different reply cells. -/
@[implicit_reducible] def machine : Machine where
  computer := computer
  memory_nonempty := ⟨false⟩
  A := Action
  interp
    | .signal => (Op.signal, true)
    | .signalAndCheckError => (Op.signal, false)
    | .clear => (Op.clear, true)
  encode := id
  encode_injective := Function.injective_id
  reply_valid _ _ := ⟨_, rfl⟩

def request (_ : Unit) : MaurerWP.Request machine.A machine.State :=
  ⟨[Action.signal], ok, (· = fault)⟩

end Silmaril.Semantics.MaurerUB.Examples
