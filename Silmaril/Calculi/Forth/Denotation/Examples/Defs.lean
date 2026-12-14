module

public import Silmaril.Calculi.Forth.Denotation.Defs

/-! # A recursive poll with both finite and infinite executions -/

@[expose] public section
namespace Silmaril.Calculi.Forth.Denotation.Examples

open Effects

/-- The name `true` polls again while the flag is set. The other name just returns. -/
def rules : Rules Bool Bool Unit where
  dict b := some (if b then [.prim (), .branch true false] else [])
  test := id

/-- The literal is a marker for successful return from the recursive call. -/
def poll (w : Nat) : Config Bool Bool Unit Nat := .start [.call true, .lit true] [] w

def retry (w : Nat) : Reply Bool Nat := .ok ⟨[true], w⟩
def stop : Reply Bool Nat := .ok ⟨[false], 2⟩
def fault : Reply Bool Nat := .error .invalidOperand ⟨[false], 3⟩

/-- An open channel can retry, disconnect and retry, finish, or fail.
A disconnected channel has no reply. -/
def channel : PrimSpec Bool Unit Nat := fun _ st a =>
  st.world = 0 ∧ (a = retry 0 ∨ a = retry 1 ∨ a = stop ∨ a = fault)

/-- A recursive call without any interaction at all. -/
def spin : Rules Bool Bool Unit := ⟨fun b => some [.call b], id⟩

end Silmaril.Calculi.Forth.Denotation.Examples
