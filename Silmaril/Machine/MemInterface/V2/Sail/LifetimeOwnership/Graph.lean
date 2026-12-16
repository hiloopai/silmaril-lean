module

public import Silmaril.Machine.MemInterface.V2.Sail.LifetimeOwnership.FIFO

/-! # Lifetime offers in the Sail first-race semantics -/

@[expose] public section
namespace Silmaril.Machine.MemInterface.V2.Sail.LifetimeOwnership

open RaceUB
variable {X : Type} [SSA.Nom.Nominal Nat X]

def Event.thread : Event → Nat
  | .alloc t .. | .read t .. | .write t .. | .free t .. | .sync t .. => t

/-- All supported turns are visible, including creation and deletion of cells.
There is no environment tick and no silent creation or destruction of locks. -/
def schedule (root : Nat) : Cslib.LTS (Cut X) (Control.Tick Nat Event) where
  Tr q tick z := match tick with
    | .effect t e => t = e.thread ∧ Offer root q e z
    | _ => False

def raStep (s : Protocol.RAState Nat) (e : Event) (d : Protocol.RAState Nat) : Prop :=
  Protocol.RAStep s e.action d

end Silmaril.Machine.MemInterface.V2.Sail.LifetimeOwnership
