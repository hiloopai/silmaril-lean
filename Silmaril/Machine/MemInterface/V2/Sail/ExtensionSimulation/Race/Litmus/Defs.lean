module

public import Silmaril.Machine.MemInterface.V2.Sail.ExtensionSimulation.Race.Thms
public import Silmaril.Machine.MemInterface.V2.Sail.ExtensionSimulation.Litmus.Thms

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.Sail.ExtensionSimulation.Litmus

open Silmaril.X86.MemoryModel.Tso
open Sail.AtomicWord.WithFutex (Extra)

/-- The synchronization word is disjoint from a payload byte at zero. -/
def channel : Sail.Futex.Addr := ⟨4, by decide, by decide⟩

/-- The first writer parks. The other caller successfully acquired a word,
but the first writer never published its payload on that word. -/
inductive Offer : Nat → Bool → (c : Sail.AtomicWord.WithFutex.interface.Cmd) →
    Sail.AtomicWord.WithFutex.interface.Reply c → Nat → Prop
  | first : Offer 0 false (.inl store) (.ok ()) 1
  | acquire : Offer 1 true (.inr (.inl (Sail.AtomicWord.fast channel))) (0 : BitVec 32) 2
  | park : Offer 2 false (.inr (.inr (.wait channel 1))) .pending 3
  | second : Offer 3 true (.inl store) (.ok ()) 4

def mixed : Control.Program Sail.AtomicWord.WithFutex.interface Bool Nat := ⟨fun _ _ _ => False, Offer⟩

def pre : List (XEvent Bool ⊕ Extra Bool) :=
  [.inl (.store false 0 [1]), .inr (.inl ⟨true, Sail.AtomicWord.fast channel, 0⟩),
   .inr (.inr (.wait false channel 1 .pending))]

end Silmaril.Machine.MemInterface.V2.Sail.ExtensionSimulation.Litmus
