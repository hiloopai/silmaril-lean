module

public import Silmaril.Machine.MemInterface.V2.Sail.ExtensionSimulation.AtomicWord.Thms
public import Silmaril.Machine.MemInterface.V2.Sail.ExtensionSimulation.WithFutex.Thms
public import Silmaril.Machine.MemInterface.V2.Sail.ExtensionSimulation.Mutex.Thms
public import Silmaril.Machine.MemInterface.V2.Sail.ExtensionSimulation.Futex.Thms

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.Sail.ExtensionSimulation.Litmus

open V2.X86 Silmaril.X86.MemoryModel.Tso

def key : Sail.Futex.Addr := ⟨0, rfl, by decide⟩

def store : x86Interface.Cmd := .write 1 0 ⟨writeAcc, 0, ()⟩ (fun _ => 1) Fin.elim0

/-- One plain byte store followed by an extra request. The graph
accepts every reply. It has no silent transitions. -/
def test (A : Interface.{0, 0}) (op : A.Cmd) : Control.Program (Extension.sum x86Interface A) Unit Nat :=
  ⟨fun _ _ _ => False, fun q _ c _ q' =>
    (q = 0 ∧ c = .inl store ∧ q' = 1) ∨ (q = 1 ∧ c = .inr op ∧ q' = 2)⟩

def wait := test Sail.Futex.interface (.wait key 0)
def update := test Sail.AtomicWord.api (Sail.AtomicWord.unlock key)

def waitWord : List (XEvent Unit ⊕ Sail.Futex.Event Unit) :=
  [.inl (.store () 0 [1]), .inr (.wait () key 0 .pending)]

def updateWord : List (XEvent Unit ⊕ Sail.AtomicWord.Event Unit) :=
  [.inl (.store () 0 [1]), .inr ⟨(), Sail.AtomicWord.unlock key, 1⟩]

end Silmaril.Machine.MemInterface.V2.Sail.ExtensionSimulation.Litmus
