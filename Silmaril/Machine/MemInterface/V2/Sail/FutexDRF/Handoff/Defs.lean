module

public import Silmaril.Machine.MemInterface.V2.Sail.FutexDRF.Defs

/-! # A contended handoff with a plain store and load -/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.Sail.FutexDRF.Handoff

open V2.X86 Silmaril.X86.MemoryModel.Tso
open AtomicWord.WithFutex (PC Call Extra)

def key : Futex.Addr := ⟨4, by decide, by decide⟩

/-- Initially only the four lock bytes exist. -/
def start : Mem := AtomicWord.put (fun _ => none) key 0

/-- Zero or more writes by the first owner or reads by the second.
The reading control accepts any result, including a raw error. -/
inductive Offer : PC → Bool → (c : AtomicWord.WithFutex.interface.Cmd) →
    AtomicWord.WithFutex.interface.Reply c → PC → Prop
  | lock {i j t c r} (h : Call key i c r j) : Offer i t c r j
  | write : Offer .held false (.inl (.write 1 0 ⟨writeAcc, 0, ()⟩ (fun _ => 1) Fin.elim0)) (.ok ()) .held
  | read (r) : Offer .held true (.inl (.read 1 0 ⟨readAcc, 0, ()⟩)) r .held

def client : Control.Program AtomicWord.WithFutex.interface Bool PC := ⟨fun _ _ _ => False, Offer⟩

/-- Write while the other caller is parked. Wake, resume, acquire
by retry, then load the payload. The second owner still holds the lock. -/
def schedule (b : Byte) : List (Control.Tick Bool (XEvent Bool ⊕ Extra Bool)) :=
  let zs := AtomicWord.WithFutex.schedule key
  zs.take 4 ++ [.effect false (.inl (.store false 0 [1]))] ++ zs.drop 4 ++
    [.effect true (.inl (.load true 0 [b]))]

end Silmaril.Machine.MemInterface.V2.Sail.FutexDRF.Handoff
