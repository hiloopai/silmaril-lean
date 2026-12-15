module

public import Silmaril.Machine.MemInterface.V2.Sail.RA.Outcomes.Thms
public import Silmaril.Machine.MemInterface.V2.Sail.StoreBuffering.Thms

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.Sail.RA.Litmus

open V2.X86 Silmaril.X86.MemoryModel.Tso

/-- Three independent one-shot threads. Read replies are unconstrained by control. -/
inductive Issue : Bool → Nat → (c : Cmd x86Config) → Reply x86Config c → Bool → Prop
  | write : Issue false 0 (.write 1 0 ⟨writeAcc, 0, ()⟩ (fun _ => 1) Fin.elim0) (.ok ()) true
  | read (t : Nat) (reader : t = 1 ∨ t = 2) (r : ReadResult 1 0) :
      Issue false t (.read 1 0 ⟨readAcc, 0, ()⟩) (.ok r) true

def readers : Control.Program x86Interface Nat (Nat → Bool) :=
  Control.Program.interleave ⟨fun _ _ _ => False, Issue⟩

def start : Nat → Bool := fun _ => false

def written : Nat → Bool := Function.update start 0 true

def finished : Nat → Bool := Function.update (Function.update written 1 true) 2 true

/-- Keep issue order between the two unsynchronized readers. -/
def newThenOld : List (XEvent Nat) :=
  [.store 0 0 [1], .load 1 0 [1], .load 2 0 [0]]

/-- An acquire sees the publication flag and tries to read old data. -/
def stalePublication : List (XEvent Nat) :=
  [.store 0 0 [1], .store 0 1 [1], .load 1 1 [1], .load 1 0 [0]]

/-- Observe just the load replies, in the same domain as the existing WHILE test. -/
def sbOutcomes : Silmaril.Semantics.While.PProgram Bool UInt8 X86FenceKind → Set (List UInt8) :=
  outcomes StoreBuffering.address Silmaril.X86.MemoryModel.Tso.Litmus.zeroMem (fun _ _ => True)
    (fun es _ => es.flatMap StoreBuffering.loaded)

end Silmaril.Machine.MemInterface.V2.Sail.RA.Litmus
