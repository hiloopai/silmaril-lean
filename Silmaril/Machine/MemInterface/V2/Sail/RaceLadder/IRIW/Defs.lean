module

public import Silmaril.Machine.MemInterface.V2.Sail.RaceLadder.Defs

/-!
# Independent reads of independent writes (IRIW)

Four independent straight-line threads. Each reader records two actual
one-byte replies. Writer and reader progress are local to that thread.
For the vertical separations a second layout aliases the two variables.
-/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.Sail.RaceLadder.IRIW

open V2.X86 Silmaril.X86.MemoryModel.Tso

inductive Thread where
  | writer (i : Bool)
  | reader (i : Bool)
  deriving DecidableEq, Repr

inductive Registers where
  | ready
  | first (b : Byte)
  | both (b c : Byte)
  deriving DecidableEq, Repr

structure State where
  posted : Bool → Bool
  regs : Bool → Registers

def start : State := ⟨fun _ => false, fun _ => .ready⟩

def State.post (q : State) (i : Bool) : State :=
  { q with posted := Function.update q.posted i true }

def State.receive (q : State) (i : Bool) (v : Registers) : State :=
  { q with regs := Function.update q.regs i v }

def address (i : Bool) : BitVec 64 := if i then 1 else 0

/-- Both variables denote byte zero in the overlapping-writes variant. -/
def aliased (_ : Bool) : BitVec 64 := 0

inductive Issue (addr : Bool → BitVec 64) :
    State → Thread → (c : Cmd x86Config) → Reply x86Config c → State → Prop
  | store (q i) (h : q.posted i = false) :
      Issue addr q (.writer i)
        (.write 1 0 ⟨writeAcc, addr i, ()⟩ (fun _ => 1) Fin.elim0) (.ok ()) (q.post i)
  | first (q i) (h : q.regs i = .ready) (r : ReadResult 1 0) :
      Issue addr q (.reader i) (.read 1 0 ⟨readAcc, addr i, ()⟩) (.ok r)
        (q.receive i (.first (r.bytes 0).toBitVec))
  | second (q i b) (h : q.regs i = .first b) (r : ReadResult 1 0) :
      Issue addr q (.reader i) (.read 1 0 ⟨readAcc, addr (!i), ()⟩) (.ok r)
        (q.receive i (.both b (r.bytes 0).toBitVec))

def program (addr : Bool → BitVec 64) : Control.Program x86Interface Thread State :=
  ⟨fun _ _ _ => False, Issue addr⟩

/-- All four threads have finished. -/
def done (q : State) : Prop :=
  ∀ i, q.posted i = true ∧ ∃ b c, q.regs i = .both b c

/-- Hide the schedule, instruction word, writer flags and heap. -/
def results (R : State → Mem → List (XEvent Thread) → Mem → Prop) : BehSet (Registers × Registers) :=
  outcomes Litmus.zeroMem done (fun q _ _ => (q.regs false, q.regs true)) R

/-- Each reader sees the new value at its first address and the old one at the other. -/
def splitResult : Registers × Registers := (.both 1 0, .both 1 0)

/-- A completed outcome containing a byte absent from every store and the initial heap. -/
def twoResult : Registers × Registers := (.both 1 2, .both 1 2)

/-- One schedule witnessing the split. The exclusion under TSO ranges over *all* schedules. -/
def word : List (XEvent Thread) :=
  [.store (.writer false) 0 [1], .store (.writer true) 1 [1],
   .load (.reader false) 0 [1], .load (.reader false) 1 [0],
   .load (.reader true) 1 [1], .load (.reader true) 0 [0]]

end Silmaril.Machine.MemInterface.V2.Sail.RaceLadder.IRIW
