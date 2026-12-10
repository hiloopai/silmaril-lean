module

public import Silmaril.Machine.ArchFragment.X87State.Defs
public import Silmaril.X86.Features.Ext.X87.Semantics

/-! # Lossless local x87 view of the feature machine -/

@[expose] public section

namespace Silmaril.Machine.ArchFragment.X87State

open Silmaril.Numeric.Ieee754 (X87Extended80)
open Silmaril.X86.Features (X87)
open Silmaril.X86.Features.Fpu

def project (x : X87) : State :=
  ⟨⟨fun p => .ofBits (x.regs p)⟩, x.status, x.control, x.tag⟩

def rebuild (s : State) : X87 :=
  ⟨fun p => (s.read p).toBits, s.status, s.control, s.tag⟩

/-- Replace just the x87 component. Instruction retirement advances RIP separately. -/
def install (cpu : Silmaril.X86.Features.State) (s : State) : Silmaril.X86.Features.State :=
  cpu.setX87 (rebuild s)

namespace State

def top (s : State) : BitVec 3 := (rebuild s).top
def phys (s : State) (i : Fin 8) : Fin 8 := (rebuild s).phys i
def st (s : State) (i : Fin 8) : X87Extended80 := s.read (s.phys i)
def empty (s : State) (i : Fin 8) : Bool := X87Ops.empty (rebuild s) i
def pending (s : State) : Bool := X87Ops.pendingMF (rebuild s)

/-- Unlike a physical write, a stack write assigns the value's tag. -/
def writeSt (s : State) (i : Fin 8) (v : X87Extended80) : State :=
  project (X87Ops.writeSt (rebuild s) i v.toBits)

/-- Structural push. The instruction checks overflow before choosing what to push. -/
def push (s : State) (v : X87Extended80) : State :=
  project (X87Ops.push (rebuild s) v.toBits)

/-- Mark the old ST(0) empty without erasing its bits. -/
def pop (s : State) : State := project (X87Ops.pop (rebuild s))

end State
end Silmaril.Machine.ArchFragment.X87State
