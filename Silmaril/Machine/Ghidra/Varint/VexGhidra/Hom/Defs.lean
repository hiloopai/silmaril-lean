module

public import Silmaril.Machine.Ghidra.Varint.VexGhidra.Vex
public import Silmaril.Machine.Ghidra.Varint.Codec.Run

@[expose] public section

namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.Hom

open Vex

/-- Architectural data registers. Flags are outside the observation. -/
def regs (g : Guest) : Codec.Regs :=
  { rdi := g.rdi, rsi := g.rsi, rsp := g.rsp, rax := g.rax, rcx := g.rcx,
    rdx := g.rdx, r8 := g.r8, r9 := g.r9 }

def fault : Fault → Codec.Fault
  | .mem e => e
  | .badPC _ => .badPC
  | .exhausted => .exhausted
  | _ => .unsupported

def observe (f : Guest → Codec.Regs) :
    Except Fault (Guest × Codec.State) → Except Codec.Fault (Codec.Regs × Codec.State)
  | .ok (g,s) => .ok (f g,s)
  | .error e => .error (fault e)

def flow (f : Guest → Codec.Regs) : Except Fault Flow → Except Codec.Fault Codec.Flow
  | .ok (.next pc g s) => .ok (.next pc (f g) s)
  | .ok (.done g s) => .ok (.done (f g) s)
  | .error e => .error (fault e)

/-- Local commuting diagram for arbitrary interpreter inputs. -/
def Step (f : Guest → Codec.Regs) (b : Raw.Block) (i : Codec.Instr) : Prop :=
  b.address = i.pc ∧ ∀ l g s,
    flow f (execBlock .withMemory l b g s) = i.step l (f g) s

inductive Program (f : Guest → Codec.Regs) : List Raw.Block → List Codec.Instr → Prop where
  | nil : Program f [] []
  | cons : Step f b i → Program f bs is → Program f (b :: bs) (i :: is)

end Silmaril.Machine.Ghidra.Varint.VexGhidra.Hom
