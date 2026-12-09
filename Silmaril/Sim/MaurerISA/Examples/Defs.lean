module

public import Silmaril.Sim.MaurerISA.RV64.Defs
public import Silmaril.Sim.MaurerISA.X64.Defs

/-! Compute 40 + 2 using the existing encoders, register steps and loaded machines. -/

@[expose] public section

namespace Silmaril.Sim.MaurerISA

/-- One readable, executable, non-writable page. Only the supplied bytes are backed. -/
def image (bytes : List (BitVec 8)) : Silmaril.Process.Memory :=
  ⟨[⟨0x1000, 0x1000, ⟨true, false, true⟩⟩], Silmaril.Process.Memory.install ∅ 0x1000 bytes⟩

namespace RV64.Example

open Silmaril.RiscV

def first : Instr := .imm .add 10#5 0#5 40#12
def second : Instr := .imm .add 10#5 10#5 2#12
def code := [first, second]
def word := code.map Ext.Instr.ofBase
def bytes := word.flatMap Ext.encodeBytes
def initial : Ext.MState := ⟨⟨fun _ => 0, 0x1000⟩, image bytes⟩

def answer (v : Memory Ext.MState Ext.Outcome) : Option Word :=
  (read v).live?.map fun s => s.core.read 10#5

end RV64.Example

namespace X64.Example

open Silmaril.X86

def first : Instr := .movRI .rax 40#32
def second : Instr := .aluI .add .rax 2#32
def code := [first, second]
def word := code.map Ext.ofInstr
def bytes := word.flatMap Ext.encode
def initial : MState :=
  ⟨{ regs := fun _ => 0, rip := 0x1000, flags := ⟨none, none, none, none, none, none⟩ },
   image bytes⟩

def answer (v : Memory MState Ext.Outcome) : Option Word :=
  (read v).live?.map fun s => s.core.read .rax

end X64.Example
end Silmaril.Sim.MaurerISA
