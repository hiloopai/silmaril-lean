module

public import Silmaril.X86.CPUID.Codec.Defs

/-! The unprefixed two-byte CPUID instruction in the local wire machine. -/

@[expose] public section
namespace Silmaril.X86.CPUID

def instruction : Ext.Wire.Decoded := ⟨.cpuid, [0x0f, 0xa2]⟩

def post (c : CPUIDImplementation) (s : State) : State :=
  { Ext.Wire.cpuidState c.platform s with rip := s.rip + 2 }

def reply (c : CPUIDImplementation) (s : State) : CPUIDWords := c.result (inputQuery s)

def writtenGprs : List Reg := [.rax, .rbx, .rcx, .rdx]

/-- All integer aliases backed by an untouched register. -/
def framed : Registers.RegisterSet
  | .gpr v => decide (v.parent ∉ writtenGprs)
  | _ => false

theorem framed_core : framed.subset Registers.RegisterSet.core := by
  intro r h
  cases r <;> simp_all [framed, Registers.RegisterSet.core]

end Silmaril.X86.CPUID
