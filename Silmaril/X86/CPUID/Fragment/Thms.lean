module

public import Silmaril.X86.CPUID.Wire.Thms
public import Silmaril.X86.Registers.Fragment.Thms
public import Silmaril.X86.Model.Profile

/-! CPUID in the existing feature machine. This optional bridge also
imports the architecture fragment and the executable processor profiles. -/

public section
namespace Silmaril.X86.CPUID

/-- Only the core changes. This includes the two-byte RIP advance. -/
theorem step_cpuid (cpu : Cpu) (c : CPUIDImplementation) (hp : cpu.platform = c.platform)
    {exit : Word} {m : Features.MState} {rest : List Byte}
    (hw : fetchWindow m.memory maxInstrLength m.state.core.rip.toNat = 0x0f :: 0xa2 :: rest)
    (hx : m.memory.Permitted .execute m.state.core.rip.toNat 2) :
    cpu.config.step exit m = .retired ⟨m.state.setCore (post c m.state.core), m.memory⟩ := by
  rw [cpu.step_cpuid hw hx, hp]
  rfl

theorem step_output (c : CPUIDImplementation) (s : Features.State) :
    outputWords (s.setCore (post c s.core)) = c.result (inputQuery s) :=
  post_output c s.core

theorem input_cells (s : Features.State) :
    inputQuery s =
      ⟨UInt32.ofBitVec ((Machine.ArchFragment.X86.fields.get s (.gpr .rax)).setWidth 32),
       UInt32.ofBitVec ((Machine.ArchFragment.X86.fields.get s (.gpr .rcx)).setWidth 32)⟩ := rfl

end Silmaril.X86.CPUID
