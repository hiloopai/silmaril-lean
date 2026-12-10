module

public import Silmaril.X86.CPUID.Specs

/-!
# CPUID abstract data and the existing wire machine

The abstract implementation is plugged into the existing `Platform` oracle without changing the
wire semantics.  The lemmas below expose the four architectural writes and the preserved frame.
-/

@[expose] public section

namespace Silmaril.X86.CPUID

open Silmaril.X86
open Silmaril.X86.Ext.Wire

@[simp] theorem platform_cpuid (c : CPUIDImplementation) (leaf subleaf : BitVec 32) :
    c.platform.cpuid leaf subleaf = cpuidResult c leaf subleaf := rfl

@[simp] theorem platform_query (c : CPUIDImplementation) (leaf subleaf : BitVec 32) :
    c.platform.cpuid leaf subleaf =
      (c.result ⟨UInt32.ofBitVec leaf, UInt32.ofBitVec subleaf⟩).toReply := rfl

/-- CPUID writes EAX as the zero-extended abstract result. -/
theorem cpuidState_rax (c : CPUIDImplementation) (s : State) :
    (cpuidState c.platform s).read .rax =
      (c.result ⟨UInt32.ofBitVec (Ext.Sz.d.read s .rax),
        UInt32.ofBitVec (Ext.Sz.d.read s .rcx)⟩).eax.toBitVec.setWidth 64 := by
  simp [cpuidState, CPUIDImplementation.platform, Ext.Sz.write, CPUIDWords.toReply]

/-- CPUID writes EBX as the zero-extended abstract result. -/
theorem cpuidState_rbx (c : CPUIDImplementation) (s : State) :
    (cpuidState c.platform s).read .rbx =
      (c.result ⟨UInt32.ofBitVec (Ext.Sz.d.read s .rax),
        UInt32.ofBitVec (Ext.Sz.d.read s .rcx)⟩).ebx.toBitVec.setWidth 64 := by
  simp [cpuidState, CPUIDImplementation.platform, Ext.Sz.write, CPUIDWords.toReply]

/-- CPUID writes ECX as the zero-extended abstract result. -/
theorem cpuidState_rcx (c : CPUIDImplementation) (s : State) :
    (cpuidState c.platform s).read .rcx =
      (c.result ⟨UInt32.ofBitVec (Ext.Sz.d.read s .rax),
        UInt32.ofBitVec (Ext.Sz.d.read s .rcx)⟩).ecx.toBitVec.setWidth 64 := by
  simp [cpuidState, CPUIDImplementation.platform, Ext.Sz.write, CPUIDWords.toReply]

/-- CPUID writes EDX as the zero-extended abstract result. -/
theorem cpuidState_rdx (c : CPUIDImplementation) (s : State) :
    (cpuidState c.platform s).read .rdx =
      (c.result ⟨UInt32.ofBitVec (Ext.Sz.d.read s .rax),
        UInt32.ofBitVec (Ext.Sz.d.read s .rcx)⟩).edx.toBitVec.setWidth 64 := by
  simp [cpuidState, CPUIDImplementation.platform, Ext.Sz.write, CPUIDWords.toReply]

@[simp] theorem cpuidState_flags (c : CPUIDImplementation) (s : State) :
    (cpuidState c.platform s).flags = s.flags := rfl

@[simp] theorem cpuidState_rip (c : CPUIDImplementation) (s : State) :
    (cpuidState c.platform s).rip = s.rip := rfl

end Silmaril.X86.CPUID
