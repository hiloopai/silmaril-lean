module

public import Silmaril.X86.CPUID.Wire.Defs
public import Silmaril.X86.CPUID.Codec.Thms
public import Silmaril.X86.Registers.ABI.Thms
import Silmaril.Proofs.X86.CPUID.Wire.Post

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

variable (c : CPUIDImplementation) (s : State)

theorem decode_instruction : Ext.Wire.decode instruction.bytes = some instruction := by decide

theorem exec_instruction (m : Process.Memory) :
    exec c.platform instruction s m = .ok (post c s) m := rfl

theorem post_frame :
    (post c s).flags = s.flags ∧ (post c s).fsBase = s.fsBase ∧ (post c s).rip = s.rip + 2 :=
  ⟨rfl, rfl, rfl⟩

theorem post_zero_extended :
    (post c s).read .rax = (reply c s).eax.toBitVec.setWidth 64 ∧
    (post c s).read .rbx = (reply c s).ebx.toBitVec.setWidth 64 ∧
    (post c s).read .rcx = (reply c s).ecx.toBitVec.setWidth 64 ∧
    (post c s).read .rdx = (reply c s).edx.toBitVec.setWidth 64 :=
  ⟨cpuidState_rax c s, cpuidState_rbx c s, cpuidState_rcx c s, cpuidState_rdx c s⟩

theorem post_read_other (r : Reg) (h : r ∉ writtenGprs) : (post c s).read r = s.read r :=
  Silmaril.Proofs.X86.CPUID.untouched c s r h

theorem post_framed_registers :
    Registers.selected framed_core (post c s) = Registers.selected framed_core s :=
  Silmaril.Proofs.X86.CPUID.frame c s

/-- The actual retired machine state decodes to the oracle answer on the
input observation taken before any of the writes. -/
theorem post_output : outputWords (post c s) = c.result (inputQuery s) :=
  Silmaril.Proofs.X86.CPUID.output c s

open Machine.ArchFragment (TotalRepr TotalParse)

theorem post_representation :
    TotalRepr.repr (c.result (inputQuery s)) = Registers.selected Sets.output_core (post c s) := by
  rw [← post_output]
  exact Machine.ArchFragment.repr_parse (Ty := CPUIDWords) _

theorem post_vendor (h : (inputQuery s).leaf = 0) :
    TotalParse.parse (Registers.selected Sets.vendor_core (post c s)) =
      VendorTriple.ofWords (c.result ⟨0, (inputQuery s).subleaf⟩) := by
  have hq : inputQuery s = ⟨0, (inputQuery s).subleaf⟩ := by rw [← h]
  exact congrArg VendorTriple.ofWords ((post_output c s).trans (congrArg c.result hq))

/-- A System V wrapper must account for RBX. Every other callee-saved
register is preserved by the instruction itself. -/
theorem sysv_saved_iff :
    sysv64.Preserved s.read (post c s).read ↔ (reply c s).ebx.toBitVec.setWidth 64 = s.read .rbx := by
  rw [Silmaril.Proofs.X86.CPUID.sysv_saved, (post_zero_extended c s).2.1]

end Silmaril.X86.CPUID
