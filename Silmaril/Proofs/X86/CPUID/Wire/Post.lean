module

public import Silmaril.X86.CPUID.Wire.Defs
public import Silmaril.X86.CPUID.Codec.Thms
public import Silmaril.X86.Registers.ABI.Thms

public section
namespace Silmaril.Proofs.X86.CPUID
open Silmaril.X86 Silmaril.X86.CPUID Silmaril.X86.Ext.Wire
open Silmaril.X86.Registers (selected GprView)

variable (c : CPUIDImplementation) (s : State)

theorem output (c : CPUIDImplementation) (s : State) : outputWords (post c s) = reply c s := by
  rw [outputWords_state]
  simp [post, State.read, cpuidState, Ext.Sz.read, Ext.Sz.write, State.write,
    CPUIDImplementation.platform, reply, inputQuery_state, CPUIDWords.toReply, CPUIDWords.ofReply]

theorem untouched (r : Reg) (h : r ∉ writtenGprs) :
    (post c s).read r = s.read r := by
  simp [writtenGprs] at h
  change (cpuidState c.platform s).read r = _
  simp [cpuidState, Ext.Sz.write, h.1, h.2.1, h.2.2.1, h.2.2.2]

theorem frame : selected framed_core (post c s) = selected framed_core s := by
  funext ⟨r, hr⟩
  cases r <;> simp [framed] at hr
  case gpr v _ =>
    have h := untouched c s v.parent hr
    change v.read (post c s).read = v.read s.read
    cases v <;> simp_all [GprView.read, GprView.parent] <;> rfl

theorem sysv_saved :
    sysv64.Preserved s.read (post c s).read ↔ (post c s).read .rbx = s.read .rbx := by
  constructor
  · exact fun h => h .rbx (by decide)
  · intro h r hr
    rcases (sysv64_mem_calleeSaved r).mp hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact h
    all_goals exact untouched c s _ (by decide)

end Silmaril.Proofs.X86.CPUID
