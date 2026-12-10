module

public import Silmaril.X86.CPUID.Codec.Defs

public section
namespace Silmaril.X86.CPUID

open Silmaril.X86.Registers
open Silmaril.Machine.ArchFragment (TotalParse TotalRepr)

/-- The vendor subset reads EBX/EDX/ECX, independently of the reported maximum. -/
theorem vendor_projection (x : Registers Sets.output) :
    TotalParse.parse (Machine.ArchFragment.Registers.restrict Sets.vendor_output x) =
      (TotalParse.parse x : Leaf0).vendor := rfl

theorem leaf_projection (x : Registers Sets.input) :
    (TotalParse.parse (Machine.ArchFragment.Registers.restrict Sets.leaf_input x) : CPUIDLeaf).value =
      (TotalParse.parse x : CPUIDQuery).leaf := rfl

theorem inputQuery_state (s : State) :
    inputQuery s = ⟨UInt32.ofBitVec (Ext.Sz.d.read s .rax), UInt32.ofBitVec (Ext.Sz.d.read s .rcx)⟩ := rfl

theorem outputWords_state (s : State) :
    outputWords s = CPUIDWords.ofReply
      ⟨Ext.Sz.d.read s .rax, Ext.Sz.d.read s .rbx, Ext.Sz.d.read s .rcx, Ext.Sz.d.read s .rdx⟩ := rfl

end Silmaril.X86.CPUID
