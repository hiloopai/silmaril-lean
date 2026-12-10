module

public import Silmaril.X86.CPUID.Wire

@[expose] public section
namespace Silmaril.X86.CPUID

open Silmaril.Machine.ArchFragment

example : VendorTriple.ofWords (VendorTriple.toWords VendorTriple.genuineIntel) =
    VendorTriple.genuineIntel := by simp

example : Leaf1.hasSse ⟨0, 0, 0, UInt32.ofNat (1 <<< 25)⟩ = true := by rfl
example : Leaf1.hasAvx ⟨0, 0, UInt32.ofNat (1 <<< 28), 0⟩ = true := by rfl
example (x : Leaf1) : Leaf1.ofWords (Leaf1.toWords x) = x := by simp
example (x : VendorTriple) :
    Leaf1.ofWords (Leaf1.toWords ⟨0, x.ebx, x.ecx, x.edx⟩) =
      ⟨0, x.ebx, x.ecx, x.edx⟩ := by simp

example (w : CPUIDWords) : Leaf0.toWords (Leaf0.ofWords w) = w := by simp
example (v : VendorTriple) :
    (Leaf0.ofWords (⟨7, v.ebx, v.ecx, v.edx⟩ : CPUIDWords)).maximum = 7 := by rfl
example (c : CPUIDImplementation) (leaf subleaf : BitVec 32) :
    cpuidResult c leaf subleaf = c.platform.cpuid leaf subleaf := by rfl

example : RegisterSet.subset RegisterSet.cpuid0 (RegisterSet.union RegisterSet.cpuid0
    RegisterSet.cpuid1) := RegisterSet.subset_union_left _ _
example : RegisterSet.subset RegisterSet.cpuid1 (RegisterSet.union RegisterSet.cpuid0
    RegisterSet.cpuid1) := RegisterSet.subset_union_right _ _

example (w : CPUIDWords) :
    CPUIDRegisters.toWords (CPUIDWords.toRegisters w) = w :=
  CPUIDRegisters.toWords_toRegisters w
example (r : CPUIDRegisters) :
    CPUIDRegisters.toWords r = r.toWords := rfl
example (x : Leaf1) :
    CPUIDRegisters.toLeaf1 (Leaf1.toRegisters x) = x :=
  CPUIDRegisters.toLeaf1_toRegisters x
example (q : CPUIDQuery) :
    CPUIDInputRegisters.toQuery (CPUIDQuery.toRegisters q) = q :=
  CPUIDInputRegisters.toQuery_toRegisters q

end Silmaril.X86.CPUID
