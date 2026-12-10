module

public import Silmaril.X86.CPUID.Defs

@[expose] public section
namespace Silmaril.X86.CPUID

example : VendorTriple.ofWords (VendorTriple.toWords VendorTriple.genuineIntel) =
    VendorTriple.genuineIntel := by simp
example : Leaf1.hasSse ⟨0, 0, 0, UInt32.ofNat (1 <<< 25)⟩ = true := by rfl
example : Leaf1.hasAvx ⟨0, 0, UInt32.ofNat (1 <<< 28), 0⟩ = true := by rfl
example (x : Leaf1) : Leaf1.ofWords (Leaf1.toWords x) = x := by simp
example (x : VendorTriple) : Leaf1.ofWords (Leaf1.toWords ⟨0, x.ebx, x.ecx, x.edx⟩) =
    ⟨0, x.ebx, x.ecx, x.edx⟩ := by simp

end Silmaril.X86.CPUID

namespace Silmaril.X86.CPUID

example (w : CPUIDWords) : Leaf0.toWords (Leaf0.ofWords w) = w := by simp
example (v : VendorTriple) :
    (Leaf0.ofWords (⟨7, v.ebx, v.ecx, v.edx⟩ : CPUIDWords)).maximum = 7 := by rfl
example (c : CPUIDImplementation) (leaf subleaf : BitVec 32) :
    cpuidResult c leaf subleaf = (c.platform.cpuid leaf subleaf) := by rfl
example (a b : RegisterSet) : a.Subset (a.includes b) := RegisterSet.subset_union_left _ _
example (a b : RegisterSet) : b.Subset (a.includes b) := RegisterSet.subset_union_right _ _

end Silmaril.X86.CPUID

namespace Silmaril.X86.CPUID

example (P : CPUIDSet) : P ≤ P := CPUIDSet.le_refl P
example (maximum leaf : UInt32) : CPUIDSet.leafAvailable maximum leaf ↔ leaf.toNat ≤ maximum.toNat := Iff.rfl
example : CPUIDSet.bit 1 0 (fun w => w.ecx) 28 true
    ⟨1, 0⟩ ⟨0, 0, UInt32.ofNat (1 <<< 28), 0⟩ := by
  simp [CPUIDSet.bit, CPUIDSet.at, Leaf1.bit]; decide

end Silmaril.X86.CPUID
