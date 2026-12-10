module

public import Silmaril.X86.CPUID.Defs

@[expose] public section
namespace Silmaril.X86.CPUID

example : VendorTriple.ofWords (VendorTriple.toWords VendorTriple.genuineIntel) =
    VendorTriple.genuineIntel := by simp
example : Leaf1.hasSse ⟨0, 0, 0, 1 <<< 25⟩ = true := by rfl
example : Leaf1.hasAvx ⟨0, 0, 1 <<< 28, 0⟩ = true := by rfl
example (x : Leaf1) : Leaf1.ofWords (Leaf1.toWords x) = x := by simp
example (x : VendorTriple) : Leaf1.ofWords (Leaf1.toWords ⟨0, x.ebx, x.ecx, x.edx⟩) =
    ⟨0, x.ebx, x.ecx, x.edx⟩ := by simp

end Silmaril.X86.CPUID
