module

public import Silmaril.X86.CPUID.Pages

@[expose] public section

namespace Silmaril.X86.CPUID.Pages

example : Payload12.pack Payload12.genuineIntel = CPUID.VendorTriple.genuineIntel := by
  simp

example : Payload12.pack Payload12.authenticAMD = CPUID.VendorTriple.authenticAMD := by
  simp

example (x : Payload12) : Payload12.unpack (Payload12.pack x) = x := by
  simp

example (x : Leaf0Page) : Leaf0Page.ofWords (Leaf0Page.toWords x) = x := by
  simp

example (x : Leaf1Page) : Leaf1Page.ofWords (Leaf1Page.toWords x) = x := by
  simp

example (x : DeterministicCachePage) :
    DeterministicCachePage.ofWords (DeterministicCachePage.toWords x) = x := by
  simp

example : Leaf1Ecx.avx (UInt32.toBitSet (UInt32.ofNat (1 <<< 28))) = true := by
  rfl

example : (BitSet.ofNat 32 0x12345678).sliceBits 8 8 =
    BitSet.ofNat 8 0x56 := by
  decide

example : PageId.ofQuery ⟨0x15, 0⟩ = some .timing := by
  rfl

example : decode ⟨0x99, 7⟩ ⟨1, 2, 3, 4⟩ =
    TypedPage.raw ⟨⟨0x99, 7⟩, ⟨1, 2, 3, 4⟩⟩ := by
  rfl

end Silmaril.X86.CPUID.Pages
