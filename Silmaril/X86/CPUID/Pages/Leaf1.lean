module

public import Silmaril.X86.CPUID.Pages.Word

/-!
# CPUID leaf 1: version, topology hints and feature bits

The four words stay lossless.  The named accessors are typed views over those
words, so reserved and unrecognized bits are never discarded.
-/

@[expose] public section

namespace Silmaril.X86.CPUID.Pages

bitset_decl Leaf1Eax : 32 {
  stepping : 0 + 4, model : 4 + 4, family : 8 + 4 { extended = 15 },
  processorType : 12 + 2 { oem = 0, overdrive = 1, dual = 2 },
  _ : 14 + 2, extendedModel : 16 + 4, extendedFamily : 20 + 8, _ : 28 + 4
}

bitset_decl Leaf1Ebx : 32 {
  brandIndex : 0 + 8, clflushUnits : 8 + 8, apicIdSpace : 16 + 8, initialApicId : 24 + 8
}

/-- Encoded in units of eight bytes. Check CLFSH before using it. -/
def Leaf1Ebx.clflushBytes (x : Leaf1Ebx) : Nat := 8 * x.clflushUnits.bits.toNat

bitset_decl Leaf1Ecx : 32 {
  sse3 @ 0, pclmulqdq @ 1, dtes64 @ 2, monitor @ 3,
  dsCpl @ 4, vmx @ 5, smx @ 6, eist @ 7,
  tm2 @ 8, ssse3 @ 9, cnxtId @ 10, sdbg @ 11,
  fma @ 12, cmpxchg16b @ 13, xtpr @ 14, pdcm @ 15,
  _ : 16 + 1, pcid @ 17, dca @ 18, sse41 @ 19,
  sse42 @ 20, x2apic @ 21, movbe @ 22, popcnt @ 23,
  tscDeadline @ 24, aesni @ 25, xsave @ 26, osxsave @ 27,
  avx @ 28, f16c @ 29, rdrand @ 30, hypervisor @ 31
}

bitset_decl Leaf1Edx : 32 {
  fpu @ 0, vme @ 1, de @ 2, pse @ 3,
  tsc @ 4, msr @ 5, pae @ 6, mce @ 7,
  cx8 @ 8, apic @ 9, _ : 10 + 1, sep @ 11,
  mtrr @ 12, pge @ 13, mca @ 14, cmov @ 15,
  pat @ 16, pse36 @ 17, psn @ 18, clfsh @ 19,
  _ : 20 + 1, ds @ 21, acpi @ 22, mmx @ 23,
  fxsr @ 24, sse @ 25, sse2 @ 26, ss @ 27,
  htt @ 28, tm @ 29, _ : 30 + 1, pbe @ 31
}

/-- Display family/model rules in Intel SDM chapter 21 (base family 6 or 15).
    AMD extends the model only for base family 15. -/
structure Signature where
  family : Nat
  model : Nat
  stepping : Nat
  deriving DecidableEq, Repr

def Leaf1Eax.signature (x : Leaf1Eax) (profile : Profile := .intel) : Signature :=
  let f := x.family.bits.toNat
  let family := if f = 15 then f + x.extendedFamily.bits.toNat else f
  let high := if f == 15 || (profile == .intel && f == 6) then x.extendedModel.bits.toNat else 0
  ⟨family, 16 * high + x.model.bits.toNat, x.stepping.bits.toNat⟩

structure Leaf1Page where
  eax : Leaf1Eax
  ebx : Leaf1Ebx
  ecx : Leaf1Ecx
  edx : Leaf1Edx
  deriving DecidableEq, Repr

namespace Leaf1Page

def toWords (x : Leaf1Page) : CPUIDWords :=
  ⟨x.eax.toWord, x.ebx.toWord, x.ecx.toWord, x.edx.toWord⟩

def ofWords (w : CPUIDWords) : Leaf1Page :=
  ⟨.ofWord w.eax, .ofWord w.ebx, .ofWord w.ecx, .ofWord w.edx⟩

def toLeaf1 (x : Leaf1Page) : Leaf1 := Leaf1.ofWords x.toWords
def ofLeaf1 (x : Leaf1) : Leaf1Page := ofWords x.toWords

@[simp] theorem of_to (x : Leaf1Page) : ofWords (toWords x) = x := rfl
@[simp] theorem to_of (w : CPUIDWords) : toWords (ofWords w) = w := rfl
@[simp] theorem ofLeaf1_toLeaf1 (x : Leaf1Page) : ofLeaf1 (toLeaf1 x) = x := rfl
@[simp] theorem toLeaf1_ofLeaf1 (x : Leaf1) : toLeaf1 (ofLeaf1 x) = x := rfl

theorem stepping_eq (x : Leaf1Page) :
    UInt32.ofNat x.eax.stepping.bits.toNat = x.toLeaf1.stepping := by
  simp [Leaf1Eax.stepping, Leaf1Eax.stepping.range, Bitfield.Slice.read, Leaf1.stepping,
    toLeaf1, Leaf1.ofWords, toWords, Nat.shiftRight_eq_div_pow]
  rfl

theorem model_eq (x : Leaf1Page) :
    UInt32.ofNat x.eax.model.bits.toNat = x.toLeaf1.model := by
  simp [Leaf1Eax.model, Leaf1Eax.model.range, Bitfield.Slice.read, Leaf1.model,
    toLeaf1, Leaf1.ofWords, toWords, Nat.shiftRight_eq_div_pow]
  rfl

theorem family_eq (x : Leaf1Page) :
    UInt32.ofNat x.eax.family.bits.toNat = x.toLeaf1.family := by
  simp [Leaf1Eax.family, Leaf1Eax.family.range, Bitfield.Slice.read, Leaf1.family,
    toLeaf1, Leaf1.ofWords, toWords, Nat.shiftRight_eq_div_pow]
  rfl

theorem fpu_eq (x : Leaf1Page) : x.edx.fpu = x.toLeaf1.hasFpu := rfl
theorem vme_eq (x : Leaf1Page) : x.edx.vme = x.toLeaf1.hasVme := rfl
theorem apic_eq (x : Leaf1Page) : x.edx.apic = x.toLeaf1.hasApic := rfl
theorem sse_eq (x : Leaf1Page) : x.edx.sse = x.toLeaf1.hasSse := rfl
theorem sse2_eq (x : Leaf1Page) : x.edx.sse2 = x.toLeaf1.hasSse2 := rfl
theorem sse3_eq (x : Leaf1Page) : x.ecx.sse3 = x.toLeaf1.hasSse3 := rfl
theorem avx_eq (x : Leaf1Page) : x.ecx.avx = x.toLeaf1.hasAvx := rfl

end Leaf1Page

end Silmaril.X86.CPUID.Pages
