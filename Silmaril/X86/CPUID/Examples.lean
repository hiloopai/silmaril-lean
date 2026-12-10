module

public import Silmaril.X86.CPUID
public import Silmaril.X86.CPUID.Fragment.Thms

/-! Regression examples for exact selections and refined codecs. -/
namespace Silmaril.X86.CPUID

open Silmaril.Machine.ArchFragment (SimplyRepresented PartialRepr TotalRepr PartialParse TotalParse)
open Silmaril.X86.Registers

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

example : VendorTriple -|> Registers Sets.vendor := inferInstance
example (k : Specs.TypedQuery) : Specs.TypedResult k -|> Registers Sets.output := inferInstance

example (v : VendorTriple) :
    TotalParse.parse (TotalRepr.repr v : Registers Sets.vendor) = v :=
  Machine.ArchFragment.parse_repr v

example (r : Registers Sets.leaf) :
    TotalRepr.repr (TotalParse.parse r : CPUIDLeaf) = r :=
  Machine.ArchFragment.repr_parse r

example (q : CPUIDQuery) :
    PartialRepr.repr? q = some (TotalRepr.repr q : Registers Sets.input) := rfl

example (r : Registers Sets.output) :
    PartialParse.parse? r = some (TotalParse.parse r : Leaf1) := rfl

example (v : VendorTriple) :
    (TotalRepr.repr v : Registers Sets.vendor) ⟨.edx, by decide⟩ = v.edx.toBitVec := rfl

private abbrev Intel := {v : VendorTriple // v = .genuineIntel}

example (v : Intel) :
    PartialParse.parse? (TotalRepr.repr v : Registers Sets.vendor) = some v :=
  PartialParse.complete _ _ (TotalRepr.sound _ _ rfl)

example :
    (PartialParse.parse? (TotalRepr.repr VendorTriple.authenticAMD : Registers Sets.vendor) :
      Option Intel) = none := rfl

example : (Machine.ArchFragment.checkedRepr (· = VendorTriple.genuineIntel)
    VendorTriple.authenticAMD : Option (Registers Sets.vendor)) = none := rfl

example (v : VendorTriple) (r : Registers Sets.vendor) :
    (PartialRepr.guard (Regs := Registers Sets.vendor) (· = VendorTriple.genuineIntel)).repr? v = some r ↔
      v = VendorTriple.genuineIntel ∧ SimplyRepresented.related v r :=
  Machine.ArchFragment.checkedRepr_iff _ v r

example (s : Features.State) (extra : Nat) :
    inputQuery (WithExtra.mk s extra) = inputQuery s.core := rfl

example (s : State) :
    letI : Implements State Sets.input := Machine.ArchFragment.Implements.restrict Sets.input_core
    TotalParse.parse (Registers.read Sets.input s) = inputQuery s := rfl

/-- A vendor observation can be decoded directly out of the retired file. -/
example (c : CPUIDImplementation) (s : State) (h : (inputQuery s).leaf = 0) :
    TotalParse.parse (selected Sets.vendor_core (WithExtra.mk (post c s) (42 : Nat))) =
      VendorTriple.ofWords (c.result ⟨0, (inputQuery s).subleaf⟩) :=
  post_vendor c s h

example (c : CPUIDImplementation) (s : State) :
    savedView sysv64 (post c s) = savedView sysv64 s ↔
      (reply c s).ebx.toBitVec.setWidth 64 = s.read .rbx :=
  (preserved_iff sysv64 s (post c s)).symm.trans (sysv_saved_iff c s)

end Silmaril.X86.CPUID
