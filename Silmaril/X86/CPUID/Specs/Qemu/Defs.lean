module

public import Silmaril.X86.CPUID.Specs.Features.Defs

/-! Finite alternatives of partial QEMU-style CPU profiles. -/

@[expose] public section
namespace Silmaril.X86.CPUID.Specs

structure WordConstraint where
  word : FeatureWord
  required : UInt32
  excluded : UInt32 := 0
  deriving DecidableEq, Repr

def WordConstraint.accepts (k : WordConstraint) (p : QueryPolicy) (c : Oracle) : Bool :=
  let w := k.word.coord.read c
  k.word.coord.supported p c && (w &&& k.required == k.required) && (w &&& k.excluded == 0)

/-- Conjunctive observations. Omitted fields and unmasked bits are unconstrained. -/
structure CpuProfile where
  vendor : Option VendorTriple := none
  signature : Option UInt32 := none
  maxima : Option Maxima := none
  words : List WordConstraint := []
  deriving DecidableEq, Repr

def CpuProfile.accepts (x : CpuProfile) (p : QueryPolicy) (c : Oracle) : Bool :=
  x.vendor.all (fun v => p.supports c ⟨0, 0⟩ && VendorTriple.ofWords (c ⟨0, 0⟩) == v) &&
  x.signature.all (fun id => p.supports c ⟨1, 0⟩ && (c ⟨1, 0⟩).eax == id) &&
  x.maxima.all (fun m => p.reported c == m && p.supports c ⟨0, 0⟩ &&
    (m.extended.isNone || p.supports c ⟨0x80000000, 0⟩)) &&
  x.words.all (fun k => k.accepts p c)

structure QemuCpuConfig where
  alternatives : List CpuProfile
  deriving DecidableEq, Repr

def QemuCpuConfig.accepts (x : QemuCpuConfig) (p : QueryPolicy) (c : Oracle) : Bool :=
  x.alternatives.any fun a => a.accepts p c

def QemuCpuConfig.satisfies (x : QemuCpuConfig) (p : QueryPolicy) : BundleSpec :=
  fun c => x.accepts p c

instance : LE QemuCpuConfig := ⟨fun x y => x.alternatives ⊆ y.alternatives⟩

instance : ProvidesSpec QemuCpuConfig QueryPolicy := ⟨QemuCpuConfig.satisfies⟩

/-- Selected static fields of QEMU 9.2.0 Haswell-v1 and Haswell-v2 (noTSX).
See the Specs guide for the source, mask meanings and scope. -/
def haswellProfile (noTSX : Bool) : CpuProfile where
  vendor := some .genuineIntel
  signature := some (if noTSX then 0x306c1 else 0x306c4)
  maxima := some ⟨0xd, some 0x80000008⟩
  words := [
    ⟨.leaf1Edx, 0x06000203, 0⟩,
    ⟨.leaf1Ecx, 0x10000001, 0⟩,
    ⟨.leaf80000001Edx, 0x00100000, 0⟩,
    if noTSX then ⟨.leaf7Ebx, 0x20, 0x810⟩ else ⟨.leaf7Ebx, 0x830, 0⟩]

def haswellV1 : QemuCpuConfig := ⟨[haswellProfile false]⟩
def haswellV2 : QemuCpuConfig := ⟨[haswellProfile true]⟩
def haswellEither : QemuCpuConfig := ⟨[haswellProfile false, haswellProfile true]⟩

end Silmaril.X86.CPUID.Specs
