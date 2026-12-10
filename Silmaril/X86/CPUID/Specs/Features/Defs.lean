module

public import Silmaril.X86.CPUID.Specs.Sets.Defs

/-! Feature coordinates shared by requirements, MSR gates and CPU profiles. -/

@[expose] public section
namespace Silmaril.X86.CPUID.Specs

abbrev OutputWord := CPUID.OutputWord
namespace OutputWord
export CPUID.OutputWord (eax ebx ecx edx)
abbrev get (o : OutputWord) (w : CPUIDWords) : UInt32 := CPUID.OutputWord.get o w
end OutputWord

structure Coordinate where
  query : CPUIDQuery
  output : OutputWord
  deriving DecidableEq, Repr

def Coordinate.read (k : Coordinate) (c : Oracle) : UInt32 := k.output.get (c k.query)

/-- Leaf 7 additionally enumerates its highest subleaf in 7.0:EAX. -/
def Coordinate.supported (k : Coordinate) (p : QueryPolicy) (c : Oracle) : Bool :=
  p.supports c k.query &&
    (k.query.leaf != 7 || (p.supports c ⟨7, 0⟩ && k.query.subleaf ≤ (c ⟨7, 0⟩).eax))

/-- A single witness must satisfy the bundle, support this coordinate, and
return the requested value. Unavailable coordinates have no possible bits. -/
def possibleBit (B : BundleSpec) (p : QueryPolicy) (k : Coordinate) (i : Fin 32)
    (value : Bool) : Prop :=
  ∃ c, B c ∧ k.supported p c ∧ (k.read c).toNat.testBit i.val = value

/-- A selection of QEMU CPUID feature words. Each designates one 32-bit output. -/
inductive FeatureWord where
  | leaf1Ecx | leaf1Edx | leaf7Ebx | leaf7Ecx | leaf7Edx | leaf7Sub1Eax
  | leaf80000001Ecx | leaf80000001Edx
  deriving DecidableEq, Repr

def FeatureWord.coord : FeatureWord → Coordinate
  | .leaf1Ecx => ⟨⟨1, 0⟩, .ecx⟩
  | .leaf1Edx => ⟨⟨1, 0⟩, .edx⟩
  | .leaf7Ebx => ⟨⟨7, 0⟩, .ebx⟩
  | .leaf7Ecx => ⟨⟨7, 0⟩, .ecx⟩
  | .leaf7Edx => ⟨⟨7, 0⟩, .edx⟩
  | .leaf7Sub1Eax => ⟨⟨7, 1⟩, .eax⟩
  | .leaf80000001Ecx => ⟨⟨0x80000001, 0⟩, .ecx⟩
  | .leaf80000001Edx => ⟨⟨0x80000001, 0⟩, .edx⟩

inductive FeatureNeed where
  | fpu | vme | apic | sse | sse2 | sse3 | avx | hle | rtm | avx2 | nx
  deriving DecidableEq, Repr

def FeatureNeed.location : FeatureNeed → FeatureWord × Fin 32
  | .fpu => (.leaf1Edx, 0)
  | .vme => (.leaf1Edx, 1)
  | .apic => (.leaf1Edx, 9)
  | .sse => (.leaf1Edx, 25)
  | .sse2 => (.leaf1Edx, 26)
  | .sse3 => (.leaf1Ecx, 0)
  | .avx => (.leaf1Ecx, 28)
  | .hle => (.leaf7Ebx, 4)
  | .rtm => (.leaf7Ebx, 11)
  | .avx2 => (.leaf7Ebx, 5)
  | .nx => (.leaf80000001Edx, 20)

def FeatureNeed.coord (f : FeatureNeed) := f.location.1.coord

def FeatureNeed.advertised (f : FeatureNeed) (w : CPUIDWords) : Bool :=
  (f.coord.output.get w).toNat.testBit f.location.2.val

def featureResultSpec (f : FeatureNeed) : ResultSpec :=
  fun q w => q = f.coord.query → f.advertised w

/-- Advertisement under a support policy. Instruction usability can have
additional requirements such as OS management of extended processor state. -/
def FeatureNeed.present (f : FeatureNeed) (p : QueryPolicy) (c : Oracle) : Bool :=
  f.coord.supported p c && f.advertised (c f.coord.query)

/-- A list of requirements ordered by reverse inclusion. -/
structure Requirements where
  features : List FeatureNeed

instance : LE Requirements := ⟨fun a b => b.features ⊆ a.features⟩

instance : ProvidesSpec Requirements QueryPolicy where
  spec a p c := ∀ f ∈ a.features, f.present p c

/-- A snapshot. 'some' asserts an implemented register with the given value. -/
abbrev MSRState := UInt32 → Option UInt64

def MSRState.setBitAt (s : MSRState) (addr : UInt32) (i : Fin 64) : Bool :=
  (s addr).any fun w => w.toNat.testBit i.val

/-- State-dependent query visibility can be combined with an enumeration. -/
def visibleRead? (v : MSRState → CPUIDQuery → Bool) (s : MSRState)
    (p : QueryPolicy) (c : Oracle) (q : CPUIDQuery) : Option CPUIDWords :=
  if v s q then p.read? c q else none

/-- An active gate requires a supported feature bit to report zero.
An inactive gate imposes no constraint on the bit. -/
def clearBitWhen (active : MSRState → Bool) (k : Coordinate) (i : Fin 32)
    (s : MSRState) (p : QueryPolicy) : BundleSpec :=
  fun c => active s → (k.supported p c && (k.read c).toNat.testBit i.val) = false

def clearWhen (active : MSRState → Bool) (f : FeatureNeed)
    (s : MSRState) (p : QueryPolicy) : BundleSpec :=
  clearBitWhen active f.coord f.location.2 s p

def tsxCtrl : UInt32 := 0x122

def tsxCpuidClear (s : MSRState) : Bool := s.setBitAt tsxCtrl 1

/-- Intel IA32_TSX_CTRL.TSX_CPUID_CLEAR suppresses HLE and RTM advertisement. -/
def tsxEffect (s : MSRState) (p : QueryPolicy) : BundleSpec :=
  (clearWhen tsxCpuidClear .hle s p).inter (clearWhen tsxCpuidClear .rtm s p)

/-- Constrain the bundles by any state-dependent effect. -/
def constrain (effect : MSRState → BundleSpec) (s : MSRState) (B : BundleSpec) : BundleSpec :=
  B.inter (effect s)

end Silmaril.X86.CPUID.Specs
