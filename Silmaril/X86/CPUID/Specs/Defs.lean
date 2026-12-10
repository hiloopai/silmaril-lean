module

public import Silmaril.X86.CPUID.Defs

@[expose] public section
namespace Silmaril.X86.CPUID.Specs

/-! # CPUID model sets, ranges, and partial specifications

This module is deliberately independent of register storage and of the earlier
`CPUIDSet` convenience definition.  It describes raw query-indexed observations,
then layers interpretation and lawfulness on top.
-/

/-- The architectural classes used when deciding whether a leaf is in a model's
advertised range.  `exceptional` covers architecturally special leaves such as
`0x40000000` (hypervisor) without conflating them with ordinary basic leaves. -/
inductive RangeClass where
  | basic | extended | hypervisor | vendor | exceptional | unknown
  deriving DecidableEq, Repr

/-- Classify a raw 32-bit CPUID leaf without throwing away high-bit information. -/
def classify (leaf : UInt32) : RangeClass :=
  let n := leaf.toNat
  if n < 0x40000000 then .basic
  else if n < 0x40000100 then .hypervisor
  else if n < 0x80000000 then .vendor
  else if n < 0xC0000000 then .extended
  else if n < 0xC0000100 then .exceptional
  else .unknown

/-- A model's independently reported basic and extended maxima. -/
structure Maxima where
  basic : UInt32
  extended : UInt32
  deriving DecidableEq, Repr

/-- A model may admit a finite prefix, all subleaves, or no subleaf. -/
inductive SubleafPolicy where
  | none
  | upTo (maximum : UInt32)
  | arbitrary
  deriving DecidableEq, Repr

/-- A reasoned range decision, with a witness for successful range checks. -/
inductive RangeDecision where
  | available (kind : RangeClass) (witness : UInt32)
  | unavailable (kind : RangeClass) (reason : String)
  deriving Repr

/-- Explicit policies for leaves whose subleaf behavior is not uniform. -/
structure QueryPolicy where
  maxima : Maxima
  basicSubleaf : UInt32 → SubleafPolicy
  extendedSubleaf : UInt32 → SubleafPolicy
  hypervisorSubleaf : SubleafPolicy
  vendorSubleaf : SubleafPolicy
  exceptionalSubleaf : SubleafPolicy
  
namespace QueryPolicy

def subleafPolicy (p : QueryPolicy) (leaf : UInt32) : SubleafPolicy :=
  match classify leaf with
  | .basic => p.basicSubleaf leaf
  | .extended => p.extendedSubleaf leaf
  | .hypervisor => p.hypervisorSubleaf
  | .vendor => p.vendorSubleaf
  | .exceptional => p.exceptionalSubleaf
  | .unknown => .none

def maxFor (p : QueryPolicy) (leaf : UInt32) : UInt32 :=
  match classify leaf with
  | .basic => p.maxima.basic
  | .extended => p.maxima.extended
  | _ => leaf

/-- Range membership is explicit about class and maximum; no high-bit leaf is
silently treated as a basic leaf. -/
def inRange (p : QueryPolicy) (leaf : UInt32) : Bool :=
  match classify leaf with
  | .basic => leaf.toNat ≤ p.maxima.basic.toNat
  | .extended => leaf.toNat ≤ p.maxima.extended.toNat
  | .hypervisor | .vendor | .exceptional => true
  | .unknown => false

def subleafAllowed (p : QueryPolicy) (leaf subleaf : UInt32) : Bool :=
  match p.subleafPolicy leaf with
  | .none => subleaf.toNat = 0
  | .upTo n => subleaf.toNat ≤ n.toNat
  | .arbitrary => true

def decide (p : QueryPolicy) (q : CPUIDQuery) : RangeDecision :=
  if p.inRange q.leaf then
    if p.subleafAllowed q.leaf q.subleaf then
      .available (classify q.leaf) q.leaf
    else .unavailable (classify q.leaf) "subleaf policy rejects query"
  else .unavailable (classify q.leaf) "leaf is outside advertised range"

end QueryPolicy

/-- A typed query keeps the original leaf, subleaf, and classification together. -/
structure TypedQuery where
  raw : CPUIDQuery
  kind : RangeClass := classify raw.leaf
  deriving DecidableEq, Repr

/-- A result indexed by its query, without imposing an interpretation on words. -/
structure TypedResult (q : TypedQuery) where
  words : CPUIDWords
  deriving DecidableEq, Repr

abbrev Oracle := CPUIDQuery → CPUIDWords
abbrev ResultSpec := CPUIDQuery → CPUIDWords → Prop
abbrev QuerySpec := CPUIDQuery → Prop
abbrev BundleSpec := Oracle → Prop

def SpecImplies (p q : ResultSpec) : Prop := ∀ query words, p query words → q query words

def SpecInter (p q : ResultSpec) : ResultSpec := fun query words => p query words ∧ q query words

def possible (p : ResultSpec) : QuerySpec := fun query => ∃ words, p query words

def cylinder (q : QuerySpec) : ResultSpec := fun query _ => q query

theorem inter_left (p q : ResultSpec) : SpecImplies (SpecInter p q) p := fun _ _ h => h.1
theorem inter_right (p q : ResultSpec) : SpecImplies (SpecInter p q) q := fun _ _ h => h.2

theorem possible_cylinder_adjunction (p : ResultSpec) (q : QuerySpec) :
    (∀ query, possible p query → q query) ↔ SpecImplies p (cylinder q) := by
  constructor
  · intro h query words hp
    exact h query ⟨words, hp⟩
  · intro h query hp
    exact h query (Classical.choose hp) (Classical.choose_spec hp)

/-- A bundle satisfies a leaf-level specification pointwise. -/
def BundleSpec.ofResultSpec (p : ResultSpec) : BundleSpec :=
  fun bundle => ∀ query, p query (bundle query)

def BundleSpec.inter (p q : BundleSpec) : BundleSpec := fun bundle => p bundle ∧ q bundle

theorem BundleSpec.inter_left (p q : BundleSpec) : ∀ {bundle}, BundleSpec.inter p q bundle → p bundle := fun h => h.1
theorem BundleSpec.inter_right (p q : BundleSpec) : ∀ {bundle}, BundleSpec.inter p q bundle → q bundle := fun h => h.2

/-- A hidden query is unconstrained; visible queries retain the original result spec. -/
def restrictVisibility (visible : QuerySpec) (p : ResultSpec) : ResultSpec :=
  fun query words => ¬ visible query ∨ p query words

def leafVisible (leaf : UInt32) (query : CPUIDQuery) : Prop := query.leaf = leaf

def bitVisible (leaf : UInt32) (subleaf : UInt32) (get : CPUIDWords → UInt32)
    (bit : Nat) (query : CPUIDQuery) (words : CPUIDWords) : Prop :=
  query = ⟨leaf, subleaf⟩ ∧ Leaf1.bit (get words) bit = true

theorem restrictVisibility_visible (visible : QuerySpec) (p : ResultSpec)
    {query : CPUIDQuery} {words : CPUIDWords} (h : visible query) :
    restrictVisibility visible p query words ↔ p query words := by
  simp [restrictVisibility, h]

theorem restrictVisibility_hidden (visible : QuerySpec) (p : ResultSpec)
    {query : CPUIDQuery} {words : CPUIDWords} (h : ¬ visible query) :
    restrictVisibility visible p query words := by
  simp [restrictVisibility, h]

/-- Concrete CPUID feature requirements represented by leaf 1 bits. -/
inductive FeatureNeed where
  | fpu | vme | apic | sse | sse2 | sse3 | avx
  deriving DecidableEq, Repr

namespace FeatureNeed

def advertised (f : FeatureNeed) (words : CPUIDWords) : Bool :=
  let x := Leaf1.ofWords words
  match f with
  | .fpu => x.hasFpu
  | .vme => x.hasVme
  | .apic => x.hasApic
  | .sse => x.hasSse
  | .sse2 => x.hasSse2
  | .sse3 => x.hasSse3
  | .avx => x.hasAvx

def query (_f : FeatureNeed) : CPUIDQuery := ⟨1, 0⟩

def eligible (p : QueryPolicy) (f : FeatureNeed) (oracle : Oracle) : Prop :=
  p.inRange (query f).leaf = true ∧ advertised f (oracle (query f)) = true

end FeatureNeed

/-- Lawfulness is a conjunction of observable range, subleaf, and fallback laws.
It intentionally does not assert that unknown leaves return zero. -/
structure Lawful (p : QueryPolicy) (oracle : Oracle) : Prop where
  range_sound : ∀ q : CPUIDQuery, p.inRange q.leaf = true → p.subleafAllowed q.leaf q.subleaf = true
  basic_maximum : (oracle ⟨0, 0⟩).eax.toNat = p.maxima.basic.toNat
  extended_maximum : (oracle ⟨0x80000000, 0⟩).eax.toNat = p.maxima.extended.toNat
  fallback_total : ∀ q, ∃ words, oracle q = words

/-- A concrete implementation supplies the oracle used by the specification layer. -/
def CPUIDImplementation.oracle (c : CPUIDImplementation) : Oracle :=
  fun q => c.result q

/-- Feature-word identifiers used by QEMU-like configurations. -/
inductive FeatureWord where
  | leaf1Ecx | leaf1Edx | leaf7Ebx | leaf7Ecx | leaf7Edx | leaf80000001Ecx | leaf80000001Edx
  deriving DecidableEq, Repr

structure WordConstraint where
  required : UInt64 := 0
  excluded : UInt64 := 0
  deriving DecidableEq, Repr

def bitSet (word bit : UInt64) (n : Nat) : Bool :=
  Nat.testBit word.toNat n && Nat.testBit bit.toNat n

def constraintSatisfied (c : WordConstraint) (word : UInt64) : Prop :=
  (word.toNat &&& c.required.toNat) = c.required.toNat ∧
  (word.toNat &&& c.excluded.toNat) = 0

/-- A QEMU `FeatureWord`-style configuration with required/excluded masks and
finite named model choices. -/
structure QemuCpuConfig where
  vendor : String
  model : String
  words : FeatureWord → UInt64
  constraints : FeatureWord → WordConstraint
  possibleModels : List String


def QemuCpuConfig.satisfies (c : QemuCpuConfig) : Prop :=
  ∀ w, constraintSatisfied (c.constraints w) (c.words w)

def qemuHaswell : QemuCpuConfig where
  vendor := "GenuineIntel"
  model := "Haswell"
  words
    | .leaf1Ecx => UInt64.ofNat (2 ^ 0 ||| 2 ^ 9 ||| 2 ^ 19 ||| 2 ^ 20 ||| 2 ^ 23 ||| 2 ^ 27 ||| 2 ^ 28)
    | .leaf1Edx => UInt64.ofNat (2 ^ 0 ||| 2 ^ 1 ||| 2 ^ 9 ||| 2 ^ 25 ||| 2 ^ 26)
    | _ => 0
  constraints _ := ⟨0, 0⟩
  possibleModels := ["qemu64", "Haswell", "Broadwell", "Skylake-Client"]

/-- The public fields of the `cpuid` crate's `CpuInfo` shape, kept as raw data
where this library has no platform-specific decoder. -/
structure CpuInfoShape where
  vendor : String
  brand : String
  codename : String
  num_cores : Int32
  num_logical_cpus : Int32
  total_logical_cpus : Int32
  l1_data_cache : Option Int32
  l1_instruction_cache : Option Int32
  l2_cache : Option Int32
  l3_cache : Option Int32
  deriving DecidableEq, Repr

def compatible (expected actual : CpuInfoShape) : Prop :=
  expected.vendor = actual.vendor ∧
  expected.brand = actual.brand ∧
  expected.codename = actual.codename ∧
  expected.num_cores = actual.num_cores ∧
  expected.num_logical_cpus = actual.num_logical_cpus ∧
  expected.total_logical_cpus = actual.total_logical_cpus ∧
  (match expected.l1_data_cache with | some n => actual.l1_data_cache = some n | none => True) ∧
  (match expected.l1_instruction_cache with | some n => actual.l1_instruction_cache = some n | none => True) ∧
  (match expected.l2_cache with | some n => actual.l2_cache = some n | none => True) ∧
  (match expected.l3_cache with | some n => actual.l3_cache = some n | none => True)

theorem absent_l2_compatible (x : CpuInfoShape) (_h : x.l2_cache = none) :
    compatible { x with l2_cache := none } x := by
  cases h1 : x.l1_data_cache <;> cases h2 : x.l1_instruction_cache <;> cases h3 : x.l3_cache <;> simp [compatible, h1, h2, h3]

/-- A typed specification provider. -/
class ProvidesSpec (α : Type) where
  spec : α → ResultSpec

/-- Ordering is implication: a stronger spec is below a weaker one. -/
class MonotoneProvidesSpec (α : Type) [LE α] [ProvidesSpec α] where
  mono : ∀ {a b : α}, a ≤ b → SpecImplies (ProvidesSpec.spec b) (ProvidesSpec.spec a)

def featureResultSpec (f : FeatureNeed) : ResultSpec :=
  fun q w => q = FeatureNeed.query f ∧ FeatureNeed.advertised f w = true

theorem feature_spec_possible (f : FeatureNeed) (w : CPUIDWords)
    (h : FeatureNeed.advertised f w = true) : possible (featureResultSpec f) (FeatureNeed.query f) :=
  ⟨w, rfl, h⟩

end Silmaril.X86.CPUID.Specs
