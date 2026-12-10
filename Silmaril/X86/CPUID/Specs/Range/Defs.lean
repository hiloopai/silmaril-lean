module

public import Silmaril.X86.CPUID.Defs

/-! Raw observations, advertised windows, and an independent enumeration policy. -/

@[expose] public section
namespace Silmaril.X86.CPUID.Specs

abbrev Oracle := CPUIDQuery → CPUIDWords

def zeroWords : CPUIDWords := ⟨0, 0, 0, 0⟩

/-- Window conventions for this model. Classification alone grants no support. -/
inductive RangeClass where
  | basic | hypervisor | customLow | extended | customHigh
  deriving DecidableEq, Repr

def highBit (leaf : UInt32) : Bool := leaf.toNat ≥ 0x80000000

def classify (leaf : UInt32) : RangeClass :=
  if highBit leaf then
    if leaf.toNat < 0xc0000000 then .extended else .customHigh
  else if leaf.toNat < 0x40000000 then .basic
  else if leaf.toNat < 0x40000100 then .hypervisor
  else .customLow

/-- Classification is computed, so a caller cannot supply an inconsistent tag. -/
structure TypedQuery where
  raw : CPUIDQuery
  deriving DecidableEq, Repr

def TypedQuery.kind (q : TypedQuery) := classify q.raw.leaf

structure TypedResult (q : TypedQuery) where
  words : CPUIDWords
  deriving DecidableEq, Repr

def TypedResult.toLeaf {q : TypedQuery} (r : TypedResult q) : CPUIDResult ⟨q.raw.leaf⟩ :=
  ⟨r.words⟩

def observe (c : CPUIDImplementation) (q : TypedQuery) : TypedResult q := ⟨c.result q.raw⟩

def implement (f : (q : TypedQuery) → TypedResult q) : CPUIDImplementation :=
  ⟨fun q => (f ⟨q⟩).words⟩

structure Maxima where
  basic : UInt32
  extended : Option UInt32
  deriving DecidableEq, Repr

inductive SubleafPolicy where
  | absent
  | ignored
  | upTo (last : UInt32)
  | sparse (indices : List UInt32)
  deriving DecidableEq, Repr

def SubleafPolicy.admits (rule : SubleafPolicy) (i : UInt32) : Bool :=
  match rule with
  | .absent => false
  | .ignored => true
  | .upTo n => i ≤ n
  | .sparse xs => xs.contains i

structure QueryPolicy where
  subleaves : UInt32 → SubleafPolicy
  custom : UInt32 → Bool := fun _ => false
  /-- Disable discovery when the extended probe itself is known to be unavailable. -/
  probeExtended : Bool := true

/-- A basic fallback (or another window) is no extended advertisement.
A malformed basic maximum admits no basic leaves. -/
def QueryPolicy.reported (p : QueryPolicy) (c : Oracle) : Maxima :=
  let x := (c ⟨0x80000000, 0⟩).eax
  ⟨(c ⟨0, 0⟩).eax, if p.probeExtended && classify x == .extended then some x else none⟩

def QueryPolicy.inRange (p : QueryPolicy) (m : Maxima) (leaf : UInt32) : Bool :=
  match classify leaf with
  | .basic => classify m.basic == .basic && leaf ≤ m.basic
  | .extended => m.extended.any fun x => classify x == .extended && leaf ≤ x
  | _ => p.custom leaf

def QueryPolicy.admits (p : QueryPolicy) (m : Maxima) (q : CPUIDQuery) : Bool :=
  p.inRange m q.leaf && (p.subleaves q.leaf).admits q.subleaf

def QueryPolicy.supports (p : QueryPolicy) (c : Oracle) (q : CPUIDQuery) : Bool :=
  p.admits (p.reported c) q

def QueryPolicy.read? (p : QueryPolicy) (c : Oracle) (q : CPUIDQuery) : Option CPUIDWords :=
  if p.supports c q then some (c q) else none

def QueryPolicy.observe? (p : QueryPolicy) (c : CPUIDImplementation) (q : TypedQuery) :
    Option (TypedResult q) :=
  if p.supports c.result q.raw then some (observe c q) else none

/-- Unavailable inputs still produce raw words. An alias constrains their
value to the observation at another input, without granting support. -/
inductive Fallback where
  | unspecified | zero | alias (target : CPUIDQuery)
  deriving DecidableEq, Repr

def Fallback.holds (f : Fallback) (c : Oracle) (q : CPUIDQuery) : Prop :=
  match f with
  | .unspecified => True
  | .zero => c q = zeroWords
  | .alias target => c q = c target

/-- Laws for a declared range and enumeration. Holes inside a window are legal.
Fallback applies both outside the windows and to rejected subleaves. -/
structure Lawful (p : QueryPolicy) (m : Maxima) (fallback : CPUIDQuery → Fallback)
    (c : Oracle) : Prop where
  reports : p.reported c = m
  basic : classify m.basic = .basic
  root : p.subleaves 0 = .ignored
  extendedRoot : m.extended.isSome → p.subleaves 0x80000000 = .ignored
  ignores : ∀ l i, p.inRange m l → p.subleaves l = .ignored → c ⟨l, i⟩ = c ⟨l, 0⟩
  unavailable : ∀ q, p.admits m q = false → (fallback q).holds c q

/-- Complete a table by normalizing ignored ECX inputs and using zero for holes. -/
def QueryPolicy.complete (p : QueryPolicy) (m : Maxima) (table : Oracle) : Oracle :=
  fun q =>
    if p.admits m q then
      if p.subleaves q.leaf = .ignored then table ⟨q.leaf, 0⟩ else table q
    else zeroWords

end Silmaril.X86.CPUID.Specs
