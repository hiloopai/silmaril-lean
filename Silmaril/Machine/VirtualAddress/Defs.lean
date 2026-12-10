module

/-! # Unsigned virtual address words and their canonical halves -/

@[expose] public section

namespace Silmaril.Machine.VirtualAddress

inductive Width where
  | w48 | w57 | w64
  deriving DecidableEq, Repr

def Width.bits : Width → Nat
  | .w48 => 48
  | .w57 => 57
  | .w64 => 64

def Width.halfSize (w : Width) : Nat := 2 ^ (w.bits - 1)

inductive Part where
  | both | low | high
  deriving DecidableEq, Repr

/-- Membership in the unsigned ranges selected by sign extension. -/
def InRange (w : Width) (p : Part) (r : UInt64) : Prop :=
  match p with
  | .low => r.toNat < w.halfSize
  | .high => 2 ^ 64 - w.halfSize ≤ r.toNat
  | .both => r.toNat < w.halfSize ∨ 2 ^ 64 - w.halfSize ≤ r.toNat

instance (w : Width) (p : Part) (r : UInt64) : Decidable (InRange w p r) := by
  cases p <;> unfold InRange <;> infer_instance

abbrev Canonical (w : Width) := InRange w .both

inductive Endpoints where
  | full | interior
  deriving DecidableEq, Repr

/-- Only the two extreme *words* are removed. -/
def Endpoints.allows (e : Endpoints) (r : UInt64) : Prop :=
  e = .full ∨ (r ≠ 0 ∧ r ≠ -1)

instance (e : Endpoints) (r : UInt64) : Decidable (e.allows r) := by
  unfold Endpoints.allows
  infer_instance

/-- The only data field is the original 64-bit word. -/
structure Address (w : Width) (p : Part) (e : Endpoints) where
  raw : UInt64
  inRange : InRange w p raw
  allowed : e.allows raw
  deriving DecidableEq, Repr

abbrev Virt48 := Address .w48 .both .full
abbrev Virt57 := Address .w57 .both .full
abbrev Virt64 := Address .w64 .both .full
abbrev Low48 := Address .w48 .low .full
abbrev Low57 := Address .w57 .low .full
abbrev Low64 := Address .w64 .low .full
abbrev High48 := Address .w48 .high .full
abbrev High57 := Address .w57 .high .full
abbrev High64 := Address .w64 .high .full

abbrev Virt48Interior := Address .w48 .both .interior
abbrev Virt57Interior := Address .w57 .both .interior
abbrev Virt64Interior := Address .w64 .both .interior
abbrev Low48Interior := Address .w48 .low .interior
abbrev Low57Interior := Address .w57 .low .interior
abbrev Low64Interior := Address .w64 .low .interior
abbrev High48Interior := Address .w48 .high .interior
abbrev High57Interior := Address .w57 .high .interior
abbrev High64Interior := Address .w64 .high .interior

namespace Address

variable {w v : Width} {p : Part} {e : Endpoints}

instance : CoeOut (Address w p e) UInt64 := ⟨raw⟩
instance : LE (Address w p e) := ⟨fun x y => x.raw ≤ y.raw⟩
instance : LT (Address w p e) := ⟨fun x y => x.raw < y.raw⟩
instance (x y : Address w p e) : Decidable (x ≤ y) := inferInstanceAs (Decidable (x.raw ≤ y.raw))
instance (x y : Address w p e) : Decidable (x < y) := inferInstanceAs (Decidable (x.raw < y.raw))

/-- Check membership without truncating or repairing a word. -/
def ofUInt64? (r : UInt64) : Option (Address w p e) :=
  if h : InRange w p r ∧ e.allows r then some ⟨r, h.1, h.2⟩ else none

def toFull (x : Address w p .interior) : Address w p .full :=
  ⟨x.raw, x.inRange, .inl rfl⟩

def widen (h : w.halfSize ≤ v.halfSize) (x : Address w p e) : Address v p e :=
  ⟨x.raw, by have := x.inRange; cases p <;> simp only [InRange] at * <;> omega, x.allowed⟩

def to57 (x : Address .w48 p e) : Address .w57 p e := widen (by decide) x
def to64 (x : Address .w57 p e) : Address .w64 p e := widen (by decide) x

abbrev Halves (w : Width) (e : Endpoints) := Address w .low e ⊕ Address w .high e

def split (x : Address w .both e) : Halves w e :=
  if h : InRange w .low x.raw then .inl ⟨x.raw, h, x.allowed⟩
  else .inr ⟨x.raw, x.inRange.resolve_left h, x.allowed⟩

def join : Halves w e → Address w .both e
  | .inl x => ⟨x.raw, .inl x.inRange, x.allowed⟩
  | .inr x => ⟨x.raw, .inr x.inRange, x.allowed⟩

end Address

def Virt64.ofUInt64 (r : UInt64) : Virt64 :=
  ⟨r, by simp only [InRange, Width.halfSize, Width.bits]; omega, .inl rfl⟩

abbrev Virt48.ofUInt64? : UInt64 → Option Virt48 := Address.ofUInt64?
abbrev Virt57.ofUInt64? : UInt64 → Option Virt57 := Address.ofUInt64?
abbrev Virt64.ofUInt64? : UInt64 → Option Virt64 := Address.ofUInt64?

abbrev Virt48.toVirt57 : Virt48 → Virt57 := Address.to57
abbrev Virt57.toVirt64 : Virt57 → Virt64 := Address.to64

instance : Coe Virt48 Virt57 := ⟨Virt48.toVirt57⟩
instance : Coe Virt57 Virt64 := ⟨Virt57.toVirt64⟩

end Silmaril.Machine.VirtualAddress
