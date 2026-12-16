module

public import Silmaril.Dwarf.Wire.Defs

/-! # DWARF lookup accelerators and independent lookup validation -/

@[expose] public section
namespace Silmaril.Dwarf.Names
open Wire

/-- A name, its compilation unit's section offset and a unit-relative DIE offset. -/
structure Symbol where
  name : List UInt8
  unit : Nat
  die : Nat
  deriving DecidableEq, Repr

/-- One flat address interval owned by a unit. -/
structure Range where
  unit : Nat
  start : Nat
  size : Nat
  deriving DecidableEq, Repr

def Range.contains (r : Range) (pc : Nat) : Prop :=
  r.start ≤ pc ∧ pc < r.start + r.size
  deriving Decidable

/-- Preserve ambiguity. A name can identify more than one DIE. -/
def lookupName (symbols : List Symbol) (name : List UInt8) : List Symbol :=
  symbols.filter fun s => s.name == name

def lookupAddress (ranges : List Range) (pc : Nat) : List Nat :=
  (ranges.filter fun r => decide (r.contains pc)).map Range.unit

/-- Set equality ignores order and multiplicity. Supply independently selected
compiler symbols or code ranges for the same object and indexed subset. -/
def Agrees {α : Type} (actual expected : List α) : Prop :=
  ∀ x, x ∈ actual ↔ x ∈ expected

def validate {α : Type} [DecidableEq α] (actual expected : List α) : Bool :=
  actual.all (fun x => decide (x ∈ expected)) && expected.all (fun x => decide (x ∈ actual))

end Silmaril.Dwarf.Names
end
