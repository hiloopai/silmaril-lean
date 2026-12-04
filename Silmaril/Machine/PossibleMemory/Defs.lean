module

public import Silmaril.Machine.Memory.Defs
public import Silmaril.Prelude.PossibleString.Agreement.Defs
public import Silmaril.Prelude.PossibleString.Union.Defs

@[expose] public section

universe u

namespace Silmaril.Machine

abbrev PossibleMemory := Silmaril.PossibleString.Point UInt8

end Silmaril.Machine

namespace Silmaril.Machine.PossibleMemory

open Silmaril.PossibleString

abbrev PointMemory (α : Type u) := Point α

def DeterministicMemory {α : Type u} (m : PointMemory α) : Prop := Deterministic m

def FiniteMemory {α : Type u} (m : PointMemory α) : Prop := FiniteSupport m

def cell {α : Type u} (m : PointMemory α) (address : Nat) : Set α := m address

def read {α : Type u} (m : PointMemory α) (address length : Nat) : List (Set α) :=
  (List.range length).map (fun offset => cell m (address + offset))

def readResult {α : Type u} (m : PointMemory α) (address length : Nat) : Set α :=
  {x | ∃ offset < length, x ∈ cell m (address + offset)}

/-- Read `length` cells from `address`, replacing every hole by `{zero}`. Stored cells,
including ambiguous ones, are returned unchanged, so a stored `{zero}` and a hole read alike. -/
noncomputable def readFillSet {α : Type u} (zero : α) (m : PointMemory α) (address length : Nat) : List (Set α) :=
  by
    classical
    exact (read m address length).map (fun values => if values.Nonempty then values else {zero})

/-- Read `length` values from a deterministic memory, with `zero` at every hole. The
evidence `_hm` is what makes each value the stored one (`readFill_getElem?_of_mem`); the
computation itself reads a singleton cell's value and `zero` otherwise. -/
noncomputable def readFill {α : Type u} (zero : α) (m : PointMemory α)
    (_hm : Deterministic m) (address length : Nat) : List α :=
  by
    classical
    exact (read m address length).map (fun values =>
      if h : ∃ value, values = {value} then h.choose else zero)

def slice {α : Type u} (m : PointMemory α) (address length : Nat) : PointMemory α :=
  fun offset => if offset < length then cell m (address + offset) else ∅

/-- The `length` addresses from `destination`: the canonical half-open `Range`. -/
def rangeFootprint (destination length : Nat) : Set Nat :=
  Range destination (destination + length)

def readRange (address length : Nat) : Set Nat := rangeFootprint address length

/-- Restriction to a region: the canonical `PossibleString.restrict`, argument order
memory first. -/
noncomputable def restriction {α : Type u} (m : PointMemory α) (region : Set Nat) : PointMemory α :=
  restrict region m

noncomputable def overwrite {α : Type u} (clearHoles : Bool) (m : PointMemory α)
    (destination : Nat) (source : PointMemory α) (length : Nat) : PointMemory α :=
  by
    classical
    exact fun address =>
    if h : address ∈ rangeFootprint destination length then
      let offset := address - destination
      if (source offset).Nonempty then source offset
      else if clearHoles then ∅ else cell m address
      else cell m address

noncomputable def patch {α : Type u} (m : PointMemory α) (destination : Nat) (source : PointMemory α)
    (length : Nat) : PointMemory α := overwrite false m destination source length

noncomputable def clearOverwrite {α : Type u} (m : PointMemory α) (destination : Nat) (source : PointMemory α)
    (length : Nat) : PointMemory α := overwrite true m destination source length

noncomputable def copy {α : Type u} (m : PointMemory α) (source destination length : Nat) : PointMemory α :=
  clearOverwrite m destination (slice m source length) length

/-- Empty the cells inside a region: the canonical `restrict` to its complement. -/
noncomputable def erase {α : Type u} (m : PointMemory α) (region : Set Nat) : PointMemory α :=
  restrict regionᶜ m

end Silmaril.Machine.PossibleMemory
