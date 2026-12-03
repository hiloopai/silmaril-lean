module

public import Silmaril.Machine.Memory.Defs
public import Silmaril.Prelude.PossibleString.Union.Defs

@[expose] public section
namespace Silmaril.Machine.PossibleMemory

open Silmaril.PossibleString

abbrev PointMemory (α : Type u) := Point α

abbrev BytePoint := Point UInt8

def DeterministicMemory (m : PointMemory α) : Prop := Deterministic m

def FiniteMemory (m : PointMemory α) : Prop := FiniteSupport m

def cell {α : Type u} (m : PointMemory α) (address : Nat) : Set α := m address

def read {α : Type u} (m : PointMemory α) (address length : Nat) : List (Set α) :=
  (List.range length).map (fun offset => cell m (address + offset))

noncomputable def readFill {α : Type u} (zero : α) (m : PointMemory α) (address length : Nat) : List α :=
  by
    classical
    exact (read m address length).map (fun values => if h : values.Nonempty then h.choose else zero)

def slice {α : Type u} (m : PointMemory α) (address length : Nat) : PointMemory α :=
  fun offset => if offset < length then cell m (address + offset) else ∅

noncomputable def restriction {α : Type u} (m : PointMemory α) (region : Set Nat) : PointMemory α := by
  classical
  exact fun address => if address ∈ region then cell m address else ∅

noncomputable def overwrite {α : Type u} (clearHoles : Bool) (m : PointMemory α)
    (destination : Nat) (source : PointMemory α) (length : Nat) : PointMemory α :=
  by
    classical
    exact fun address =>
    if h : destination ≤ address ∧ address < destination + length then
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

def footprint (destination length : Nat) : Set Nat :=
  {address | destination ≤ address ∧ address < destination + length}

def readFootprint (address length : Nat) : Set Nat := footprint address length

end Silmaril.Machine.PossibleMemory
