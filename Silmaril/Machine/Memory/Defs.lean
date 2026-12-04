module

public import Silmaril.Prelude.CellMap.Defs
public import Silmaril.Prelude.PossibleString.Defs

@[expose] public section
namespace Silmaril.Machine

/-- A deterministic partial byte range. `some byte` is the byte stored at an address;
`none` means no byte is available there (absent or unavailable), never a present byte whose
value is unknown. -/
abbrev Memory := Nat → Option UInt8

/-- The memory whose byte at each address is given by a partial reader. -/
def Memory.ofReader (read : Nat → Option UInt8) : Memory := read

/-- The byte stored at an address, or `none` when no byte is available there. -/
def Memory.readByte? (m : Memory) (address : Nat) : Option UInt8 := m address

def Memory.point (m : Memory) : Silmaril.PossibleString.Point UInt8 :=
  fun address => match m address with
    | none => ∅
    | some byte => {byte}

/-- Addresses with an executable byte. This is actual support, not a declared range bound. -/
def Memory.footprint (m : Memory) : Set Nat := Silmaril.PossibleString.support m.point

@[simp] theorem Memory.mem_footprint (m : Memory) (address : Nat) :
    address ∈ m.footprint ↔ (m address).isSome := by
  cases h : m address <;>
    simp [Memory.footprint, Memory.point, h, Silmaril.PossibleString.support]

/-- The byte bridge from cells to memory: read every cell with the shared singleton policy
`CellMap.singletonValue?`. A cell `{byte}` reads `some byte`, while holes and ambiguous
cells (two or more possible bytes) read `none`. -/
noncomputable def _root_.Silmaril.CellMap.determinize (c : Silmaril.ByteCells) : Memory :=
  Memory.ofReader c.determinizeReader

/-- Compatibility name for `CellMap.determinize` on byte points. -/
noncomputable def Memory.determinize (p : Silmaril.PossibleString.Point UInt8) : Memory :=
  Silmaril.CellMap.determinize p

/-- The memory of a deterministic point. The evidence `hp` is what makes this an inverse
of `Memory.point` (`Memory.point_ofPoint`); computationally it is `Memory.determinize`. -/
noncomputable def Memory.ofPoint (p : Silmaril.PossibleString.Point UInt8)
    (_hp : Silmaril.PossibleString.Deterministic p) : Memory :=
  Memory.determinize p

abbrev Memory.toPossible (m : Memory) : Silmaril.PossibleString.Point UInt8 := m.point

noncomputable def Memory.ofPossible (p : Silmaril.PossibleString.Point UInt8)
    (hp : Silmaril.PossibleString.Deterministic p) : Memory :=
  Memory.ofPoint p hp

theorem Memory.point_of_some (m : Memory) (address : Nat) (byte : UInt8)
    (h : m address = some byte) : byte ∈ m.point address := by
  simp [Memory.point, h]

@[simp] theorem Memory.point_none (m : Memory) (address : Nat)
    (h : m address = none) : m.point address = ∅ := by
  simp [Memory.point, h]

@[simp] theorem Memory.point_some (m : Memory) (address : Nat) (byte : UInt8)
    (h : m address = some byte) : m.point address = {byte} := by
  simp [Memory.point, h]

theorem Memory.deterministic_point (m : Memory) :
    Silmaril.PossibleString.Deterministic m.point := by
  intro address
  cases h : m address <;> simp [Memory.point, h]

end Silmaril.Machine
