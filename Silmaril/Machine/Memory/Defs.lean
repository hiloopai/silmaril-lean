module

public import Silmaril.Prelude.PossibleString.Defs

@[expose] public section
namespace Silmaril.Machine

/-- A deterministic partial byte range. `none` is an unknown or absent byte. -/
abbrev Memory := Nat → Option UInt8

def Memory.point (m : Memory) : Silmaril.PossibleString.Point UInt8 :=
  fun address => match m address with
    | none => ∅
    | some byte => {byte}

noncomputable def Memory.ofPoint (p : Silmaril.PossibleString.Point UInt8) : Memory :=
  by
    classical
    exact fun address => if h : (p address).Nonempty then some h.choose else none

theorem Memory.point_of_some (m : Memory) (address : Nat) (byte : UInt8)
    (h : m address = some byte) : byte ∈ m.point address := by
  simp [Memory.point, h]

@[simp] theorem Memory.point_none (m : Memory) (address : Nat)
    (h : m address = none) : m.point address = ∅ := by
  simp [Memory.point, h]

@[simp] theorem Memory.point_some (m : Memory) (address : Nat) (byte : UInt8)
    (h : m address = some byte) : m.point address = {byte} := by
  simp [Memory.point, h]

end Silmaril.Machine
