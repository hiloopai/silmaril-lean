module

public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Lattice.Order
public import Silmaril.Prelude.Bits.Defs
public import Silmaril.Prelude.PackedNat.Defs
public import Silmaril.Prelude.CellMap.Defs

/-! # Set-valued indexed strings

`Point α` records the values that may be observed at every natural coordinate.  An
empty set means that the coordinate is absent.  This small representation is used
by the window and packing modules, so its order is pointwise set inclusion.
-/

@[expose] public section

namespace Silmaril.PossibleString

universe u v w

variable {α : Type u} {β : Type v} {γ : Type w}

/-- Values that may occur at each natural coordinate: the cell map over natural addresses.
`Point α` and `Silmaril.CellMap Nat α` are definitionally the same type, so `CellMap`
operations apply to points through dot notation. -/
abbrev Point (α : Type u) := Silmaril.CellMap Nat α

/-- Coordinates at which a point has at least one possible value. -/
def support (p : Point α) : Set Nat := {i | (p i).Nonempty}

/-- Every observed coordinate has at most one value. -/
def Deterministic (p : Point α) : Prop := ∀ i, (p i).Subsingleton

/-- The support of a point is finite. -/
def FiniteSupport (p : Point α) : Prop := (support p).Finite

/-- A point obtained by applying a value map coordinatewise. -/
def map (f : α → β) (p : Point α) : Point β := fun i => f '' p i

/-- The pointwise product of two independent observations. -/
def product (p : Point α) (q : Point β) : Point (α × β) :=
  fun i => Set.prod (p i) (q i)

/-- The pointwise image of a product under a map on pairs. -/
def productMap (f : α → β → γ) (p : Point α) (q : Point β) : Point γ :=
  map (fun x : α × β => f x.1 x.2) (product p q)

/-- A width-indexed family of set-valued observations. -/
abbrev WidthPoint (α : Type u) := Nat → Nat → Set α

/-- A point whose values are bits. -/
abbrev BitPoint := Point KBits.Bit

/-- A point whose values are bytes. -/
abbrev BytePoint := Point UInt8

/-- A point whose values are fixed-width words. -/
abbrev WordPoint (width : Nat) := Point (BitVec width)

/-- A strided point reads coordinate `start + stride * i` from its source. -/
def stride (p : Point α) (start step : Nat) : Point α :=
  fun i => p (start + step * i)

/-- The everywhere-empty point. -/
def empty : Point α := fun _ => ∅

/-- A point with one possible value at one coordinate. -/
def singleton (i : Nat) (x : α) : Point α := fun j => if i = j then {x} else ∅

/-- The pointwise meet, named explicitly for APIs that avoid lattice notation. -/
def pointInf (p q : Point α) : Point α := fun i => p i ∩ q i

/-- The pointwise join, named explicitly for APIs that avoid lattice notation. -/
def pointSup (p q : Point α) : Point α := fun i => p i ∪ q i

end Silmaril.PossibleString
