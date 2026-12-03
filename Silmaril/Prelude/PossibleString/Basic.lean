module

public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Lattice.Order
public import Silmaril.Prelude.Bits.Defs
public import Silmaril.Prelude.PackedNat.Defs

/-! # Set-valued indexed strings

`Point α` records the values that may be observed at every natural coordinate.  An
empty set means that the coordinate is absent.  This small representation is used
by the window and packing modules, so its order is pointwise set inclusion.
-/

@[expose] public section

namespace Silmaril.PossibleString

universe u v w

variable {α : Type u} {β : Type v} {γ : Type w}

/-- Values that may occur at each natural coordinate. -/
abbrev Point (α : Type u) := Nat → Set α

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

@[simp] theorem mem_support (p : Point α) (i : Nat) : i ∈ support p ↔ (p i).Nonempty := Iff.rfl

theorem finiteSupport_iff (p : Point α) : FiniteSupport p ↔ (support p).Finite := Iff.rfl

theorem map_mono {f : α → β} {p q : Point α} (h : p ≤ q) : map f p ≤ map f q := by
  intro i y hy
  rcases hy with ⟨x, hx, rfl⟩
  exact ⟨x, h i hx, rfl⟩

theorem product_mono {p r : Point α} {q s : Point β} (hp : p ≤ r) (hq : q ≤ s) :
    product p q ≤ product r s := by
  intro i x hx
  rcases hx with ⟨hx, hy⟩
  exact ⟨hp i hx, hq i hy⟩

theorem productMap_mono {f : α → β → γ} {p r : Point α} {q s : Point β} (hp : p ≤ r) (hq : q ≤ s) :
    productMap f p q ≤ productMap f r s := map_mono (product_mono hp hq)

theorem singleton_mem (i j : Nat) (x : α) : x ∈ singleton i x j ↔ i = j := by
  simp [singleton, eq_comm]

theorem singleton_le_iff {i : Nat} {x : α} {p : Point α} : singleton i x ≤ p ↔ x ∈ p i := by
  constructor
  · intro h
    exact h i (by simp [singleton])
  · intro h j y hy
    by_cases e : i = j
    · subst j
      have ey : y = x := by simpa [singleton] using hy
      subst y
      exact h
    · simp [singleton, e] at hy

/-- The pointwise meet, named explicitly for APIs that avoid lattice notation. -/
def pointInf (p q : Point α) : Point α := fun i => p i ∩ q i

/-- The pointwise join, named explicitly for APIs that avoid lattice notation. -/
def pointSup (p q : Point α) : Point α := fun i => p i ∪ q i

@[simp] theorem pointInf_apply (p q : Point α) (i : Nat) : pointInf p q i = p i ∩ q i := rfl

@[simp] theorem pointSup_apply (p q : Point α) (i : Nat) : pointSup p q i = p i ∪ q i := rfl

@[simp] theorem empty_apply (i : Nat) : empty (α := α) i = ∅ := rfl

end Silmaril.PossibleString
