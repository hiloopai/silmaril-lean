module

public import Silmaril.Prelude.PossibleString.Basic
public import Silmaril.Prelude.Span.Defs
public import Mathlib.Data.Set.Lattice.Order

/-! # Generic point footprints

A footprint wraps the set-valued point observation supplied by `PossibleString`. Its support
is the set of coordinates whose cells are nonempty. Declared regions and actual support are
separate objects so sparse observations can retain holes in an allowed region.
-/

@[expose] public section
namespace Silmaril.PossibleString
universe u v

/-- A generic footprint of possible values at natural coordinates. -/
structure Footprint (α : Type u) where
  point : Point α

namespace Footprint
variable {α : Type u}

def cell (fp : Footprint α) (i : Nat) : Set α := fp.point i
def support (fp : Footprint α) : Set Nat := {i | (cell fp i).Nonempty}
instance : Membership Nat (Footprint α) := ⟨fun fp i => i ∈ support fp⟩
@[simp] theorem mem_support (fp : Footprint α) (i : Nat) : i ∈ fp ↔ (fp.cell i).Nonempty := Iff.rfl
@[ext] theorem ext {a b : Footprint α} (h : ∀ i, a.cell i = b.cell i) : a = b := by
  cases a; cases b; simp only [cell] at h; congr; funext i; exact h i
instance : LE (Footprint α) := ⟨fun a b => ∀ i, a.cell i ⊆ b.cell i⟩
@[simp] theorem le_def {a b : Footprint α} : a ≤ b ↔ ∀ i, a.cell i ⊆ b.cell i := Iff.rfl
instance : PartialOrder (Footprint α) where
  le_refl _ _ := Set.Subset.rfl
  le_trans _ _ _ h k i := (h i).trans (k i)
  le_antisymm a b h k := ext fun i => Set.Subset.antisymm (h i) (k i)
def empty : Footprint α := ⟨fun _ => ∅⟩
def union (a b : Footprint α) : Footprint α := ⟨fun i => a.cell i ∪ b.cell i⟩
def inter (a b : Footprint α) : Footprint α := ⟨fun i => a.cell i ∩ b.cell i⟩
def diff (a b : Footprint α) : Footprint α := ⟨fun i => a.cell i \ b.cell i⟩
def restrict (fp : Footprint α) (start length : Nat) : Footprint α :=
  ⟨fun i => if start ≤ i ∧ i < start + length then fp.cell i else ∅⟩
def erase (origin : Nat) (fp : Footprint α) : Footprint α := ⟨fun i => fp.cell (origin + i)⟩
def interval (start length : Nat) : Set Nat := Set.Ico start (start + length)
def prefixRegion (length : Nat) : Set Nat := interval 0 length
def Within (fp : Footprint α) (region : Set Nat) : Prop := support fp ⊆ region
def Exact (fp : Footprint α) (region : Set Nat) : Prop := support fp = region
def Disjoint (a b : Footprint α) : Prop := ∀ ⦃i⦄, i ∈ a → i ∉ b
def FullyCovered (fp : Footprint α) (region : Set Nat) : Prop := region ⊆ support fp
def Touches (fp : Footprint α) (region : Set Nat) : Prop := ∃ i, i ∈ support fp ∩ region
def Partial (fp : Footprint α) (region : Set Nat) : Prop := Within fp region ∧ ¬ Exact fp region
end Footprint

/-- A structural list of existing absolute spans, adapted to a generic footprint. -/
def fromSegments {α : Type u} (segments : List Span.Absolute) (value : α) : Footprint α :=
  ⟨fun i => if ∃ s ∈ segments, s.start ≤ i ∧ i < s.stop then {value} else ∅⟩

structure DeclaredRegion where
  carrier : Set Nat
instance : Membership Nat DeclaredRegion := ⟨fun r i => i ∈ r.carrier⟩
@[ext] theorem DeclaredRegion.ext {a b : DeclaredRegion} (h : ∀ i, i ∈ a ↔ i ∈ b) : a = b := by
  cases a; cases b; congr; ext i; exact h i

/-- A law-carrying representation of a footprint. -/
class FootprintLike (R : Type u) (α : Type v) where
  footprint : R → Footprint α
  cell : R → Nat → Set α
  cell_spec (r : R) (i : Nat) : cell r i = (footprint r).cell i
namespace FootprintLike
variable {R : Type u} {α : Type v} [FootprintLike R α]
def support (r : R) : Set Nat := Silmaril.PossibleString.Footprint.support (@FootprintLike.footprint R α _ r)
theorem cell_iff (r : R) (i : Nat) : FootprintLike.cell r i = (@FootprintLike.footprint R α _ r).cell i := FootprintLike.cell_spec r i
end FootprintLike

structure ReadView (α : Type u) where
  read : Nat → Option α
namespace ReadView
variable {α : Type u}
def support (v : ReadView α) : Set Nat := {i | (v.read i).isSome}
def toFootprint (v : ReadView α) : Footprint α :=
  ⟨fun i => match v.read i with | some x => {x} | none => ∅⟩
@[simp] theorem mem_support (v : ReadView α) (i : Nat) : i ∈ support v ↔ (v.read i).isSome := by simp [support]
class Lawful (v : ReadView α) (region : Set Nat) : Prop where
  read_iff (i : Nat) : (v.read i).isSome ↔ i ∈ region
def Exact (v : ReadView α) (region : Set Nat) : Prop := support v = region
def Within (v : ReadView α) (region : Set Nat) : Prop := support v ⊆ region
end ReadView
end Silmaril.PossibleString
