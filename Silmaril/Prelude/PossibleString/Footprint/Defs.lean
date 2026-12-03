module

public import Mathlib.Data.Set.BooleanAlgebra
public import Mathlib.Data.Set.Finite.Basic

/-!
# Natural-address footprints

A `Footprint` is a set of natural addresses, wrapped in a structure so that it has
its own name, membership, extensionality and order. It depends on Mathlib only; the
adapters to `PossibleString.Interval` and to `PossibleString.Point` are separate
modules (`Footprint.Interval`, `Footprint.Point`).

The order is inclusion of addresses, and `Footprint` is a complete Boolean algebra
(`⊥` has no address, `⊤` has every address, `⊔`, `⊓`, `\` and `ᶜ` act on addresses).
On top of it this module names the relations shared by footprint clients:

* subset is `≤`, and `Disjoint` is the lattice predicate;
* `Touches f g`: some address is in both (the negation of `Disjoint`). This is
  overlap, not adjacency: footprints that meet end to end do not touch;
* `CoveredBy f parts`: every address of `f` is in some part of an indexed family;
* `Tiles parts f`: the parts are pairwise disjoint and their union is exactly `f`;
* `Finite`, `BoundedBy f n` (every address is `< n`) and `Bounded`; on naturals
  a footprint is finite exactly when it is bounded.

Membership of a `Footprint` is a proposition and is not decidable in general.
`ofFinset` builds a footprint from a finite set of addresses; `toFinset` goes back
only from a proof of finiteness and is noncomputable. Executable enumeration
belongs to the finite constructors (for example `Interval.toFinset`), never to a
`Set`.

Theorems are in `Silmaril.Prelude.PossibleString.Footprint.Thms`.
-/

@[expose] public section

namespace Silmaril.PossibleString

/-- A set of natural addresses. -/
structure Footprint where
  /-- The addresses in the footprint. -/
  cells : Set Nat

namespace Footprint

instance : Membership Nat Footprint := ⟨fun f x => x ∈ f.cells⟩

/-- A footprint made from a set of addresses. -/
def ofSet (s : Set Nat) : Footprint := ⟨s⟩

/-- The footprint with one address. -/
def single (x : Nat) : Footprint := ⟨{x}⟩

/-- The footprint with the addresses of a finite set. -/
def ofFinset (s : Finset Nat) : Footprint := ⟨↑s⟩

/-- Membership of a finite constructor is decidable; membership of a general
footprint is not. -/
instance (y x : Nat) : Decidable (x ∈ single y) := inferInstanceAs (Decidable (x = y))

instance (s : Finset Nat) (x : Nat) : Decidable (x ∈ ofFinset s) :=
  inferInstanceAs (Decidable (x ∈ s))

/-! ## Order and Boolean algebra -/

instance : LE Footprint := ⟨fun f g => f.cells ≤ g.cells⟩
instance : LT Footprint := ⟨fun f g => f.cells < g.cells⟩
instance : Max Footprint := ⟨fun f g => ⟨f.cells ∪ g.cells⟩⟩
instance : Min Footprint := ⟨fun f g => ⟨f.cells ∩ g.cells⟩⟩
instance : SupSet Footprint := ⟨fun S => ⟨⋃ f ∈ S, f.cells⟩⟩
instance : InfSet Footprint := ⟨fun S => ⟨⋂ f ∈ S, f.cells⟩⟩
instance : Top Footprint := ⟨⟨Set.univ⟩⟩
instance : Bot Footprint := ⟨⟨∅⟩⟩
instance : Compl Footprint := ⟨fun f => ⟨f.cellsᶜ⟩⟩
instance : HImp Footprint := ⟨fun f g => ⟨f.cells ⇨ g.cells⟩⟩
instance : SDiff Footprint := ⟨fun f g => ⟨f.cells \ g.cells⟩⟩

theorem cells_injective : Function.Injective cells := fun f g h => by
  cases f; cases g; cases h; rfl

instance : CompleteBooleanAlgebra Footprint :=
  cells_injective.completeBooleanAlgebra cells Iff.rfl Iff.rfl (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ => rfl) (fun _ => rfl) rfl rfl (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

/-- Footprints are ordered exactly as their address sets. -/
def orderIsoSet : Footprint ≃o Set Nat where
  toFun := cells
  invFun := ofSet
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-! ## Named relations -/

/-- Some address is in both footprints: `Touches` is overlap, the negation of
`Disjoint`. It is not adjacency. Footprints that meet end to end, such as `{0, 1, 2}`
and `{3, 4}` (the intervals `[0, 3)` and `[3, 5)`, which are `Interval.Adjacent`),
share no address and do not touch. -/
def Touches (f g : Footprint) : Prop := ∃ x, x ∈ f ∧ x ∈ g

/-- Every address of `f` is in some member of the family `parts`. -/
def CoveredBy {ι : Sort*} (f : Footprint) (parts : ι → Footprint) : Prop :=
  ∀ x ∈ f, ∃ i, x ∈ parts i

/-- The family `parts` is pairwise disjoint and its union is exactly `f`. Empty parts
are allowed. -/
def Tiles {ι : Type*} (parts : ι → Footprint) (f : Footprint) : Prop :=
  Pairwise (fun i j => Disjoint (parts i) (parts j)) ∧ iSup parts = f

/-- The footprint has finitely many addresses. -/
def Finite (f : Footprint) : Prop := f.cells.Finite

/-- Every address of the footprint is below `n`. -/
def BoundedBy (f : Footprint) (n : Nat) : Prop := ∀ x ∈ f, x < n

/-- Some natural bounds every address of the footprint. -/
def Bounded (f : Footprint) : Prop := ∃ n, f.BoundedBy n

/-- The addresses of a finite footprint as a finite set. This is noncomputable: a
`Set` carries no enumeration. -/
noncomputable def toFinset (f : Footprint) (h : f.Finite) : Finset Nat := Set.Finite.toFinset h

end Footprint

end Silmaril.PossibleString
