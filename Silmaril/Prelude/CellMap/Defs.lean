module

public import Mathlib.Data.Set.Defs

/-! # Cell maps

A `CellMap Addr α` assigns to every address a *cell*: the set of values allowed there.

* Membership in the fiber `c a` means that the value is allowed at `a`.
* An empty cell means that the address is absent in this view.
* A cell with two or more values is ambiguous.
* Correlation between addresses, and well-formedness conditions such as determinism or
  finite support, are not part of the type. They are separate predicates.

Cell maps are coordinate-independent. The natural-number specialization
`PossibleString.Point α = CellMap Nat α` keeps its strides, windows and packing, which
stay `Nat`-specialized. `ByteCells` is the byte specialization; `PossibleString.BytePoint`
is definitionally the same type.

`singletonValue?` is the one shared policy for reading a value from a cell: a singleton
`{v}` reads `some v`, and an empty or ambiguous cell reads `none`. `determinizeReader`
applies it at every address. -/

@[expose] public section

namespace Silmaril

universe u v

/-- The values allowed at every address. -/
abbrev CellMap (Addr : Type u) (α : Type v) := Addr → Set α

/-- Byte cells over natural addresses. -/
abbrev ByteCells := CellMap Nat UInt8

namespace CellMap

variable {Addr : Type u} {α : Type v}

/-- The shared singleton cell policy: `some v` exactly when the cell is `{v}`. -/
noncomputable def singletonValue? (x : Set α) : Option α := by
  classical
  exact if h : ∃ value, x = {value} then some h.choose else none

/-- Read every cell with the shared singleton policy. -/
noncomputable def determinizeReader (c : CellMap Addr α) : Addr → Option α :=
  fun address => singletonValue? (c address)

end CellMap

end Silmaril
