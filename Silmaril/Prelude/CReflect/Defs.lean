module

public import Silmaril.Prelude.LayoutTree.Defs

/-! # Ordered field and variant types, independent of storage and values -/

@[expose] public section
namespace Silmaril.CReflect

/-- Declaration order is independent of the index representation and display names. -/
structure Slots where
  count : Nat
  Index : Type
  toFin : Index → Fin count
  fromFin : Fin count → Index
  from_to : ∀ i, fromFin (toFin i) = i
  to_from : ∀ j, toFin (fromFin j) = j
  name : Index → String
  type : Index → Type

abbrev Slots.ofFin (n : Nat) (names : Fin n → String) (types : Fin n → Type) : Slots :=
  ⟨n, Fin n, id, id, fun _ => rfl, fun _ => rfl, names, types⟩

abbrev Slots.empty : Slots := .ofFin 0 Fin.elim0 Fin.elim0

abbrev Slots.single (name : String) (T : Type) : Slots :=
  .ofFin 1 (fun _ => name) (fun _ => T)

/-- A semantic alternative has its own ordered list of source fields. -/
structure Shape where
  variants : Slots
  fields : variants.Index → Slots

abbrev Shape.record (T : Type) (fields : Slots) : Shape :=
  ⟨.single "" T, fun _ => fields⟩

abbrev Shape.union (variants : Slots) (fields : variants.Index → Slots) : Shape :=
  ⟨variants, fields⟩

class StructLike (T : Type) where
  fields : Slots

class HasShape (T : Type) where
  shape : Shape

/-- Includes records via their unique alternative. No active value is required. -/
abbrev UnionLike := HasShape

instance (priority := low) (T : Type) [StructLike T] : HasShape T :=
  ⟨.record T (StructLike.fields T)⟩

abbrev shapeOf (T : Type) [HasShape T] : Shape := HasShape.shape T

end Silmaril.CReflect
