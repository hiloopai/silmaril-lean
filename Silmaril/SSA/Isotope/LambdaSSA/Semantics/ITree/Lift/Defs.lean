module

public import Silmaril.SSA.Isotope.LambdaSSA.Semantics.ITree.Defs
public import Silmaril.Semantics.ITree.Signature.Tree.Defs

/-! # Mapping the atoms of runtime values

- `Value.map f`: rename every atom of a tagged runtime value by `f`. The
  carriers may be in different universes.
- `mapTransfer f`: the same on a labelled transfer.
- `mapTree a`: the identity translation of a weak tree with the result map
  `a`, across result universes.
- `liftPrim f g instr`: run a primitive on mapped-back arguments and map its
  results forward (`g` reads an upstairs value downstairs).
-/

@[expose] public section

namespace Silmaril.Isotope

universe u v

/-- Rename every atom of a runtime value. -/
def Value.map {α : Type u} {β : Type v} (f : α → β) : Value α → Value β
  | .atom a => .atom (f a)
  | .unit => .unit
  | .pair x y => .pair (x.map f) (y.map f)
  | .inl x => .inl (x.map f)
  | .inr x => .inr (x.map f)

end Silmaril.Isotope

namespace Silmaril.Isotope.LambdaSSA.Semantics.Interaction

open Silmaril.Elgot.ITree

universe u v w x

/-- Map the payload of a labelled transfer. -/
def mapTransfer {α : Type u} {β : Type v} (f : α → β) (p : Transfer α) : Transfer β :=
  (p.1, p.2.map f)

/-- Translate a weak tree's results, keeping its events. -/
def mapTree {F : Type w → Type w} {A : Type u} {B : Type v} (a : A → B) (t : Tree F A) : Tree F B :=
  Signature.Hom.tree (CategoryTheory.CategoryStruct.id (Signature.mk F) : Signature.mk F ⟶ Signature.mk F) a t

/-- Run a primitive on lowered arguments and lift its results. -/
def liftPrim {F : Type w → Type w} {Φ : Type x} {α : Type u} {β : Type v} (f : α → β) (g : β → α)
    (instr : Primitive F Φ α) : Primitive F Φ β :=
  fun op v => mapTree (Value.map f) (instr op (v.map g))

end Silmaril.Isotope.LambdaSSA.Semantics.Interaction
