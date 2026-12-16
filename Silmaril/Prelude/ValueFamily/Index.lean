module

public import Silmaril.Prelude.ValueFamily.Defs

/-! # Indexing reflected fields

A singleton index fixes both the family and the tag in the index type.
For ordinary numeric indices the family must specify one common field type.
-/

@[expose] public section
namespace Silmaril.ValueFamily

universe k u v w
variable {Fam : Type k} {T : Type w}

/-- Index for exactly one field. The tag can itself be a run-time value. -/
structure FieldKey (F : Fam) [Family F] (t : Tag F) : Type where

abbrev fieldKey (F : Fam) [Family F] (t : Tag F) : FieldKey F t := .mk

/-- A field key in declaration order. -/
abbrev fieldAt (F : Fam) [Family F] [Ordered F] (i : Fin (Ordered.count F)) :=
  fieldKey F (fromFin F i)

instance {F : Fam} [Family F] {t : Tag F} [ProjectField T F t] :
    GetElem T (FieldKey F t) (El F t) (fun _ _ => True) where
  getElem x _ _ := projectField F t x

@[simp] theorem getElem_fieldKey (F : Fam) [Family F] (t : Tag F) [ProjectField T F t]
    (x : T) : x[fieldKey F t] = projectField F t x := rfl

/-- Every field has exactly the common type, with no conversion of its value. -/
class Uniform (F : Fam) [Family.{k,u,v} F] (α : outParam (Type v)) : Prop where
  type_eq : ∀ t, El F t = α

/-- Choose a family explicitly when a carrier has several interpretations. -/
structure FieldView (F : Fam) (T : Type w) where
  value : T

abbrev fieldView (F : Fam) (x : T) : FieldView F T := ⟨x⟩

variable (F : Fam) [Family.{k,u,v} F] [Ordered F] [GetField T F]
  {α : Type v} [Uniform F α]

/-- Install locally to opt a carrier into bare numeric indexing.
Lean's existing `Fin` instance reuses the same bound and projection. -/
abbrev fieldGetElem : GetElem T Nat α (fun _ i => i < Ordered.count F) where
  getElem x i h :=
    let t := fromFin F ⟨i, h⟩
    cast (Uniform.type_eq (F := F) t) (getField F t x)

instance : GetElem (FieldView F T) Nat α (fun _ i => i < Ordered.count F) where
  getElem v i h := (fieldGetElem F).getElem v.value i h

/-- Numeric indexing preserves the projected value across the type equality. -/
theorem getElem_fieldView (x : T) (i : Nat) (h : i < Ordered.count F) :
    HEq ((fieldView F x)[i]'h) (getField F (fromFin F ⟨i, h⟩) x) :=
  cast_heq _ _

end Silmaril.ValueFamily
