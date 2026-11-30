module

public import Silmaril.Semantics.ModuleTranslation.Defs
public import Mathlib.CategoryTheory.Types.Basic

/-! The total category of signature-indexed body families and pointwise relations. -/

@[expose] public section

namespace Silmaril.Semantics.ModuleTranslation.BodyFamily

open CategoryTheory

universe u v

/-- An index type and a family over that type. -/
structure Total where
  Index : Type u
  family : BodyFamily.{u,v} Index

namespace Total

/-- A base map and a relation from the source family into the restricted target family. -/
structure Hom (X Y : Total.{u,v}) where
  base : X.Index → Y.Index
  body : X.family ⟶ (reindex base).obj Y.family

instance : Category (Total.{u,v}) where
  Hom := Hom
  id _ := ⟨id, 𝟙 _⟩
  comp f g := ⟨g.base ∘ f.base, f.body ≫ (reindex f.base).map g.body⟩
  id_comp f := by cases f; congr; exact Category.id_comp _
  comp_id f := by cases f; congr; exact Category.comp_id _
  assoc f g h := by congr 1; exact Category.assoc _ _ _

/-- Forget the body relation and keep the map of index types. -/
def projection : Total.{u,v} ⥤ Type u where
  obj X := X.Index
  map f := TypeCat.ofHom f.base
  map_id _ := rfl
  map_comp _ _ := rfl

/-- A graph relation over a base map is specified by a forward function on bodies. -/
def ofFunction {X Y : Total.{u,v}} (f : X.Index → Y.Index)
    (body : ∀ i, X.family i → Y.family (f i)) : X ⟶ Y :=
  ⟨f, graph (C := (reindex f).obj Y.family) body⟩

variable {X Y : Total.{u,v}}

/-- A restriction arrow has identity relations at the restricted indices. -/
def restriction (Y : Total.{u,v}) {I : Type u} (f : I → Y.Index) :
    (⟨I, (reindex f).obj Y.family⟩ : Total.{u,v}) ⟶ Y := ⟨f, 𝟙 _⟩

/-- Over a fixed base arrow, relation inclusion gives the 2-cells between lifts. -/
def LiftLE {f : X.Index → Y.Index} (r q : X.family ⟶ (reindex f).obj Y.family) : Prop :=
  r ≤ q

end Total
end Silmaril.Semantics.ModuleTranslation.BodyFamily
