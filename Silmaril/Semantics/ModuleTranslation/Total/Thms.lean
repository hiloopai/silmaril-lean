module

public import Silmaril.Semantics.ModuleTranslation.Total.Defs
public import Silmaril.Semantics.ModuleTranslation.Thms

@[expose] public section

namespace Silmaril.Semantics.ModuleTranslation.BodyFamily.Total

open CategoryTheory

universe u v

variable {X Y Z : Total.{u,v}}

theorem hom_ext {f g : X ⟶ Y} (base : f.base = g.base)
    (body : HEq f.body g.body) : f = g := by
  cases f; cases g; cases base; cases body; rfl

@[simp] theorem ofFunction_id (X : Total.{u,v}) :
    ofFunction id (fun i (b : X.family i) => b) = 𝟙 X := rfl

theorem ofFunction_comp (f : X.Index → Y.Index) (g : Y.Index → Z.Index)
    (p : ∀ i, X.family i → Y.family (f i)) (q : ∀ j, Y.family j → Z.family (g j)) :
    ofFunction (g ∘ f) (fun i b => q (f i) (p i b)) = ofFunction f p ≫ ofFunction g q :=
  hom_ext rfl (heq_of_eq (graph_comp (B := X.family) (C := (reindex f).obj Y.family)
    (D := (reindex (g ∘ f)).obj Z.family) p (fun i => q (f i))))

@[simp] theorem restriction_id (X : Total.{u,v}) : restriction X id = 𝟙 X := rfl

theorem restriction_comp (f : X.Index → Y.Index) (g : Y.Index → Z.Index) :
    restriction Z (g ∘ f) = restriction ⟨Y.Index, (reindex g).obj Z.family⟩ f ≫
      restriction Z g :=
  hom_ext rfl (heq_of_eq (Category.id_comp _).symm)

theorem lift_refl {f : X.Index → Y.Index} (r : X.family ⟶ (reindex f).obj Y.family) :
    LiftLE r r := le_rfl

theorem lift_trans {f : X.Index → Y.Index} {r q p : X.family ⟶ (reindex f).obj Y.family}
    (hr : LiftLE r q) (hq : LiftLE q p) : LiftLE r p :=
  le_trans hr hq

theorem lift_comp_mono {f : X.Index → Y.Index} {g : Y.Index → Z.Index}
    {r r' : X.family ⟶ (reindex f).obj Y.family}
    {q q' : Y.family ⟶ (reindex g).obj Z.family} (hr : LiftLE r r') (hq : LiftLE q q') :
    LiftLE (f := g ∘ f) (r ≫ (reindex f).map q) (r' ≫ (reindex f).map q') :=
  comp_mono hr (reindex_mono f hq)

/-- Reindexing preserves the tagged binary coproduct, including its mediator. -/
theorem reindex_desc {I J : Type u} (f : I → J) {A B C : BodyFamily.{u,v} J}
    (r : A ⟶ C) (q : B ⟶ C) :
    (reindex f).map (desc r q) = desc ((reindex f).map r) ((reindex f).map q) := rfl

end Silmaril.Semantics.ModuleTranslation.BodyFamily.Total
