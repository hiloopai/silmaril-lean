module

public import Silmaril.Formats.Category.Parser.Defs
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryProducts

@[expose] public section

namespace Silmaril.Proofs.Formats.Category.Parser
open CategoryTheory CategoryTheory.Limits

variable {σ : Type}

def taggedCofanIsColimit (X Y : EncCat σ) :
    IsColimit (BinaryCofan.mk (EncCat.taggedInl X Y) (EncCat.taggedInr X Y)) := by
  refine BinaryCofan.IsColimit.mk _ (fun f g => ⟨Sum.elim f.fn g.fn, ?_⟩)
    (fun _ _ => rfl) (fun _ _ => rfl) ?_
  · intro s a h
    cases a with
    | inl a => exact f.preserves s a h
    | inr a => exact g.preserves s a h
  · intro Z f g m hl hr
    apply EncCat.hom_ext
    funext a
    cases a with
    | inl a => exact congrArg (fun k : X ⟶ Z => k.fn a) hl
    | inr a => exact congrArg (fun k : Y ⟶ Z => k.fn a) hr

theorem relationBinaryCoproducts (σ : Type) : HasBinaryCoproducts (EncCat σ) := by
  let : ∀ {X Y : EncCat σ}, HasColimit (pair X Y) := fun {X Y} => ⟨⟨_, taggedCofanIsColimit X Y⟩⟩
  exact hasBinaryCoproducts_of_hasColimit_pair (EncCat σ)

theorem taggedUnion_functional_iff (X Y : FunEncCat σ) :
    (X.obj.taggedUnion Y.obj).rel.Functional ↔ Disjoint X.obj.rel.domain Y.obj.rel.domain := by
  rw [Set.disjoint_left]
  constructor
  · rintro h s ⟨a, ha⟩ ⟨b, hb⟩
    exact Sum.inl_ne_inr (h (a := Sum.inl a) (a' := Sum.inr b) ha hb)
  · intro disjoint s a b ha hb
    cases a with
    | inl a =>
      cases b with
      | inl b => exact congrArg Sum.inl (X.property ha hb)
      | inr b => exact (disjoint ⟨a, ha⟩ ⟨b, hb⟩).elim
    | inr a =>
      cases b with
      | inl b => exact (disjoint ⟨b, hb⟩ ⟨a, ha⟩).elim
      | inr b => exact congrArg Sum.inr (Y.property ha hb)

def functionalTaggedCofanIsColimit (X Y : FunEncCat σ)
    (h : Disjoint X.obj.rel.domain Y.obj.rel.domain) :
    let Z : FunEncCat σ := ⟨X.obj.taggedUnion Y.obj, (taggedUnion_functional_iff X Y).mpr h⟩
    IsColimit (BinaryCofan.mk (X := X) (Y := Y) (P := Z)
      ⟨EncCat.taggedInl X.obj Y.obj⟩ ⟨EncCat.taggedInr X.obj Y.obj⟩) :=
  BinaryCofan.IsColimit.mk _
    (fun f g => ⟨(taggedCofanIsColimit X.obj Y.obj).desc (BinaryCofan.mk f.hom g.hom)⟩)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ hl hr =>
      InducedCategory.hom_ext
        (BinaryCofan.IsColimit.hom_ext (taggedCofanIsColimit X.obj Y.obj)
          (congrArg (fun k : X ⟶ _ => k.hom) hl) (congrArg (fun k : Y ⟶ _ => k.hom) hr)))

end Silmaril.Proofs.Formats.Category.Parser
