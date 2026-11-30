module

public import Silmaril.Logic.Institution.Theory.Defs
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts

@[expose] public section

namespace Silmaril.Proofs.Logic.Institution.Theory

open CategoryTheory Limits Silmaril.Logic.Institution
open Silmaril.Logic.Institution.Theory

universe u v w m₁ m₂

variable {Sign : Type u} [Category.{v} Sign] {I : Sign ⥤ Room.{w, m₁, m₂}}

def productFanIsLimit {T U : Theory I} {c : BinaryFan T.sig U.sig} (hc : IsLimit c) :
    IsLimit (productFan c) := by
  let lift {R : Theory I} (f : R ⟶ T) (g : R ⟶ U) :=
    hc.lift (BinaryFan.mk f.hom.sig g.hom.sig)
  have fst {R : Theory I} (f : R ⟶ T) (g : R ⟶ U) :
      lift f g ≫ c.fst = f.hom.sig := hc.fac _ ⟨WalkingPair.left⟩
  have snd {R : Theory I} (f : R ⟶ T) (g : R ⟶ U) :
      lift f g ≫ c.snd = g.hom.sig := hc.fac _ ⟨WalkingPair.right⟩
  refine BinaryFan.IsLimit.mk _ (fun f g => homMk (lift f g) ?_)
    (fun f g => hom_ext (fst f g)) (fun f g => hom_ext (snd f g)) ?_
  · intro φ hφ
    have hfst := congrArg (fun k => (I.map k).sen φ) (fst f g)
    have hsnd := congrArg (fun k => (I.map k).sen φ) (snd f g)
    rw [I.map_comp] at hfst hsnd
    change (I.map (lift f g) ≫ I.map c.fst).sen φ ∈ T.sentences ∧
      (I.map (lift f g) ≫ I.map c.snd).sen φ ∈ U.sentences
    rw [hfst, hsnd]
    exact ⟨f.hom.mapsTo hφ, g.hom.mapsTo hφ⟩
  · intro R f g m hf hg
    apply hom_ext
    apply BinaryFan.IsLimit.hom_ext hc
    · exact (congrArg (fun h => h.hom.sig) hf).trans (fst f g).symm
    · exact (congrArg (fun h => h.hom.sig) hg).trans (snd f g).symm

theorem coproduct_sentences {T U : Theory I} (c : BinaryCofan T.sig U.sig) :
    (coproductCofan c).pt.sentences =
      (I.obj c.pt).closure ((I.map c.inl).sen '' T.sentences ∪ (I.map c.inr).sen '' U.sentences) := by
  let c' := (Cocone.precompose (pairComp T U (forget I)).hom).obj c
  have hinl : c'.ι.app ⟨WalkingPair.left⟩ = c.inl := Category.id_comp _
  have hinr : c'.ι.app ⟨WalkingPair.right⟩ = c.inr := Category.id_comp _
  change (I.obj c.pt).closure (⋃ j, (I.map (c'.ι.app j)).sen '' _) = _
  congr 1
  ext φ
  simp only [Set.mem_iUnion, Set.mem_union]
  constructor
  · rintro ⟨⟨⟨⟩⟩, h⟩
    · rw [hinl] at h
      exact Or.inl h
    · rw [hinr] at h
      exact Or.inr h
  · rintro (h | h)
    · exact ⟨⟨WalkingPair.left⟩, by rwa [hinl]⟩
    · exact ⟨⟨WalkingPair.right⟩, by rwa [hinr]⟩

def leastTheoryAdjunction (I : Sign ⥤ Room.{w, m₁, m₂}) : leastTheory I ⊣ forget I :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun S T =>
        { toFun := (forget I).map
          invFun := fun f => homMk (T := (leastTheory I).obj S) (T' := T) f (by
            intro φ hφ
            rw [← T.isClosed]
            exact fun M _ => ((I.map f).sat M φ).2 (hφ _ (by simp [Room.modelsOf])))
          left_inv := fun _ => hom_ext rfl
          right_inv := fun _ => rfl }
      homEquiv_naturality_left_symm := fun _ _ => hom_ext rfl
      homEquiv_naturality_right := fun _ _ => rfl }

def greatestTheoryAdjunction (I : Sign ⥤ Room.{w, m₁, m₂}) : forget I ⊣ greatestTheory I :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ _ =>
        { toFun := fun f => homMk f fun _ _ => Set.mem_univ _
          invFun := (forget I).map
          left_inv := fun _ => rfl
          right_inv := fun _ => hom_ext rfl }
      homEquiv_naturality_left_symm := fun _ _ => rfl
      homEquiv_naturality_right := fun _ _ => hom_ext rfl }

def coproductCofanIsColimit {T U : Theory I} {c : BinaryCofan T.sig U.sig} (hc : IsColimit c) :
    IsColimit (coproductCofan c) :=
  liftedCoconeIsColimit _ _ ((IsColimit.precomposeHomEquiv (pairComp T U (forget I)) c).symm hc)

/-- Two theories have a product exactly when their signatures have a product. -/
theorem hasBinaryProduct_iff (T U : Theory I) :
    HasBinaryProduct T U ↔ HasBinaryProduct T.sig U.sig := by
  constructor
  · intro h
    let := (leastTheoryAdjunction I).isRightAdjoint
    exact ⟨_, mapIsLimitOfPreservesOfIsLimit (forget I) _ _ (prodIsProd T U)⟩
  · intro h
    exact ⟨_, productFanIsLimit (prodIsProd T.sig U.sig)⟩

/-- Two theories have a coproduct exactly when their signatures have a coproduct. -/
theorem hasBinaryCoproduct_iff (T U : Theory I) :
    HasBinaryCoproduct T U ↔ HasBinaryCoproduct T.sig U.sig := by
  constructor
  · intro h
    let := (greatestTheoryAdjunction I).isLeftAdjoint
    exact ⟨_, mapIsColimitOfPreservesOfIsColimit (forget I) _ _ (coprodIsCoprod T U)⟩
  · intro h
    exact ⟨_, coproductCofanIsColimit (coprodIsCoprod T.sig U.sig)⟩

end Silmaril.Proofs.Logic.Institution.Theory
