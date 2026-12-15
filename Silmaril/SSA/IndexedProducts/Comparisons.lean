module

public import Silmaril.SSA.IndexedProducts.Categorical
public import Mathlib.CategoryTheory.Pi.Basic

/-! # Natural comparison of arbitrary chosen indexed and binary (co)products -/

@[expose] public section

namespace Silmaril.SSA.IndexedProducts.Categorical

open CategoryTheory Limits

universe u v
variable {C : Type u} [Category.{v} C] {n : Nat}

section Products

variable (L K : ∀ A : Fin n → C, LimitCone (Discrete.functor A))

/-- Componentwise action on the chosen product, determined by the projections. -/
def productFunctor : (Fin n → C) ⥤ C where
  obj A := (L A).cone.pt
  map {A B} f := Fan.IsLimit.lift (L B).isLimit (fun i => Fan.proj (L A).cone i ≫ f i)
  map_id A := by
    apply Fan.IsLimit.hom_ext (L A).isLimit
    simp
  map_comp {A B D} f g := by
    apply Fan.IsLimit.hom_ext (L D).isLimit
    simp

@[reassoc] theorem comparison_proj (A : Fin n → C) (i : Fin n) :
    ((L A).isLimit.conePointUniqueUpToIso (K A).isLimit).hom ≫ Fan.proj (K A).cone i =
      Fan.proj (L A).cone i :=
  (L A).isLimit.conePointUniqueUpToIso_hom_comp (K A).isLimit ⟨i⟩

/-- Unique comparison preserving the projection indexed by each field. -/
def productComparison : productFunctor L ≅ productFunctor K :=
  NatIso.ofComponents (fun A => (L A).isLimit.conePointUniqueUpToIso (K A).isLimit)
    (fun {A B} f => by
      apply Fan.IsLimit.hom_ext (K B).isLimit
      simp [productFunctor, comparison_proj, comparison_proj_assoc])

theorem productComparison_trans (N : ∀ A : Fin n → C, LimitCone (Discrete.functor A)) :
    productComparison L K ≪≫ productComparison K N = productComparison L N := by
  ext A
  apply Fan.IsLimit.hom_ext (N A).isLimit
  simp [productComparison, productFunctor, NatIso.ofComponents, comparison_proj]

variable {Z : C} {P : ∀ X Y : C, BinaryFan X Y}

/-- Replace a chosen indexed product by the unpadded fold, naturally in all fields. -/
def productIso (z : IsTerminal Z) (h : ∀ X Y, IsLimit (P X Y)) :
    productFunctor L ≅ productFunctor (fun A => ⟨fan Z P A, fanLimit z h A⟩) :=
  productComparison L _

end Products

section Coproducts

variable (L K : ∀ A : Fin n → C, ColimitCocone (Discrete.functor A))

def coproductFunctor : (Fin n → C) ⥤ C where
  obj A := (L A).cocone.pt
  map {A B} f := Cofan.IsColimit.desc (L A).isColimit (fun i => f i ≫ Cofan.inj (L B).cocone i)
  map_id A := by
    apply Cofan.IsColimit.hom_ext (L A).isColimit
    simp
  map_comp {A B D} f g := by
    apply Cofan.IsColimit.hom_ext (L A).isColimit
    simp

@[reassoc] theorem inj_comparison (A : Fin n → C) (i : Fin n) :
    Cofan.inj (L A).cocone i ≫ ((L A).isColimit.coconePointUniqueUpToIso (K A).isColimit).hom =
      Cofan.inj (K A).cocone i :=
  (L A).isColimit.comp_coconePointUniqueUpToIso_hom (K A).isColimit ⟨i⟩

/-- Unique comparison preserving injections and their tags. -/
def coproductComparison : coproductFunctor L ≅ coproductFunctor K :=
  NatIso.ofComponents (fun A => (L A).isColimit.coconePointUniqueUpToIso (K A).isColimit)
    (fun {A B} f => by
      apply Cofan.IsColimit.hom_ext (L A).isColimit
      simp [coproductFunctor, inj_comparison, inj_comparison_assoc])

theorem coproductComparison_trans (N : ∀ A : Fin n → C, ColimitCocone (Discrete.functor A)) :
    coproductComparison L K ≪≫ coproductComparison K N = coproductComparison L N := by
  ext A
  apply Cofan.IsColimit.hom_ext (L A).isColimit
  simp [coproductComparison, coproductFunctor, NatIso.ofComponents, inj_comparison, inj_comparison_assoc]

variable {Z : C} {P : ∀ X Y : C, BinaryCofan X Y}

/-- Replace a chosen indexed coproduct by the unpadded fold, naturally in all payloads. -/
def coproductIso (z : IsInitial Z) (h : ∀ X Y, IsColimit (P X Y)) :
    coproductFunctor L ≅ coproductFunctor (fun A => ⟨cofan Z P A, cofanColimit z h A⟩) :=
  coproductComparison L _

end Coproducts
end Silmaril.SSA.IndexedProducts.Categorical
