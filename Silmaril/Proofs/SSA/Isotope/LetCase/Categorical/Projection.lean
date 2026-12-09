module

public import Silmaril.SSA.Isotope.LetCase.Categorical.Substitution.Thms
public import Silmaril.Proofs.SSA.Isotope.LetCase.Categorical.Substitution

/-! # Proofs: direct LetCase denotation of one-variable projection paths

At a one-variable context `x : X`, the projections `let (a, b) = x in a` and
`let (a, b) = x in b` denote the value maps `productIso.hom ≫ fst` and
`productIso.hom ≫ snd`. Running one value-map path and then another under the
binder denotes their composite.
-/

public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.dsimp.instances true

namespace Silmaril.Isotope.LetCase.Semantics.Categorical.ProjectionProofs

open CategoryTheory CategoryTheory.Limits CartesianMonoidalCategory
open scoped MonoidalCategory
open Silmaril.Isotope.LetCase.LocallyNameless
open LetIter.Semantics.Categorical (TypeModel InstructionModel envObj envSnocIso envPairHom
  boundVar dropSlot extend_map)

variable {τ : Type} [TypeFormers τ] {Φ : Type} [HasTy Φ τ]
  {V : Type*} {C : Type*} [Category V] [Category C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  (J : V ⥤ C) [DistributiveFreydCategory J]
  (M : TypeModel τ V) [InstructionModel J M Φ]

local notation "Γ₀" => (Ctx.nil : Ctx Empty τ)

omit [SymmetricCategory V] [DistributiveTensor V] in
/-- The environment pairing followed by the two newest bound reads. -/
theorem envPair_bv_one {X Y : τ} :
    envPairHom M Γ₀ (BoundCtx.nil.snoc (product X Y)) X Y ≫
        boundVar M (Γ := Γ₀) (β := ((BoundCtx.nil.snoc (product X Y)).snoc X).snoc Y) 1 =
      snd _ _ ≫ fst _ _ := by
  have h := SubstitutionProofs.envPair_components M (Γ := Γ₀) (BoundCtx.nil.snoc (product X Y)) X Y
  have := congrArg (fun f => f ≫ fst _ _) h
  simp only [Category.assoc, lift_fst] at this
  exact this

omit [SymmetricCategory V] [DistributiveTensor V] in
theorem envPair_bv_zero {X Y : τ} :
    envPairHom M Γ₀ (BoundCtx.nil.snoc (product X Y)) X Y ≫
        boundVar M (Γ := Γ₀) (β := ((BoundCtx.nil.snoc (product X Y)).snoc X).snoc Y) 0 =
      snd _ _ ≫ snd _ _ := by
  have h := SubstitutionProofs.envPair_components M (Γ := Γ₀) (BoundCtx.nil.snoc (product X Y)) X Y
  have := congrArg (fun f => f ≫ snd _ _) h
  simp only [Category.assoc, lift_snd] at this
  exact this

/-- `let (a, b) = x in a` denotes the first projection. -/
theorem denote_fst {X Y : τ} :
    denote J M (Derivation.let₂ (Φ := Φ) (Γ := Γ₀) (β := BoundCtx.nil.snoc (product X Y))
        (A := X) (B := Y) (.bv (ι := 0)) (.bv (ι := 1))) =
      J.map (boundVar M (Γ := Γ₀) (β := BoundCtx.nil.snoc (product X Y)) 0 ≫
        (M.productIso X Y).hom ≫ fst _ _) := by
  simp only [denote, Silmaril.Isotope.LetIter.ProofRelevant.Semantics.Categorical.bind, extend_map,
    ← J.map_comp]
  congr 1
  rw [envPair_bv_one, MonoidalCategory.id_tensorHom, whiskerLeft_snd_assoc, lift_snd_assoc]

/-- `let (a, b) = x in b` denotes the second projection. -/
theorem denote_snd {X Y : τ} :
    denote J M (Derivation.let₂ (Φ := Φ) (Γ := Γ₀) (β := BoundCtx.nil.snoc (product X Y))
        (A := X) (B := Y) (.bv (ι := 0)) (.bv (ι := 0))) =
      J.map (boundVar M (Γ := Γ₀) (β := BoundCtx.nil.snoc (product X Y)) 0 ≫
        (M.productIso X Y).hom ≫ snd _ _) := by
  simp only [denote, Silmaril.Isotope.LetIter.ProofRelevant.Semantics.Categorical.bind, extend_map,
    ← J.map_comp]
  congr 1
  rw [envPair_bv_zero, MonoidalCategory.id_tensorHom, whiskerLeft_snd_assoc, lift_snd_assoc]

/-- Running a value-map path and then another under the binder composes them. -/
theorem denote_seq {X Y B : τ} {π T : Tm Empty Φ 1}
    (dπ : Derivation Φ Γ₀ (BoundCtx.nil.snoc X) π Y) (dT : Derivation Φ Γ₀ (BoundCtx.nil.snoc Y) T B)
    (f : M.obj X ⟶ M.obj Y) (g : M.obj Y ⟶ M.obj B)
    (hπ : denote J M dπ = J.map (boundVar M (Γ := Γ₀) (β := BoundCtx.nil.snoc X) 0 ≫ f))
    (hT : denote J M dT = J.map (boundVar M (Γ := Γ₀) (β := BoundCtx.nil.snoc Y) 0 ≫ g)) :
    denote J M (.let₁ dπ (dT.underBinder (X := X))) =
      J.map (boundVar M (Γ := Γ₀) (β := BoundCtx.nil.snoc X) 0 ≫ f ≫ g) := by
  have hu := denote_underBinder J M (Γ := Γ₀) (β := BoundCtx.nil) (X := X) dT
  simp only [denote]
  rw [hu, hπ, hT]
  simp only [Silmaril.Isotope.LetIter.ProofRelevant.Semantics.Categorical.bind, extend_map,
    ← J.map_comp]
  congr 1
  have newest : (envSnocIso M Γ₀ BoundCtx.nil Y).hom ≫
      boundVar M (Γ := Γ₀) (β := BoundCtx.nil.snoc Y) 0 = snd _ _ :=
    associator_hom_snd_snd _ _ _
  rw [reassoc_of% newest, whiskerRight_snd_assoc, lift_snd_assoc, Category.assoc]

end Silmaril.Isotope.LetCase.Semantics.Categorical.ProjectionProofs
