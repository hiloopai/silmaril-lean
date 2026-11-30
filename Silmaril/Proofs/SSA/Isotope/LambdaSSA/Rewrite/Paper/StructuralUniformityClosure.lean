module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.Extension.Singleton.Uniformity.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.Extension.Singleton.StructuralValues.Freyd.Iteration.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.Category.Singleton.Denotation.Functor.Iteration.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.RetainedLet.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Dispatcher.Singleton.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.Extension.Singleton.Denotation.Defs

namespace Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.StructuralUniformityClosure

open Silmaril Silmaril.Isotope.LambdaSSA Silmaril.Isotope.LambdaSSA.Region
open Silmaril.Isotope.LambdaSSA.Region.Paper.Extension.Singleton
open Silmaril.Isotope.LambdaSSA.Region.Paper.Extension.Singleton.Uniformity
open CategoryTheory CategoryTheory.Limits

universe u v
variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ]
  {Seed : VCtx τ → Region Φ → Region Φ → LCtx τ → Prop}
  {State : MorphismProperty (Paper.TypeCategory (τ := τ) Φ)}

public theorem closed : Closed Seed State (Least Seed State) where
  contextual h R c := c.contextual (h.mapSeed (fun h => h.imp_right (fun hl => hl R c)))
  uniformity := by
    intro A D B f g h hh square r s hr hs hf hg R c
    exact c.uniformity f g hh (fun a b h₁ h₂ => square a b h₁ h₂ R c) hr hs hf hg

public theorem project_eq_iff {A B : Paper.TypeCategory (τ := τ) Φ} (f g : A ⟶ B) :
    (projection (Least Seed State)).map f = (projection (Least Seed State)).map g ↔
      OnArrows (Least Seed State) f g := by
  constructor
  · rintro h r s hr hs rfl rfl
    exact closed.contextual (((ofRegion_eq_iff _ hr hs).mp h).mapSeed Or.inr)
  · intro h
    obtain ⟨_, hr, rfl⟩ :=
      Paper.TypeCategory.exists_ofRegion (A := (show τ from A)) (B := (show τ from B)) f
    obtain ⟨_, hs, rfl⟩ :=
      Paper.TypeCategory.exists_ofRegion (A := (show τ from A)) (B := (show τ from B)) g
    exact (ofRegion_eq_iff _ hr hs).mpr (.extra hr.hasType hs.hasType (h hr hs rfl rfl))

public theorem iterate_of_square {A D B : TypeCategory (Least Seed State)}
    (f : A ⟶ B ⨿ A) (g : D ⟶ B ⨿ D) {h : A.as ⟶ D.as} (hh : State h)
    (square : f ≫ coprod.map (𝟙 B) ((projection (Least Seed State)).map h) =
      (projection (Least Seed State)).map h ≫ g) :
    iterateChosen (Least Seed State) f =
      (projection (Least Seed State)).map h ≫ iterateChosen (Least Seed State) g := by
  obtain ⟨f₀, rfl⟩ := exists_projectStep _ f
  obtain ⟨g₀, rfl⟩ := exists_projectStep _ g
  have hsq : OnArrows (Least Seed State) (f₀ ≫ coprod.map (𝟙 B.as) h) (h ≫ g₀) :=
    (project_eq_iff _ _).mp ((projectSquare_iff _ f₀ g₀ h).mp square)
  have hiter := (project_eq_iff _ _).mpr (closed.uniformity f₀ g₀ hh hsq)
  simpa only [iterateChosen_projectStep, Functor.map_comp] using hiter

public theorem structuralUniformity_of_coverage
    (cover : ∀ {A D : TypeCategory (Least Seed State)} (h : A ⟶ D),
      StructuralValues.HomProperty (Least Seed State) h →
        ∃ h₀ : A.as ⟶ D.as, State h₀ ∧ (projection (Least Seed State)).map h₀ = h) :
    StructuralValues.StructuralUniformity (Least Seed State) := by
  intro A D B f g h square
  obtain ⟨h₀, hh, he⟩ := cover h.hom h.property
  change f ≫ coprod.map (𝟙 B) h.hom = h.hom ≫ g at square
  change iterateChosen (Least Seed State) f = h.hom ≫ iterateChosen (Least Seed State) g
  rw [← he] at square ⊢
  exact iterate_of_square f g hh square

section Soundness

set_option backward.isDefEq.respectTransparency false

open Silmaril.Isotope.LambdaSSA.Semantics.Categorical
open Silmaril.Isotope.LambdaSSA.Semantics.Categorical.SingletonDispatcher
open Silmaril.Isotope.LetIter.Semantics.Categorical (TypeModel InstructionModel)
open scoped MonoidalCategory

universe u₁ u₂ v₁ v₂
variable {V : Type u₁} {C : Type u₂} [Category.{v₁} V] [Category.{v₂} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [Iteration C] [ElgotCategory C] (J : V ⥤ C) [StrongElgotFreydCategory J]
  [FreydCategory.CentralUnit J]
  (M : TypeModel τ V) [InstructionModel J M Φ] [RegionTypingCoherent (Φ := Φ) J M]
  (shared : ∀ X Y : V, ∃ h : J.obj X ⊗ J.obj Y = J.obj (X ⊗ Y),
    Functor.StrongPremonoidal.tensorIso (J := J) X Y = eqToIso h)

local notation "P" => Paper.TypeCategory (τ := τ) Φ
local notation "F" => Paper.TypeCategory.denoteFunctor (Φ := Φ) J M shared
local notation "sum" => Paper.TypeCategory.denoteCoprodIso J M shared

include shared in
public theorem instructionFree_value {A D : P} {h : A ⟶ D} (hh : InstructionFreeReturn h) :
    ∃ p : M.obj (show τ from A) ⟶ M.obj (show τ from D), (F).map h = J.map p := by
  obtain ⟨_, ha, pure, rfl⟩ := hh
  let : HasEff Φ Bool := ⟨fun _ => true⟩
  have noPurePrimitive (f : Φ) : ¬ @IsPure Φ Bool ⟨fun _ => true⟩ false f := Bool.noConfusion
  obtain ⟨p, dp⟩ := pure.denotes_map J M ha (fun f hf => (noPurePrimitive f hf).elim)
  refine ⟨(λ_ (M.obj A)).inv ≫ p, ?_⟩
  change Paper.TypeCategory.denoteArrow J M _ = _
  rw [Paper.TypeCategory.denoteArrow_ofRegion J M shared, Paper.RetainedLet.returnOnce_denotation J M ha dp,
    J.map_comp]

private def DenoteEq (Γ : VCtx τ) (r s : Region Φ) (L : LCtx τ) : Prop :=
  ∀ (hr : HasType Γ r L) (hs : HasType Γ s L), denoteRegion J M hr = denoteRegion J M hs

omit [FreydCategory.CentralUnit J] [RegionTypingCoherent (Φ := Φ) J M] in
private theorem denoteEq_seed : SeedDenotes (Seed := DenoteEq (Φ := Φ) J M) J M :=
  fun h hr hs => ⟨_, denoteRegion_spec J M hr, h hr hs ▸ denoteRegion_spec J M hs⟩

include shared in
private theorem onArrows_denote_iff {A B : P} (f g : A ⟶ B) :
    OnArrows (DenoteEq (Φ := Φ) J M) f g ↔ (F).map f = (F).map g := by
  constructor
  · intro h
    obtain ⟨_, hr, rfl⟩ :=
      Paper.TypeCategory.exists_ofRegion (A := (show τ from A)) (B := (show τ from B)) f
    obtain ⟨_, hs, rfl⟩ :=
      Paper.TypeCategory.exists_ofRegion (A := (show τ from A)) (B := (show τ from B)) g
    change Paper.TypeCategory.denoteArrow J M _ = Paper.TypeCategory.denoteArrow J M _
    rw [Paper.TypeCategory.denoteArrow_ofRegion J M shared,
      Paper.TypeCategory.denoteArrow_ofRegion J M shared, denoteSingletonRegion,
      denoteSingletonRegion, h hr hs rfl rfl hr.hasType hs.hasType]
  · rintro h r s hr hs rfl rfl tr ts
    change Paper.TypeCategory.denoteArrow J M _ = Paper.TypeCategory.denoteArrow J M _ at h
    rw [Paper.TypeCategory.denoteArrow_ofRegion J M shared,
      Paper.TypeCategory.denoteArrow_ofRegion J M shared] at h
    let payloadIso : labelObj M [show τ from B] ≅ M.obj (show τ from B) :=
      ⟨singletonLabelPayload M B, labelInject M 0 rfl, payload_labelInject M B, labelInject_payload M B⟩
    have : IsIso (J.map (singletonLabelPayload M B)) := by
      change IsIso (J.mapIso payloadIso).hom
      infer_instance
    rw [denoteSingletonRegion, denoteSingletonRegion, cancel_epi, cancel_mono] at h
    exact h

include shared in
private theorem map_coprod {A D B : P} (h : A ⟶ D) :
    (F).map (coprod.map (𝟙 B) h) ≫ (sum B D).hom =
      (sum B A).hom ≫ coprod.map (𝟙 ((F).obj B)) ((F).map h) := by
  have inl :
      coprod.inl ≫ (sum B A).inv = (F).map (coprod.inl : B ⟶ B ⨿ A) := by
    rw [← Paper.TypeCategory.denoteFunctor_map_inl J M shared B A, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  have inr :
      coprod.inr ≫ (sum B A).inv = (F).map (coprod.inr : A ⟶ B ⨿ A) := by
    rw [← Paper.TypeCategory.denoteFunctor_map_inr J M shared B A, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  apply (cancel_epi (sum B A).inv).mp
  simp only [Iso.inv_hom_id_assoc]
  apply coprod.hom_ext
  · rw [← Category.assoc coprod.inl, inl, ← Functor.map_comp_assoc, coprod.inl_map,
      Category.id_comp, Paper.TypeCategory.denoteFunctor_map_inl, coprod.inl_map, Category.id_comp]
  · rw [← Category.assoc coprod.inr, inr, ← Functor.map_comp_assoc, coprod.inr_map,
      Functor.map_comp, Category.assoc, Paper.TypeCategory.denoteFunctor_map_inr, coprod.inr_map]

include shared in
private theorem denote_closed (sound : SeedDenotes (Seed := Seed) J M)
    (value : ∀ {A D : P} {h : A ⟶ D}, State h →
      ∃ p : M.obj (show τ from A) ⟶ M.obj (show τ from D), (F).map h = J.map p) :
    Closed Seed State (DenoteEq (Φ := Φ) J M) where
  contextual h hr hs :=
    h.sound J M shared (fun step => step.elim sound (denoteEq_seed J M)) hr hs
  uniformity := by
    intro A D B f g h hh square
    apply (onArrows_denote_iff J M shared _ _).mpr
    obtain ⟨p, hp⟩ := value hh
    have hs := (onArrows_denote_iff J M shared _ _).mp square
    have comm : ((F).map f ≫ (sum B A).hom) ≫ coprod.map (𝟙 ((F).obj B)) (J.map p) =
        J.map p ≫ (F).map g ≫ (sum B D).hom := by
      rw [← hp, Category.assoc, ← map_coprod (B := B) J M shared h, ← Functor.map_comp_assoc,
        hs, Functor.map_comp, Category.assoc]
    rw [Functor.map_comp, Paper.TypeCategory.denoteFunctor_map_iterate J M shared,
      Paper.TypeCategory.denoteFunctor_map_iterate J M shared, hp]
    exact ElgotFreydCategory.pure_uniformity J _ _ p comm

include shared in
public theorem sound (seeds : SeedDenotes (Seed := Seed) J M)
    (value : ∀ {A D : P} {h : A ⟶ D}, State h →
      ∃ p : M.obj (show τ from A) ⟶ M.obj (show τ from D), (F).map h = J.map p)
    {Γ : VCtx τ} {L : LCtx τ} {r s : Region Φ} (h : Least Seed State Γ r s L)
    (hr : HasType Γ r L) (hs : HasType Γ s L) :
    denoteRegion J M hr = denoteRegion J M hs :=
  h _ (denote_closed J M shared seeds value) hr hs

end Soundness

end Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.StructuralUniformityClosure
