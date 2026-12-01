module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.Values.Presentation.Defs
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.ChosenInstructionFreeSeeds
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithProductDestructureReturns.Term.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithBoundEntryEta.Thms

public section

namespace Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.ChosenInstructionFreeModel

open Silmaril Silmaril.Isotope.LambdaSSA Silmaril.Isotope.LambdaSSA.Region
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.Values.Presented

open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory
open Paper.Extension.Singleton
open Paper.Extension.Singleton.ValueCoproducts (valueSumCofan valueSumIsColimit)
open Paper.Extension.Singleton.Uniformity
open CfgEta.TypeCategory (returnRegion_typed)
open Silmaril.Isotope.LetIter.Semantics.Categorical (TypeModel InstructionModel)

universe u v w

variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ]
  {ε : Type w} [HasEff Φ ε] {pe : ε} (p : Presentation (τ := τ) (Φ := Φ) pe)

set_option hygiene false in
local notation "S" => p.Eqv
local notation "Q" => Paper.Extension.Singleton.TypeCategory S
local notation "π" => Paper.Extension.Singleton.projection S

set_option hygiene false in
local notation "Val" => ValueCategory p
set_option hygiene false in
local notation "inc" => inclusion p

theorem stateRepresentative {A B : Q} {f : A ⟶ B}
    (hf : HomProperty p f) :
    ∃ f₀ : A.as ⟶ B.as, InstructionFreeReturn f₀ ∧ (π).map f₀ = f := by
  obtain ⟨_, ⟨a, ha, hp, rfl⟩, he⟩ := hf.1.1
  refine ⟨_, ⟨a, ha, hp, rfl⟩, ?_⟩
  exact (Paper.UnaryReturn.mapped_returnTerm_eq_boundReturn (Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.ChosenInstructionFreeSeeds.includeUnary p) ha).symm.trans he

theorem uniformity {A D : Val} {B : Q}
    (f : A.obj ⟶ B ⨿ A.obj) (g : D.obj ⟶ B ⨿ D.obj) (h : A ⟶ D)
    (square : f ≫ coprod.map (𝟙 B) h.hom = h.hom ≫ g) :
    iterateChosen S f = h.hom ≫ iterateChosen S g := by
  obtain ⟨h₀, hp, ep⟩ := stateRepresentative p h.property
  rw [← ep] at square ⊢
  exact iterate_of_square f g hp square

section Freyd

set_option backward.isDefEq.respectTransparency false

attribute [local instance] valueCartesian valueHasFiniteCoproducts
local instance : Fact (StructuralValues.IncludesUnitEta S) := ⟨p.includesUnitEta⟩
attribute [local instance] StructuralValues.valueCartesian StructuralValues.valueBraided
  StructuralValues.computationPremonoidal StructuralValues.computationSymmetric
  StructuralValues.computationDistributive StructuralValues.valueDistributive
  StructuralValues.hasFiniteCoproducts guardedIteration guardedElgot

attribute [local instance] valueBraided

set_option hygiene false in
local notation "K" => @StructuralValues.fromPureReturns τ _ Φ _ S Bool noInstructions false

noncomputable local instance : (K).OplaxMonoidal :=
  Functor.OplaxMonoidal.ofChosenFiniteProducts (K)

open Functor.OplaxMonoidal Functor.LaxMonoidal

set_option backward.isDefEq.respectTransparency false in
private theorem comparison_tensor (X Y : Val) : δ (K) X Y = 𝟙 _ := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [δ_fst, Category.id_comp]
    rfl
  · rw [δ_snd, Category.id_comp]
    rfl

private theorem comparison_unit : η (K) = 𝟙 _ :=
  CartesianMonoidalCategory.toUnit_unique _ _

noncomputable local instance : (K).Monoidal :=
  letI (X Y : Val) : IsIso (δ (K) X Y) := by rw [comparison_tensor p]; exact (Iso.refl _).isIso_hom
  letI : IsIso (η (K)) := by rw [comparison_unit p]; exact (Iso.refl _).isIso_hom
  Functor.Monoidal.ofOplaxMonoidal (K)

private theorem comparison_tensor_hom (X Y : Val) : μ (K) X Y = 𝟙 ((K).obj (X ⊗ Y)) := by
  have h := Functor.Monoidal.δ_μ (K) X Y
  rw [comparison_tensor p] at h
  simpa only [Category.id_comp] using h

private theorem map_braid (X Y : Val) :
    (K).map (BraidedCategory.braiding X Y).hom = (BraidedCategory.braiding ((K).obj X) ((K).obj Y)).hom := by
  rw [← CartesianMonoidalCategory.lift_snd_fst, ← CartesianMonoidalCategory.lift_snd_fst]
  have h := Functor.Monoidal.lift_μ (K) (SemiCartesianMonoidalCategory.snd X Y)
    (SemiCartesianMonoidalCategory.fst X Y)
  rw [comparison_tensor_hom] at h
  change CartesianMonoidalCategory.lift _ _ ≫ 𝟙 _ = _ at h
  rw [Category.comp_id] at h
  exact h.symm

private theorem fullTensor (X Y : StructuralValues.ValueCategory S) :
    letI := StructuralValues.freyd S;
    (Functor.StrongPremonoidal.tensorIso (J := StructuralValues.inclusion S) X Y).hom = 𝟙 _ := by
  let := StructuralValues.freyd S
  obtain ⟨h, eq⟩ := StructuralValues.sharedTensor S X Y
  rw [eq]
  change eqToHom h = _
  rw [show h = rfl from Subsingleton.elim _ _]
  rfl

set_option backward.isDefEq.respectTransparency false in
@[instance_reducible]
noncomputable def freyd : FreydCategory inc where
  unitIso := Iso.refl _
  tensorIso _ _ := Iso.refl _
  tensor_naturality_left f Z := by
    have h := (StructuralValues.freyd S).tensor_naturality_left ((K).map f) ((K).obj Z)
    simp only [fullTensor p, Category.comp_id, Category.id_comp] at h
    have e := Functor.Monoidal.map_whiskerRight (K) f Z
    rw [comparison_tensor p, comparison_tensor_hom] at e
    change (K).map (f ▷ Z) = 𝟙 _ ≫ ((K).map f ▷ (K).obj Z) ≫ 𝟙 _ at e
    rw [Category.comp_id, Category.id_comp] at e
    simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
    exact h.trans (congrArg (StructuralValues.inclusion S).map e.symm)
  tensor_naturality_right X {Y Z} f := by
    have h := (StructuralValues.freyd S).tensor_naturality_right ((K).obj X) ((K).map f)
    simp only [fullTensor p, Category.comp_id, Category.id_comp] at h
    have e := Functor.Monoidal.map_whiskerLeft (K) X f
    rw [comparison_tensor p, comparison_tensor_hom] at e
    change (K).map (X ◁ f) = 𝟙 _ ≫ ((K).obj X ◁ (K).map f) ≫ 𝟙 _ at e
    rw [Category.comp_id, Category.id_comp] at e
    simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
    exact h.trans (congrArg (StructuralValues.inclusion S).map e.symm)
  associativity X Y Z := by
    have h := (StructuralValues.freyd S).associativity ((K).obj X) ((K).obj Y) ((K).obj Z)
    simp only [fullTensor p, PremonoidalCategory.whiskerLeft_id, PremonoidalCategory.id_whiskerRight,
      Category.comp_id, Category.id_comp] at h
    have e := Functor.Monoidal.map_associator (K) X Y Z
    rw [comparison_tensor p, comparison_tensor p, comparison_tensor_hom, comparison_tensor_hom] at e
    change (K).map (α_ X Y Z).hom = 𝟙 _ ≫ 𝟙 _ ▷ (K).obj Z ≫
      (α_ ((K).obj X) ((K).obj Y) ((K).obj Z)).hom ≫ (K).obj X ◁ 𝟙 _ ≫ 𝟙 _ at e
    simp only [MonoidalCategory.whiskerLeft_id, MonoidalCategory.id_whiskerRight,
      Category.id_comp, Category.comp_id] at e
    simp only [Iso.refl_hom, PremonoidalCategory.whiskerLeft_id,
      PremonoidalCategory.id_whiskerRight, Category.comp_id, Category.id_comp]
    exact h.trans (congrArg (StructuralValues.inclusion S).map e.symm)
  left_unitality X := by
    simp only [Iso.refl_hom, PremonoidalCategory.id_whiskerRight, Category.id_comp]
    rfl
  right_unitality X := by
    simp only [Iso.refl_hom, PremonoidalCategory.whiskerLeft_id, Category.id_comp]
    rfl
  braiding X Y := by
    have h := (StructuralValues.freyd S).braiding ((K).obj X) ((K).obj Y)
    simp only [fullTensor p, Category.comp_id, Category.id_comp] at h
    simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
    exact (congrArg (StructuralValues.inclusion S).map (map_braid p X Y)).trans h
  map_central f := (StructuralValues.freyd S).map_central ((K).map f)
  obj_bijective := ⟨fun {_ _} h => WideSubcategory.ext h, fun X => ⟨⟨X⟩, rfl⟩⟩


local infixr:70 " ×ₜ " => Silmaril.product
local infixr:65 " ⊕ₜ " => Silmaril.coprod
local notation "Obj" => Paper.Extension.Singleton.ofType S

set_option hygiene false in
local notation "Distrib" => DistributorReturns p

section
local instance : HasEff Φ Bool := noInstructions

open Paper.RetainedCase.Chosen (projectedDistributor_eq_iff)
open Paper.RetainedCase (distributorIso distributorIso_hom)

local notation "Base" => Paper.WithCaseReturns.JoinedStep (τ := τ) (Φ := Φ) false
local notation "Old" => Paper.Extension.Singleton.TypeCategory Base

private def liftCaseReturns : Old ⥤ Q :=
  CategoryTheory.Quotient.lift (homRel Base) (π) (by
    rintro _ _ _ _ ⟨r, s, hr, hs, hf, hg, eq⟩
    refine CategoryTheory.Quotient.sound (homRel S) ⟨r, s, hr, hs, hf, hg, eq.mapSeed ?_⟩
    rintro _ _ _ _ ((h | h) | h)
    · exact Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.ChosenInstructionFreeSeeds.includeProjection p h
    · exact p.includesUnitEta h
    · exact Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.ChosenInstructionFreeSeeds.includeCase p h)

private theorem lift_mem {X Y : Old} {f : X ⟶ Y}
    (h : DiscardPreservingReturn Base false f) :
    HomProperty p ((liftCaseReturns p).map f) := by
  obtain ⟨⟨g, hg, eg⟩, ⟨k, hk, ek⟩⟩ := h.1
  exact ⟨⟨⟨g, hg, congrArg (liftCaseReturns p).map eg⟩,
      ⟨k, hk, congrArg (liftCaseReturns p).map ek⟩⟩,
    ((liftCaseReturns p).map_comp _ _).symm.trans (congrArg (liftCaseReturns p).map h.2)⟩

private theorem forwardMem (X A B : τ) :
    HomProperty p (((π).mapIso (distributorIso X A B)).inv) :=
  lift_mem p (Paper.WithCaseReturns.forward_mem false X A B)

/-- At the retained distributor, membership has exactly one outstanding condition,
the instruction-free return representative. -/
theorem distributorReturns_iff :
    Distrib ↔
      ∀ X A B : τ, ProjectedPureReturn S false (((π).mapIso (distributorIso X A B)).hom) := by
  constructor
  · exact fun d X A B => (d X A B).1.1
  · intro d X A B
    obtain ⟨g, hg, eg⟩ := Paper.WithCaseReturns.inverse_copying_lift (Φ := Φ) false X A B
    exact ⟨⟨d X A B, ⟨g, hg, congrArg (liftCaseReturns p).map eg⟩⟩,
      congrArg (liftCaseReturns p).map (Paper.WithCaseReturns.inverse_discard (Φ := Φ) false X A B)⟩

open CfgEta.TypeCategory.Retained (distributorRegion distributorRegion_typed)
open Paper.WithCaseReturns (distributorTerm distributorTerm_typed distributorTerm_pure)
open CfgEta.TypeCategory (returnRegion)

/-- The explicit retained distributor expression is an instruction-free witness
whenever its return agrees with the literal region in the native closure. -/
theorem distributorReturns_of_rewrite
    (rewrite : ∀ X A B : τ, S [X ×ₜ (A ⊕ₜ B)] (returnRegion (distributorTerm : Tm Φ))
      distributorRegion [(X ×ₜ A) ⊕ₜ (X ×ₜ B)]) : Distrib := by
  apply (distributorReturns_iff p).2
  intro X A B
  refine ⟨_, ⟨_, distributorTerm_typed X A B, distributorTerm_pure false, rfl⟩, ?_⟩
  rw [Functor.mapIso_hom, distributorIso_hom]
  exact (Paper.Extension.Singleton.ofRegion_eq_iff S
    (returnRegion_typed (distributorTerm_typed X A B)) (distributorRegion_typed X A B)).2
    (.extra (returnRegion_typed (distributorTerm_typed X A B)).hasType
      (distributorRegion_typed X A B).hasType (rewrite X A B))

open Paper.RetainedLet (unpackTerm unpackBody)
theorem distributorReturn_rewrite_of_unpack {X A B : τ}
    (h : S [X ×ₜ (A ⊕ₜ B)]
      (unpackBody (returnRegion (.case (.var 0)
        (.inl (.pair (.var 2) (.var 0))) (.inr (.pair (.var 2) (.var 0))))))
      (returnRegion (distributorTerm : Tm Φ)) [(X ×ₜ A) ⊕ₜ (X ×ₜ B)]) :
    S [X ×ₜ (A ⊕ₜ B)] (returnRegion (distributorTerm : Tm Φ))
      distributorRegion [(X ×ₜ A) ⊕ₜ (X ×ₜ B)] := by
  let D := (X ×ₜ A) ⊕ₜ (X ×ₜ B)
  let Γ : VCtx τ := [A ⊕ₜ B, X]
  have left : Tm.BranchValue (A :: Γ) (.inl (.pair (.var 2) (.var 0)) : Tm Φ) D :=
    .inl (.pair (.var (i := 2) rfl) (.var (i := 0) rfl))
  have right : Tm.BranchValue (B :: Γ) (.inr (.pair (.var 2) (.var 0)) : Tm Φ) D :=
    .inr (.pair (.var (i := 2) rfl) (.var (i := 0) rfl))
  have scrut : Tm.HasType Γ (.var 0 : Tm Φ) (A ⊕ₜ B) := .var (i := 0) rfl
  let step := Paper.WithLetCase.Step.split scrut left.hasType right.hasType
  have caseReturn :
      Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.Eqv pe
        Γ (Paper.RetainedLet.returnOnce (.case (.var 0)
          (.inl (.pair (.var 2) (.var 0))) (.inr (.pair (.var 2) (.var 0)))))
        (.case (.var 0) (Paper.RetainedLet.returnOnce (.inl (.pair (.var 2) (.var 0))))
          (Paper.RetainedLet.returnOnce (.inr (.pair (.var 2) (.var 0))))) [D] :=
    .extra step.valueBranches.1.hasType step.valueBranches.2.hasType
      (.inl (.inl (.inl (.inr (.inr step)))))
  have reduce := caseReturn.trans (.case scrut
    ((Paper.WithBoundEntryEta.bindBranch (i := 0) (show At [D] 0 D from rfl) left.hasType).symm.mapSeed Or.inr)
    ((Paper.WithBoundEntryEta.bindBranch (i := 0) (show At [D] 0 D from rfl) right.hasType).symm.mapSeed Or.inr))
  have unpack := Paper.Extension.Eqv.let₂ (Tm.HasType.var (Φ := Φ) (i := 0)
      (show At [X ×ₜ (A ⊕ₜ B)] 0 (X ×ₜ (A ⊕ₜ B)) from rfl)) (reduce.renameVars
        (((Ren.wk ([] : VCtx τ) (X ×ₜ (A ⊕ₜ B))).lift X).lift (A ⊕ₜ B)))
  have h' := (Paper.Extension.Singleton.Uniformity.eqv_iff h.typed.1 h.typed.2).2 h
  have u := p.of_joined unpack
  exact Paper.Extension.Singleton.Uniformity.closed.contextual
    ((h'.symm.trans (.extra u.typed.1 u.typed.2 u)).mapSeed Or.inr)

private theorem map_whiskerLeft (X : τ) {U W : Val} (f : U ⟶ W) :
    (inc).map ((⟨Obj X⟩ : Val) ◁ f) = whiskerLeft S (Obj X) f.hom := by
  have h := (freyd p).tensor_naturality_right (⟨Obj X⟩ : Val) f
  change whiskerLeft S (Obj X) f.hom ≫ 𝟙 _ = 𝟙 _ ≫ (inc).map ((⟨Obj X⟩ : Val) ◁ f) at h
  rw [Category.comp_id, Category.id_comp] at h
  exact h.symm

private noncomputable def whiskeredSumIsColimit (d : Distrib) (X A B : τ) :
    IsColimit (BinaryCofan.map (MonoidalCategory.tensorLeft (⟨Obj X⟩ : Val))
      (valueSumCofan S false A B)) := by
  apply (valueSumIsColimit S false (copairPure p) (X ×ₜ A) (X ×ₜ B)).ofIsoColimit
  let D := (π).mapIso (distributorIso X A B)
  let e : (⟨Obj ((X ×ₜ A) ⊕ₜ (X ×ₜ B))⟩ : Val) ≅ ⟨Obj (X ×ₜ (A ⊕ₜ B))⟩ :=
    ⟨⟨D.inv, forwardMem p X A B⟩, ⟨D.hom, d X A B⟩,
      WideSubcategory.hom_ext _ D.inv_hom_id, WideSubcategory.hom_ext _ D.hom_inv_id⟩
  have legs := (projectedDistributor_eq_iff S X A B _).1
    (show D.hom = _ from congrArg (π).map (distributorIso_hom X A B))
  refine BinaryCofan.ext e ?_ ?_
  · apply (inc).map_injective
    change (sumCofan S (X ×ₜ A) (X ×ₜ B)).inl = (inc).map ((⟨Obj X⟩ : Val) ◁
      (valueSumCofan S false A B).inl) ≫ D.hom
    rw [map_whiskerLeft]
    exact legs.1.symm
  · apply (inc).map_injective
    change (sumCofan S (X ×ₜ A) (X ×ₜ B)).inr = (inc).map ((⟨Obj X⟩ : Val) ◁
      (valueSumCofan S false A B).inr) ≫ D.hom
    rw [map_whiskerLeft]
    exact legs.2.symm

private theorem whiskerPreservesBinary (d : Distrib) (X : Val) :
    PreservesColimitsOfShape (Discrete WalkingPair) (MonoidalCategory.tensorLeft X) where
  preservesColimit {F} := by
    let A : τ := (F.obj ⟨WalkingPair.left⟩).obj.as
    let B : τ := (F.obj ⟨WalkingPair.right⟩).obj.as
    let L := MonoidalCategory.tensorLeft X
    have : PreservesColimit (pair (F.obj ⟨WalkingPair.left⟩) (F.obj ⟨WalkingPair.right⟩)) L :=
      preservesColimit_of_preserves_colimit_cocone (valueSumIsColimit S false (copairPure p) A B)
        (BinaryCofan.isColimitMapCoconeEquiv.symm (whiskeredSumIsColimit p d X.obj.as A B))
    exact preservesColimit_of_iso_diagram L (diagramIsoPair F).symm

private theorem distributor_of_distributive [DistributiveTensor Val] : Distrib := by
  intro X A B
  let F := MonoidalCategory.tensorLeft (⟨Obj X⟩ : Val)
  have : ∀ {U W : Val}, IsIso (coprodComparison F U W) := fun {U W} =>
    DistributiveTensor.left_isIso (⟨Obj X⟩ : Val) U W
  have : PreservesColimitsOfShape (Discrete WalkingPair) F :=
    preservesBinaryCoproducts_of_isIso_coprodComparison F
  let c := valueSumCofan S false A B
  let hc := valueSumIsColimit S false (copairPure p) A B
  let hd := valueSumIsColimit S false (copairPure p) (X ×ₜ A) (X ×ₜ B)
  let hcF : IsColimit (BinaryCofan.map F c) :=
    BinaryCofan.isColimitMapCoconeEquiv (isColimitOfPreserves F hc)
  let v := hcF.coconePointUniqueUpToIso hd
  have eq : (inc).map v.hom = ((π).mapIso (distributorIso X A B)).hom := by
    rw [Functor.mapIso_hom, distributorIso_hom]
    apply (projectedDistributor_eq_iff S X A B _).2
    constructor
    · have hl := congrArg (inc).map (hcF.comp_coconePointUniqueUpToIso_hom hd ⟨WalkingPair.left⟩)
      change (inc).map (((⟨Obj X⟩ : Val) ◁ c.inl) ≫ v.hom) = (sumCofan S (X ×ₜ A) (X ×ₜ B)).inl at hl
      rw [Functor.map_comp, map_whiskerLeft] at hl
      exact hl
    · have hr := congrArg (inc).map (hcF.comp_coconePointUniqueUpToIso_hom hd ⟨WalkingPair.right⟩)
      change (inc).map (((⟨Obj X⟩ : Val) ◁ c.inr) ≫ v.hom) = (sumCofan S (X ×ₜ A) (X ×ₜ B)).inr at hr
      rw [Functor.map_comp, map_whiskerLeft] at hr
      exact hr
  rw [← eq]
  exact v.hom.property

end

theorem valueDistributive (d : Distrib) : DistributiveTensor Val where
  left_isIso X A B := by
    have := whiskerPreservesBinary p d X
    change IsIso (coprodComparison (MonoidalCategory.tensorLeft X) A B)
    infer_instance

theorem valueDistributive_iff : DistributiveTensor Val ↔ Distrib :=
  ⟨fun h => letI := h; distributor_of_distributive p, valueDistributive p⟩

@[instance_reducible]
noncomputable def strongElgotOfDistributorReturns (d : Distrib) :
    letI := valueDistributive p d
    StrongElgotFreydCategory inc :=
  letI := valueDistributive p d
  { toDistributiveFreydCategory := {
      toFreydCategory := freyd p
      preservesFiniteCoproducts := inclusionPreservesFiniteCoproducts p }
    uniformity := uniformity p
    iterate_whiskerLeft Z f := StructuralValues.iterate_whiskerLeft S Z f }

theorem sharedTensor (d : Distrib) (X Y : Val) :
    letI := valueDistributive p d
    letI := strongElgotOfDistributorReturns p d
    ∃ h : (inc).obj X ⊗ (inc).obj Y = (inc).obj (X ⊗ Y),
      Functor.StrongPremonoidal.tensorIso (J := (inc)) X Y = eqToIso h :=
  ⟨rfl, by change Iso.refl _ = _; rfl⟩

theorem centralUnit (d : Distrib) :
    letI := valueDistributive p d
    letI := strongElgotOfDistributorReturns p d
    FreydCategory.CentralUnit inc := by
  let := valueDistributive p d
  let := strongElgotOfDistributorReturns p d
  constructor
  change PremonoidalCategory.IsCentral (𝟙 _)
  exact PremonoidalCategory.isCentral_id _

end Freyd

section ExactValidity

open Semantics.Categorical
open Paper.WithAdministrativeReturns.WithGuardedTablePacking (Valid)

variable {T : Type 1} [TypeFormers T] {Ψ : Type} [HasTy Ψ T] [HasEff Ψ ε]
variable (p₁ : Presentation (τ := T) (Φ := Ψ) pe)
variable {Γ : VCtx T} {L : LCtx T} {r s : Region Ψ}

set_option hygiene false in
local notation "D" => DistributorReturns p₁
set_option hygiene false in
local notation "inc₁" => inclusion p₁

attribute [local instance] valueCartesian valueHasFiniteCoproducts
local instance : Fact (StructuralValues.IncludesUnitEta p₁.Eqv) :=
  ⟨p₁.includesUnitEta⟩
attribute [local instance] StructuralValues.computationPremonoidal StructuralValues.computationSymmetric
  StructuralValues.computationDistributive guardedIteration guardedElgot
attribute [local instance] valueBraided

theorem denote_eq_of_valid (d : D)
    (coherent :
      letI := valueDistributive p₁ d
      letI := strongElgotOfDistributorReturns p₁ d
      letI := instructions p₁
      RegionTypingCoherent (Φ := Ψ) inc₁ (typeModel p₁))
    (hr : HasType Γ r L) (hs : HasType Γ s L) (h : Valid hr hs) :
    letI := valueDistributive p₁ d
    letI := strongElgotOfDistributorReturns p₁ d
    letI := instructions p₁
    denoteRegion inc₁ (typeModel p₁) hr = denoteRegion inc₁ (typeModel p₁) hs := by
  let := valueDistributive p₁ d
  let := strongElgotOfDistributorReturns p₁ d
  let := instructions p₁
  let := centralUnit p₁ d
  let := coherent
  exact h inc₁ (typeModel p₁) (sharedTensor p₁ d)

end ExactValidity

end Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.ChosenInstructionFreeModel
