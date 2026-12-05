module

public import Silmaril.Proofs.SSA.Isotope.Bridge.RegionIter.Sum
public import Silmaril.SSA.Isotope.LetIter.Categorical.Context.Iteration.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Labels.Thms
public import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Graph.RegionValidity

/-! # Proofs: one native CFG binder of the region compiler

`encodeDispatch e b` runs compiled entry code `e` and, on an internal jump,
iterates the dispatcher over compiled block code `b`. Given the structural
region arrows of the entry and every block (decoded by `decCFG`), the
original `.cfg` region denotes the compiled program after `contextMap`,
decoded by `decSum`. This generalizes the flat-graph assembly to arbitrary
block code. -/

public section

universe u v w h k

namespace Silmaril.Isotope.Morphism.SSAIter

open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory
open CartesianMonoidalCategory (fst snd lift)
open SSA.FiniteSum (sumTy append)
open LambdaSSA.Region (packedExitType)
open LambdaSSA.Semantics.Categorical (labelObj labelInject labelMap labelAppendSplit ctxObj
  finiteLabelInject labelObjToFinite CollectiveDenotes RegionDenotes)
open LetIter.Semantics.Categorical (TypeModel InstructionModel denote envObj envSnocIso boundVar dropSlot
  case_pre_map)
open LetIter.ProofRelevant.Semantics.Categorical (caseWithContext extend contextualLoop)
open LetIter.LocallyNameless renaming Tm → ITm, Derivation → IDer
open LambdaSSA.Acyclic (contextMap)
open LambdaSSA.Acyclic.Positional.Iter (bvD)

variable {τ Φ : Type u} [TypeFormers τ] [HasTy Φ τ]
  {V : Type v} {C : Type w} [Category.{h} V] [Category.{k} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [Iteration C] [ElgotCategory C] (J : V ⥤ C) [StrongElgotFreydCategory J]
  (M : TypeModel τ V) [InstructionModel J M Φ]

local notation "Γ₀" => (Ctx.nil : Ctx Empty τ)

attribute [-simp] SSA.FiniteSum.sumTy_succ SSA.FiniteSum.sumTy_zero

/-- Data-valued typing of `encodeDispatch`. -/
@[expose] def encodeDispatchD {blocks exits c : Nat} {β : BoundCtx τ c} {R : Fin blocks → τ} {L : Fin exits → τ}
    {e : ITm Empty Φ c} {b : Fin blocks → ITm Empty Φ (c + 1)}
    (de : IDer Φ Γ₀ β e (Silmaril.coprod (sumTy L) (sumTy R)))
    (db : ∀ i, IDer Φ Γ₀ (β.snoc (R i)) (b i) (Silmaril.coprod (sumTy L) (sumTy R))) :
    IDer Φ Γ₀ β (encodeDispatch e b) (sumTy L) :=
  .case de bvD (.iter bvD ((dispatchD R bvD (fun i => (db i).rename
    (LetIter.LocallyNameless.TypedRenaming.underBinder β (sumTy R) (R i)))).rename
      (LetIter.LocallyNameless.TypedRenaming.underBinder β (sumTy R) (sumTy R))))

namespace CfgProofs

variable {exits c : Nat} {β : BoundCtx τ c} {L : Fin exits → τ}

omit [SymmetricCategory V] [DistributiveTensor V] [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts C] [DistributivePremonoidalCategory C] [Iteration C] [ElgotCategory C]
  [StrongElgotFreydCategory J] [InstructionModel J M Φ] [HasTy Φ τ] in
theorem decCFG_split {blocks : Nat} (R : Fin blocks → τ) (L : Fin exits → τ) :
    decCFG M R L ≫ eqToHom (congrArg (labelObj M) (SSA.FiniteSum.ofFn_append R L)) ≫
        labelAppendSplit M (List.ofFn R) (List.ofFn L) =
      (M.coprodIso _ _).hom ≫ coprod.map (decSum M L) (decSum M R) := by
  simp only [decCFG, Category.assoc]
  congr 1
  apply coprod.hom_ext
  · simp only [coprod.inl_desc_assoc, coprod.inl_map, Category.assoc]
    congr 1
    apply LambdaSSA.Semantics.Categorical.SingletonDispatcher.labelHom_ext M
    intro j A hj
    rw [LambdaSSA.Semantics.Categorical.labelInject_labelMap_assoc, ← Category.assoc,
      LambdaSSA.Acyclic.FlatLetCase.Graph.labelInject_cast M (SSA.FiniteSum.ofFn_append R L) _
        ((SSA.FiniteSum.ofFn_append R L) ▸ LambdaSSA.Acyclic.FlatLetCase.ren_exit R L hj),
      LambdaSSA.Semantics.Categorical.labelAppendSplit_exit M R (List.ofFn L) hj]
  · simp only [coprod.inr_desc_assoc, coprod.inr_map, Category.assoc]
    congr 1
    apply LambdaSSA.Semantics.Categorical.SingletonDispatcher.labelHom_ext M
    intro j A hj
    have hlt : j < blocks := by
      have := (List.getElem?_eq_some_iff.mp hj).1
      simpa using this
    obtain rfl : R ⟨j, hlt⟩ = A := by
      have t := hj
      simp only [LambdaSSA.At, List.getElem?_ofFn] at t
      simpa [hlt] using t
    have hj' : LambdaSSA.At (List.ofFn R ++ List.ofFn L) j (R ⟨j, hlt⟩) := by
      simp only [LambdaSSA.At] at hj ⊢
      rw [List.getElem?_append_left (by simpa using hlt)]
      exact hj
    rw [LambdaSSA.Semantics.Categorical.labelInject_labelMap_assoc, ← Category.assoc]
    exact (congrArg (· ≫ _) (LambdaSSA.Acyclic.FlatLetCase.Graph.labelInject_cast M
      (SSA.FiniteSum.ofFn_append R L) _ hj')).trans
      (LambdaSSA.Semantics.Categorical.labelAppendSplit_local M R (List.ofFn L) ⟨j, hlt⟩ hj' hj)

omit [SymmetricCategory V] [DistributiveTensor V] [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts C] [DistributivePremonoidalCategory C] [Iteration C] [ElgotCategory C]
  [StrongElgotFreydCategory J] [InstructionModel J M Φ] [HasTy Φ τ] in
theorem decCFG_split_map {blocks : Nat} {R : Fin blocks → τ} {Y Z : C}
    (a : Y ⟶ Z) (b : Z ⟶ J.obj (M.obj (Silmaril.coprod (sumTy L) (sumTy R)))) :
    ((a ≫ b ≫ J.map (decCFG M R L)) ≫
        J.map (eqToHom (congrArg (labelObj M) (SSA.FiniteSum.ofFn_append R L)))) ≫
      J.map (labelAppendSplit M (List.ofFn R) (List.ofFn L)) =
    (a ≫ b ≫ J.map (M.coprodIso _ _).hom) ≫ J.map (coprod.map (decSum M L) (decSum M R)) := by
  simp only [Category.assoc, ← J.map_comp]
  rw [decCFG_split]

section Assembly

variable {n : Nat} {R : Fin (n + 1) → τ}
  {e : ITm Empty Φ c} {b : Fin (n + 1) → ITm Empty Φ (c + 1)}

/-- The arrow of block `i`'s compiled code on the loop environment. -/
noncomputable def blockArrow
    (db : ∀ i, IDer Φ Γ₀ (β.snoc (R i)) (b i) (Silmaril.coprod (sumTy L) (sumTy R))) (i : Fin (n + 1)) :
    J.obj (envObj M Γ₀ β ⊗ M.obj (R i)) ⟶ J.obj (M.obj (Silmaril.coprod (sumTy L) (sumTy R))) :=
  J.map (envSnocIso M Γ₀ β (R i)).hom ≫ denote J M (db i)

/-- The loop body of the compiled CFG on the reduced environment. -/
noncomputable def loopBody
    (db : ∀ i, IDer Φ Γ₀ (β.snoc (R i)) (b i) (Silmaril.coprod (sumTy L) (sumTy R))) :
    J.obj (envObj M Γ₀ β ⊗ M.obj (sumTy R)) ⟶ J.obj (M.obj (sumTy L) ⨿ M.obj (sumTy R)) :=
  dispF M J R (blockArrow J M db) ≫ J.map (M.coprodIso _ _).hom

theorem encodeDispatchD_denote [FreydCategory.CentralUnit J] {blocks : Nat} {R : Fin blocks → τ}
    {b : Fin blocks → ITm Empty Φ (c + 1)}
    (de : IDer Φ Γ₀ β e (Silmaril.coprod (sumTy L) (sumTy R)))
    (db : ∀ i, IDer Φ Γ₀ (β.snoc (R i)) (b i) (Silmaril.coprod (sumTy L) (sumTy R))) :
    denote J M (encodeDispatchD de db) =
      caseWithContext J (denote J M de ≫ J.map (M.coprodIso _ _).hom)
        (J.map (snd (envObj M Γ₀ β) (M.obj (sumTy L))))
        (contextualLoop J (dispF M J R (fun i => J.map (envSnocIso M Γ₀ β (R i)).hom ≫ denote J M (db i)) ≫
          J.map (M.coprodIso _ _).hom)) := by
  have hL : J.map (envSnocIso M Γ₀ β (sumTy L)).hom ≫
      denote J M (bvD (Φ := Φ) (Γ := Γ₀) (β := β) (A := sumTy L)) = J.map (snd (envObj M Γ₀ β) (M.obj (sumTy L))) :=
    (J.map_comp _ _).symm.trans (congrArg J.map (LambdaSSA.Acyclic.FlatLetCase.Graph.envSnoc_boundVar M β _))
  have hD : J.map (envSnocIso M Γ₀ β (sumTy R)).hom ≫ denote J M (dispatchD R (bvD (Φ := Φ) (Γ := Γ₀))
      (fun i => (db i).rename (LetIter.LocallyNameless.TypedRenaming.underBinder β (sumTy R) (R i)))) =
      dispF M J R (fun i => J.map (envSnocIso M Γ₀ β (R i)).hom ≫ denote J M (db i)) := by
    rw [denote_dispatchD]
    simp only [LetIter.Semantics.Categorical.denote_underBinder]
    rw [← dispF_pre_map M J (dropSlot M β (sumTy R)), reassoc_of% (envSnoc_extend_drop M J β (sumTy R))]
  have hR : J.map (envSnocIso M Γ₀ β (sumTy R)).hom ≫
      LetIter.ProofRelevant.Semantics.Categorical.bind J (denote J M (bvD (Φ := Φ) (Γ := Γ₀) (β := β) (A := sumTy R)))
        (contextualLoop J (J.map (envSnocIso M Γ₀ (β.snoc (sumTy R)) (sumTy R)).hom ≫
          denote J M ((dispatchD R (bvD (Φ := Φ) (Γ := Γ₀))
            (fun i => (db i).rename (LetIter.LocallyNameless.TypedRenaming.underBinder β (sumTy R) (R i)))).rename
              (LetIter.LocallyNameless.TypedRenaming.underBinder β (sumTy R) (sumTy R))) ≫
            J.map (M.coprodIso (sumTy L) (sumTy R)).hom)) =
      contextualLoop J (dispF M J R (fun i => J.map (envSnocIso M Γ₀ β (R i)).hom ≫ denote J M (db i)) ≫
        J.map (M.coprodIso _ _).hom) := by
    rw [reassoc_of% (LetIter.Semantics.Categorical.denote_underBinder J M _), reassoc_of% hD,
      LetIter.Semantics.Categorical.contextualLoop_pre_map]
    unfold LetIter.ProofRelevant.Semantics.Categorical.bind
    rw [reassoc_of% (envSnoc_extend_drop M J β (sumTy R))]
  change caseWithContext J _ (J.map _ ≫ denote J M bvD) (J.map _ ≫ LetIter.ProofRelevant.Semantics.Categorical.bind J
    (denote J M bvD) _) = _
  rw [hL]
  exact congrArg _ hR

theorem square [FreydCategory.CentralUnit J]
    (db : ∀ i, IDer Φ Γ₀ (β.snoc (R i)) (b i) (Silmaril.coprod (sumTy L) (sumTy R)))
    (coll : J.obj (ctxObj M β.toList ⊗ LambdaSSA.Semantics.Categorical.finiteLabelObj M R) ⟶
      J.obj (labelObj M (List.ofFn R ++ List.ofFn L)))
    (dc : CollectiveDenotes J M β.toList R (List.ofFn L)
      (fun i => (J.map (contextMap M (β.snoc (R i))) ≫ denote J M (db i) ≫
        J.map (decCFG M R L)) ≫ J.map (eqToHom (congrArg (labelObj M) (SSA.FiniteSum.ofFn_append R L))))
      coll) :
    caseWithContext J (J.map ((𝟙 _) ⊗ₘ labelObjToFinite M R) ≫ coll ≫
        J.map (labelAppendSplit M (List.ofFn R) (List.ofFn L)))
      (J.map (snd (ctxObj M β.toList ⊗ labelObj M (List.ofFn R)) (labelObj M (List.ofFn L)) ≫ coprod.inl))
      (J.map ((fst (ctxObj M β.toList) (labelObj M (List.ofFn R)) ▷ labelObj M (List.ofFn R)) ≫
        (snd _ _ ≫ encSum M R) ≫ coprod.inr)) =
    J.map (lift (fst (ctxObj M β.toList) (labelObj M (List.ofFn R))) (snd _ _ ≫ encSum M R)) ≫
      (J.map (contextMap M β ▷ M.obj (sumTy R)) ≫ loopBody J M db ≫
        J.map (coprod.map (decSum M L) (𝟙 _))) := by
  apply LambdaSSA.Acyclic.FlatLetCase.Graph.labelCtx_ext J M R
  intro i
  refine Eq.trans (case_pre_map J _ _ _ _).symm ?_
  have hn : J.map (ctxObj M β.toList ◁ labelInject M i.val (SSA.FiniteSum.at_ofFn R i)) ≫
      J.map ((𝟙 _) ⊗ₘ labelObjToFinite M R) ≫ coll ≫ J.map (labelAppendSplit M (List.ofFn R) (List.ofFn L)) =
      (J.map (contextMap M (β.snoc (R i))) ≫ denote J M (db i) ≫
        J.map (M.coprodIso _ _).hom) ≫ J.map (coprod.map (decSum M L) (decSum M R)) := by
    rw [← J.map_comp_assoc, MonoidalCategory.id_tensorHom, ← MonoidalCategory.whiskerLeft_comp,
      LambdaSSA.Semantics.Categorical.labelObjToFinite_local, ← MonoidalCategory.id_tensorHom,
      ← Category.assoc, dc.restrict i]
    exact decCFG_split_map J M _ _
  rw [hn]
  refine (LambdaSSA.Acyclic.FlatLetCase.Graph.case_map_scrutinee J _ _ _ _ _).trans ?_
  have hl : J.map ((ctxObj M β.toList ⊗ M.obj (R i)) ◁ decSum M L) ≫
      J.map ((ctxObj M β.toList ◁ labelInject M i.val (SSA.FiniteSum.at_ofFn R i)) ▷ labelObj M (List.ofFn L)) ≫
        J.map (snd (ctxObj M β.toList ⊗ labelObj M (List.ofFn R)) (labelObj M (List.ofFn L)) ≫ coprod.inl) =
      J.map (snd (ctxObj M β.toList ⊗ M.obj (R i)) (M.obj (sumTy L)) ≫
        (decSum M L ≫ (coprod.inl : _ ⟶ labelObj M (List.ofFn L) ⨿ M.obj (sumTy R)))) := by
    rw [← J.map_comp, ← J.map_comp]
    congr 1
    simp
  have hr : J.map ((ctxObj M β.toList ⊗ M.obj (R i)) ◁ decSum M R) ≫
      J.map ((ctxObj M β.toList ◁ labelInject M i.val (SSA.FiniteSum.at_ofFn R i)) ▷ labelObj M (List.ofFn R)) ≫
        J.map ((fst (ctxObj M β.toList) (labelObj M (List.ofFn R)) ▷ labelObj M (List.ofFn R)) ≫
          (snd _ _ ≫ encSum M R) ≫ coprod.inr) =
      J.map (snd (ctxObj M β.toList ⊗ M.obj (R i)) (M.obj (sumTy R)) ≫
        (coprod.inr : _ ⟶ labelObj M (List.ofFn L) ⨿ M.obj (sumTy R))) := by
    rw [← J.map_comp, ← J.map_comp]
    congr 1
    simp [reassoc_of% (SumProofs.decSum_encSum M R)]
  refine (congrArg₂ (caseWithContext J _) hl hr).trans ?_
  refine (LetIter.Semantics.Categorical.case_return_map J _ _ _).trans ?_
  have hp : (ctxObj M β.toList ◁ labelInject M i.val (SSA.FiniteSum.at_ofFn R i)) ≫
      lift (fst (ctxObj M β.toList) (labelObj M (List.ofFn R))) (snd _ _ ≫ encSum M R) ≫
        (contextMap M β ▷ M.obj (sumTy R)) =
      (contextMap M β ▷ M.obj (R i)) ≫ (envObj M Γ₀ β ◁ injVal M R i) := by
    ext
    · simp
    · simp only [Category.assoc, CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.whiskerRight_snd,
        CartesianMonoidalCategory.whiskerLeft_snd_assoc, CartesianMonoidalCategory.whiskerLeft_snd]
      rw [SumProofs.labelInject_encSum, CartesianMonoidalCategory.whiskerRight_snd_assoc]
  have hd : coprod.desc (decSum M L ≫
      (coprod.inl : _ ⟶ labelObj M (List.ofFn L) ⨿ M.obj (sumTy R))) coprod.inr =
      coprod.map (decSum M L) (𝟙 _) := by
    apply coprod.hom_ext <;> simp
  rw [hd, ← J.map_comp_assoc, ← J.map_comp_assoc, Category.assoc, hp, J.map_comp_assoc]
  have hR : J.map (envObj M Γ₀ β ◁ injVal M R i) ≫ loopBody J M db =
      J.map (envSnocIso M Γ₀ β (R i)).hom ≫ denote J M (db i) ≫ J.map (M.coprodIso _ _).hom := by
    rw [loopBody, reassoc_of% (dispF_inject M J R i (blockArrow J M db)), blockArrow, Category.assoc]
  show (J.map ((contextMap M β ▷ M.obj (R i)) ≫ (envSnocIso M Γ₀ β (R i)).hom) ≫
    denote J M (db i) ≫ J.map (M.coprodIso _ _).hom) ≫ _ = _
  rw [J.map_comp, Category.assoc, reassoc_of% hR]
  simp only [Category.assoc]

theorem cfg_denotes [FreydCategory.CentralUnit J] {entry : LambdaSSA.Region Φ}
    {blocks : Fin (n + 1) → LambdaSSA.Region Φ}
    (he : LambdaSSA.Region.HasType β.toList entry (List.ofFn R ++ List.ofFn L))
    (hb : ∀ i, LambdaSSA.Region.HasType (R i :: β.toList) (blocks i) (List.ofFn R ++ List.ofFn L))
    (de : IDer Φ Γ₀ β e (Silmaril.coprod (sumTy L) (sumTy R)))
    (db : ∀ i, IDer Φ Γ₀ (β.snoc (R i)) (b i) (Silmaril.coprod (sumTy L) (sumTy R)))
    (dE : RegionDenotes J M he ((J.map (contextMap M β) ≫ denote J M de ≫ J.map (decCFG M R L)) ≫
      J.map (eqToHom (congrArg (labelObj M) (SSA.FiniteSum.ofFn_append R L)))))
    (dB : ∀ i, RegionDenotes J M (hb i) ((J.map (contextMap M (β.snoc (R i))) ≫ denote J M (db i) ≫
      J.map (decCFG M R L)) ≫ J.map (eqToHom (congrArg (labelObj M) (SSA.FiniteSum.ofFn_append R L)))))
    (central : PremonoidalCategory.IsCentral
      (J.map (LetIter.ProofRelevant.Semantics.Categorical.duplicate (ctxObj M β.toList)) ≫
        (Functor.StrongPremonoidal.tensorIso (J := J) (ctxObj M β.toList) (ctxObj M β.toList)).inv)) :
    RegionDenotes J M (LambdaSSA.Region.HasType.cfg R he hb)
      (J.map (contextMap M β) ≫ denote J M (encodeDispatchD de db) ≫ J.map (decSum M L)) := by
  let fb : ∀ i, J.obj (ctxObj M (R i :: β.toList)) ⟶ J.obj (labelObj M (List.ofFn R ++ List.ofFn L)) :=
    fun i => (J.map (contextMap M (β.snoc (R i))) ≫ denote J M (db i) ≫
      J.map (decCFG M R L)) ≫ J.map (eqToHom (congrArg (labelObj M) (SSA.FiniteSum.ofFn_append R L)))
  obtain ⟨coll, dc⟩ := LambdaSSA.Semantics.Categorical.collectiveDenotes_exists_succ J M n β.toList R
    (List.ofFn L) fb
  have W := LambdaSSA.Semantics.Categorical.RegionDenotes.cfg (R := R) he hb dE dB dc
  have hu := LetIter.Semantics.Categorical.contextualLoop_uniformity_of_diagonal J central _
    (J.map (contextMap M β ▷ M.obj (sumTy R)) ≫ loopBody J M db ≫
      J.map (coprod.map (decSum M L) (𝟙 _)))
    (snd _ _ ≫ encSum M R) (square J M db coll dc)
  have hloop : J.map (ctxObj M β.toList ◁ decSum M R) ≫
      contextualLoop J
        (J.map ((𝟙 _) ⊗ₘ labelObjToFinite M R) ≫ coll ≫ J.map (labelAppendSplit M (List.ofFn R) (List.ofFn L))) =
      J.map (contextMap M β ▷ M.obj (sumTy R)) ≫
        (contextualLoop J (loopBody J M db) ≫ J.map (decSum M L)) := by
    rw [hu, ← J.map_comp_assoc]
    have hid : (ctxObj M β.toList ◁ decSum M R) ≫
        lift (fst (ctxObj M β.toList) (labelObj M (List.ofFn R))) (snd _ _ ≫ encSum M R) = 𝟙 _ := by
      ext
      · simp
      · simp only [Category.assoc, CartesianMonoidalCategory.lift_snd, Category.id_comp,
          CartesianMonoidalCategory.whiskerLeft_snd_assoc]
        rw [SumProofs.decSum_encSum, Category.comp_id]
    rw [hid, J.map_id, Category.id_comp, LetIter.Semantics.Categorical.contextualLoop_pre_map,
      LetIter.Semantics.Categorical.contextualLoop_map_value_exit]
  have hleft : J.map (ctxObj M β.toList ◁ decSum M L) ≫
      J.map (snd (ctxObj M β.toList) (labelObj M (List.ofFn L))) =
      J.map (contextMap M β ▷ M.obj (sumTy L)) ≫
        (J.map (snd (envObj M Γ₀ β) (M.obj (sumTy L))) ≫ J.map (decSum M L)) := by
    simp only [← J.map_comp]
    congr 1
    simp
  have key : caseWithContext J (((J.map (contextMap M β) ≫ denote J M de ≫
        J.map (decCFG M R L)) ≫ J.map (eqToHom (congrArg (labelObj M) (SSA.FiniteSum.ofFn_append R L)))) ≫
        J.map (labelAppendSplit M (List.ofFn R) (List.ofFn L)))
      (J.map (snd (ctxObj M β.toList) (labelObj M (List.ofFn L))))
      (contextualLoop J
        (J.map ((𝟙 _) ⊗ₘ labelObjToFinite M R) ≫ coll ≫ J.map (labelAppendSplit M (List.ofFn R) (List.ofFn L)))) =
      J.map (contextMap M β) ≫ denote J M (encodeDispatchD de db) ≫ J.map (decSum M L) := by
    rw [decCFG_split_map, LambdaSSA.Acyclic.FlatLetCase.Graph.case_map_scrutinee, hleft, hloop,
      case_pre_map, encodeDispatchD_denote, LetIter.Semantics.Categorical.case_postcomp]
    rfl
  exact key ▸ W

end Assembly

section Zero

variable {R : Fin 0 → τ} {e : ITm Empty Φ c} {b : Fin 0 → ITm Empty Φ (c + 1)}

theorem cfgZero_denotes [FreydCategory.CentralUnit J] {entry : LambdaSSA.Region Φ}
    {blocks : Fin 0 → LambdaSSA.Region Φ}
    (he : LambdaSSA.Region.HasType β.toList entry (List.ofFn R ++ List.ofFn L))
    (hb : ∀ i, LambdaSSA.Region.HasType (R i :: β.toList) (blocks i) (List.ofFn R ++ List.ofFn L))
    (de : IDer Φ Γ₀ β e (Silmaril.coprod (sumTy L) (sumTy R)))
    (db : ∀ i, IDer Φ Γ₀ (β.snoc (R i)) (b i) (Silmaril.coprod (sumTy L) (sumTy R)))
    (dE : RegionDenotes J M he ((J.map (contextMap M β) ≫ denote J M de ≫ J.map (decCFG M R L)) ≫
      J.map (eqToHom (congrArg (labelObj M) (SSA.FiniteSum.ofFn_append R L))))) :
    RegionDenotes J M (LambdaSSA.Region.HasType.cfg R he hb)
      (J.map (contextMap M β) ≫ denote J M (encodeDispatchD de db) ≫ J.map (decSum M L)) := by
  have W := LambdaSSA.Semantics.Categorical.RegionDenotes.cfgZero (J := J) (M := M) (R := R) he hb dE
  have init : IsInitial (J.obj (envObj M Γ₀ β ⊗ M.obj (sumTy R))) :=
    (LambdaSSA.Acyclic.FlatLetCase.RegionValidity.tensorInitial _ _ (sumInitial M R)).isInitialObj J _
  let q : M.obj (sumTy R) ⟶ labelObj M (List.ofFn L) :=
    decSum M R ≫ labelMap M (LambdaSSA.Acyclic.FlatLetCase.ren_local R L) ≫
      eqToHom (congrArg (labelObj M) (SSA.FiniteSum.ofFn_append R L))
  have hdec : decCFG M R L ≫ eqToHom (congrArg (labelObj M) (SSA.FiniteSum.ofFn_append R L)) =
      (M.coprodIso _ _).hom ≫ coprod.desc (decSum M L) q := by
    simp only [decCFG, Category.assoc, coprod.desc_comp, q]
    rw [LambdaSSA.Acyclic.FlatLetCase.RegionValidity.labelMap_exit_zero M R L]
    erw [Category.comp_id]
    rfl
  have key : (J.map (contextMap M β) ≫ denote J M de ≫ J.map (decCFG M R L)) ≫
      J.map (eqToHom (congrArg (labelObj M) (SSA.FiniteSum.ofFn_append R L))) =
      J.map (contextMap M β) ≫ denote J M (encodeDispatchD de db) ≫ J.map (decSum M L) := by
    rw [encodeDispatchD_denote, LetIter.Semantics.Categorical.case_postcomp, ← J.map_comp,
      init.hom_ext (contextualLoop J _ ≫ J.map (decSum M L)) (J.map (snd _ _ ≫ q)),
      LetIter.Semantics.Categorical.case_return_map]
    simp only [Category.assoc, ← J.map_comp, hdec]
    rfl
  exact key ▸ W

end Zero

theorem cfg_denotes_any [FreydCategory.CentralUnit J] {blocks : Nat} {R : Fin blocks → τ}
    {e : ITm Empty Φ c} {b : Fin blocks → ITm Empty Φ (c + 1)} {entry : LambdaSSA.Region Φ}
    {bs : Fin blocks → LambdaSSA.Region Φ}
    (he : LambdaSSA.Region.HasType β.toList entry (List.ofFn R ++ List.ofFn L))
    (hb : ∀ i, LambdaSSA.Region.HasType (R i :: β.toList) (bs i) (List.ofFn R ++ List.ofFn L))
    (de : IDer Φ Γ₀ β e (Silmaril.coprod (sumTy L) (sumTy R)))
    (db : ∀ i, IDer Φ Γ₀ (β.snoc (R i)) (b i) (Silmaril.coprod (sumTy L) (sumTy R)))
    (dE : RegionDenotes J M he ((J.map (contextMap M β) ≫ denote J M de ≫ J.map (decCFG M R L)) ≫
      J.map (eqToHom (congrArg (labelObj M) (SSA.FiniteSum.ofFn_append R L)))))
    (dB : ∀ i, RegionDenotes J M (hb i) ((J.map (contextMap M (β.snoc (R i))) ≫ denote J M (db i) ≫
      J.map (decCFG M R L)) ≫ J.map (eqToHom (congrArg (labelObj M) (SSA.FiniteSum.ofFn_append R L)))))
    (central : PremonoidalCategory.IsCentral
      (J.map (LetIter.ProofRelevant.Semantics.Categorical.duplicate (ctxObj M β.toList)) ≫
        (Functor.StrongPremonoidal.tensorIso (J := J) (ctxObj M β.toList) (ctxObj M β.toList)).inv)) :
    RegionDenotes J M (LambdaSSA.Region.HasType.cfg R he hb)
      (J.map (contextMap M β) ≫ denote J M (encodeDispatchD de db) ≫ J.map (decSum M L)) := by
  cases blocks with
  | zero => exact cfgZero_denotes J M he hb de db dE
  | succ n => exact cfg_denotes J M he hb de db dE dB central

end CfgProofs

end Silmaril.Isotope.Morphism.SSAIter
