module

public import Silmaril.SSA.Isotope.Bridge.RegionIter.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.LabelRenaming.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Packing.Categorical.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Dispatcher.Singleton.Thms
public import Silmaril.SSA.Isotope.LetIter.Categorical.Substitution.Thms
public import Silmaril.SSA.Isotope.LetIter.Categorical.Case.Thms
public import Silmaril.SSA.Isotope.LetIter.Categorical.Context.Naturality.Thms
public import Silmaril.SSA.Isotope.LetIter.Categorical.Context.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Positional.Iter.Defs
public import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Graph

/-! # Proofs: value arrows of finite heterogeneous sums -/

public section

universe u v w h k

namespace Silmaril.Isotope.Morphism.SSAIter

open CategoryTheory CategoryTheory.Limits
open SSA.FiniteSum (sumTy append)
open LambdaSSA.Region (packedExitType)
open LambdaSSA.Semantics.Categorical (labelObj labelInject labelMap unpackLabel packLabel)
open LetIter.Semantics.Categorical (TypeModel)
open LambdaSSA (At LCtx)

variable {τ : Type u} [TypeFormers τ]
  {V : Type v} [Category.{h} V] [CartesianMonoidalCategory V] [HasFiniteCoproducts V]
  (M : TypeModel τ V)

namespace SumProofs

theorem coprodIso_eqToHom {A S S' : τ} (e : S = S') :
    (M.coprodIso A S).inv ≫ eqToHom (congrArg (fun X => M.obj (Silmaril.coprod A X)) e) ≫
        (M.coprodIso A S').hom = coprod.map (𝟙 _) (eqToHom (congrArg M.obj e)) := by
  subst e
  simp

theorem labelInject_index {L : LCtx τ} {i j : Nat} (e : i = j) {A : τ} (hi : At L i A) (hj : At L j A) :
    labelInject M i hi = labelInject M j hj := by
  subst e
  rfl

/-- The injection-decoding square, for an arbitrary presentation `K` of the
cons list. -/
theorem injVal_unpack_cons {k : Nat} (L : Fin (k + 1) → τ)
    (ih : ∀ (j : Fin k) (e : sumTy (fun j => L j.succ) = packedExitType (List.ofFn (fun j => L j.succ)))
      (hj : At (List.ofFn (fun j => L j.succ)) j.val (L j.succ)),
      injVal M (fun j => L j.succ) j ≫ eqToHom (congrArg M.obj e) ≫
        unpackLabel M (List.ofFn (fun j => L j.succ)) = labelInject M j.val hj)
    (i : Fin (k + 1)) (e : sumTy L = packedExitType (L 0 :: List.ofFn (fun j => L j.succ)))
    (hi : At (L 0 :: List.ofFn (fun j => L j.succ)) i.val (L i)) :
    injVal M L i ≫ eqToHom (congrArg M.obj e) ≫ unpackLabel M (L 0 :: List.ofFn (fun j => L j.succ)) =
      labelInject M i.val hi := by
  have e' : sumTy (fun j => L j.succ) = packedExitType (List.ofFn (fun j => L j.succ)) := sumTy_eq _
  refine Fin.cases ?_ (fun j => ?_) i hi
  · intro hi
    show (coprod.inl ≫ (M.coprodIso (L 0) (sumTy (fun j => L j.succ))).inv) ≫
      eqToHom (congrArg (fun X => M.obj (Silmaril.coprod (L 0) X)) e') ≫
        (M.coprodIso (L 0) (packedExitType (List.ofFn (fun j => L j.succ)))).hom ≫
          coprod.desc (labelInject M 0 rfl) (unpackLabel M (List.ofFn (fun j => L j.succ)) ≫
            labelMap M (SSA.Ren.wk (List.ofFn (fun j => L j.succ)) (L 0))) = _
    rw [Category.assoc, reassoc_of% (coprodIso_eqToHom M (A := L 0) e')]
    simp
  · intro hi
    show (injVal M (fun j => L j.succ) j ≫ coprod.inr ≫ (M.coprodIso (L 0) (sumTy (fun j => L j.succ))).inv) ≫
      eqToHom (congrArg (fun X => M.obj (Silmaril.coprod (L 0) X)) e') ≫
        (M.coprodIso (L 0) (packedExitType (List.ofFn (fun j => L j.succ)))).hom ≫
          coprod.desc (labelInject M 0 rfl) (unpackLabel M (List.ofFn (fun j => L j.succ)) ≫
            labelMap M (SSA.Ren.wk (List.ofFn (fun j => L j.succ)) (L 0))) = _
    rw [Category.assoc, Category.assoc, reassoc_of% (coprodIso_eqToHom M (A := L 0) e')]
    simp only [coprod.inr_map_assoc, coprod.inr_desc]
    rw [reassoc_of% (ih j e' (SSA.FiniteSum.at_ofFn _ j)),
      LambdaSSA.Semantics.Categorical.labelInject_labelMap]
    exact labelInject_index M rfl _ _

theorem injVal_decSum : {k : Nat} → (L : Fin k → τ) → (i : Fin k) →
    injVal M L i ≫ decSum M L = labelInject M i.val (SSA.FiniteSum.at_ofFn L i)
  | 0, _, i => i.elim0
  | k + 1, L, i => by
      have key : ∀ (K : List τ) (hK : L 0 :: List.ofFn (fun j => L j.succ) = K)
          (e : sumTy L = packedExitType K) (hi : At K i.val (L i)),
          injVal M L i ≫ eqToHom (congrArg M.obj e) ≫ unpackLabel M K = labelInject M i.val hi := by
        intro K hK
        subst hK
        intro e hi
        exact injVal_unpack_cons M L (fun j e hj => by
          have := injVal_decSum (fun j => L j.succ) j
          simp only [decSum] at this
          rw [this]) i e hi
      exact key _ (List.ofFn_succ (f := L)).symm (sumTy_eq L) _

theorem decSum_encSum {k : Nat} (L : Fin k → τ) : decSum M L ≫ encSum M L = 𝟙 _ := by
  simp only [decSum, encSum, Category.assoc]
  rw [reassoc_of% (LambdaSSA.Semantics.Categorical.unpackLabel_packLabel M (List.ofFn L))]
  simp

theorem encSum_decSum {k : Nat} (L : Fin k → τ) : encSum M L ≫ decSum M L = 𝟙 _ := by
  simp [decSum, encSum, LambdaSSA.Semantics.Categorical.packLabel_unpackLabel]

theorem labelInject_encSum {k : Nat} (L : Fin k → τ) (i : Fin k) :
    labelInject M i.val (SSA.FiniteSum.at_ofFn L i) ≫ encSum M L = injVal M L i := by
  rw [← injVal_decSum, Category.assoc, decSum_encSum, Category.comp_id]

end SumProofs

section Denote

open scoped MonoidalCategory
open CartesianMonoidalCategory (fst snd lift)
open LetIter.Semantics.Categorical (InstructionModel denote envObj envSnocIso boundVar dropSlot case_pre_map)
open LetIter.ProofRelevant.Semantics.Categorical (caseWithContext extend)
open LetIter.LocallyNameless renaming Tm → ITm, Derivation → IDer

variable {Φ : Type u} [HasTy Φ τ]

local notation "Γ₀" => (Ctx.nil : Ctx Empty τ)

/-- Data-valued typing of the syntactic injection. -/
@[expose] def injectD {m : Nat} {β : BoundCtx τ m} {a : ITm Empty Φ m} :
    {k : Nat} → (L : Fin k → τ) → (i : Fin k) → IDer Φ Γ₀ β a (L i) →
      IDer Φ Γ₀ β (inject i a) (sumTy L)
  | _ + 1, L, i, d => Fin.cases
      (motive := fun i => IDer Φ Γ₀ β a (L i) → IDer Φ Γ₀ β (inject i a) (sumTy L))
      (fun d => .inl d) (fun j d => .inr (injectD (fun j => L j.succ) j d)) i d

/-- Data-valued typing of finite dispatch. -/
@[expose] def dispatchD {B : τ} : {k m : Nat} → (A : Fin k → τ) → {β : BoundCtx τ m} → {a : ITm Empty Φ m} →
    {bs : Fin k → ITm Empty Φ (m + 1)} → IDer Φ Γ₀ β a (sumTy A) →
    (∀ i, IDer Φ Γ₀ (β.snoc (A i)) (bs i) B) → IDer Φ Γ₀ β (dispatch a bs) B
  | 0, _, _, _, _, _, da, _ => .abort da
  | _ + 1, _, A, β, _, _, da, hbs => .case da (hbs 0)
      (dispatchD (fun i => A i.succ) LambdaSSA.Acyclic.Positional.Iter.bvD
        (fun i => (hbs i.succ).rename
          (LetIter.LocallyNameless.TypedRenaming.underBinder β (sumTy (fun i => A i.succ)) (A i.succ))))

variable {C : Type w} [Category.{k} C] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [Iteration C] [ElgotCategory C] (J : V ⥤ C) [StrongElgotFreydCategory J] [InstructionModel J M Φ]

/-- The case tree of a finite sum, reading a shared environment `E`. -/
@[expose] noncomputable def dispF {E T : V} : {k : Nat} → (A : Fin k → τ) →
    ((i : Fin k) → (J.obj (E ⊗ M.obj (A i)) ⟶ J.obj T)) → (J.obj (E ⊗ M.obj (sumTy A)) ⟶ J.obj T)
  | 0, A, _ => J.map (snd _ _ ≫ (sumInitial M A).to T)
  | _ + 1, A, cs => caseWithContext J (J.map (snd _ _ ≫ (sumIso M A).hom))
      (J.map (fst _ _ ▷ M.obj (A 0)) ≫ cs 0)
      (J.map (fst _ _ ▷ M.obj (sumTy (fun i => A i.succ))) ≫ dispF (fun i => A i.succ) (fun i => cs i.succ))

theorem denote_injectD {m : Nat} {β : BoundCtx τ m} {a : ITm Empty Φ m} :
    {k : Nat} → (L : Fin k → τ) → (i : Fin k) → (d : IDer Φ Γ₀ β a (L i)) →
      denote J M (injectD L i d) = denote J M d ≫ J.map (injVal M L i)
  | 0, _, i, _ => i.elim0
  | _ + 1, L, i, d => by
      revert d
      refine Fin.cases (fun d => ?_) (fun j d => ?_) i
      · rfl
      · change denote J M (injectD (fun j => L j.succ) j d) ≫ J.map (coprod.inr ≫ (M.coprodIso _ _).inv) = _
        rw [denote_injectD (fun j => L j.succ) j d, Category.assoc, ← J.map_comp]
        rfl

omit [InstructionModel J M Φ] in
theorem dispF_pre_map {D E T : V} (g : D ⟶ E) : {k : Nat} → (A : Fin k → τ) →
    (cs : (i : Fin k) → (J.obj (E ⊗ M.obj (A i)) ⟶ J.obj T)) →
    J.map (g ▷ M.obj (sumTy A)) ≫ dispF M J A cs = dispF M J A (fun i => J.map (g ▷ M.obj (A i)) ≫ cs i)
  | 0, _, _ => by
      simp only [dispF, ← J.map_comp]
      rw [← Category.assoc, CartesianMonoidalCategory.whiskerRight_snd]
  | _ + 1, A, cs => by
      simp only [dispF]
      rw [← dispF_pre_map g (fun i => A i.succ) (fun i => cs i.succ)]
      refine (case_pre_map J _ _ _ _).symm.trans ?_
      congr 1
      · rw [← J.map_comp, ← Category.assoc, CartesianMonoidalCategory.whiskerRight_snd]
      · rw [← J.map_comp_assoc, ← J.map_comp_assoc, ← MonoidalCategory.comp_whiskerRight,
          ← MonoidalCategory.comp_whiskerRight, CartesianMonoidalCategory.whiskerRight_fst]
      · rw [← J.map_comp_assoc, ← J.map_comp_assoc, ← MonoidalCategory.comp_whiskerRight,
          CartesianMonoidalCategory.whiskerRight_fst, MonoidalCategory.comp_whiskerRight, J.map_comp_assoc]

omit [Iteration C] [ElgotCategory C] [StrongElgotFreydCategory J] [InstructionModel J M Φ] in
/-- Retaining the context and then discarding it recovers the computation. -/
theorem extend_snd [DistributiveFreydCategory J] [FreydCategory.CentralUnit J] {R A : V}
    (f : J.obj R ⟶ J.obj A) : extend J f ≫ J.map (snd R A) = f := by
  simp only [extend, CategoryTheory.PremonoidalCategory.leftTensor,
    CategoryTheory.PremonoidalCategory.id_whiskerRight, Category.id_comp, Category.assoc]
  rw [FreydCategory.whiskerLeft_snd J, ← J.map_comp_assoc]
  simp [LetIter.ProofRelevant.Semantics.Categorical.duplicate]

theorem denote_dispatchD [FreydCategory.CentralUnit J] {B : τ} : {k m : Nat} → (A : Fin k → τ) →
    {β : BoundCtx τ m} → {a : ITm Empty Φ m} → {bs : Fin k → ITm Empty Φ (m + 1)} →
    (da : IDer Φ Γ₀ β a (sumTy A)) → (hbs : ∀ i, IDer Φ Γ₀ (β.snoc (A i)) (bs i) B) →
    denote J M (dispatchD A da hbs) =
      extend J (denote J M da) ≫ dispF M J A (fun i => J.map (envSnocIso M Γ₀ β (A i)).hom ≫ denote J M (hbs i))
  | 0, _, A, β, _, _, da, _ => by
      change denote J M da ≫ J.map (M.emptyIsInitial.to (M.obj B)) = _
      simp only [dispF]
      rw [J.map_comp, ← Category.assoc, extend_snd]
      rfl
  | k + 1, m, A, β, a, bs, da, hbs => by
      have ih := denote_dispatchD (fun i => A i.succ) (β := β.snoc (sumTy (fun i => A i.succ)))
        (LambdaSSA.Acyclic.Positional.Iter.bvD (Φ := Φ) (Γ := Γ₀)) (fun i => (hbs i.succ).rename
          (LetIter.LocallyNameless.TypedRenaming.underBinder β (sumTy (fun i => A i.succ)) (A i.succ)))
      have hr : J.map (envSnocIso M Γ₀ β (sumTy (fun i => A i.succ))).hom ≫
          denote J M (dispatchD (fun i => A i.succ) LambdaSSA.Acyclic.Positional.Iter.bvD (fun i => (hbs i.succ).rename
            (LetIter.LocallyNameless.TypedRenaming.underBinder β (sumTy (fun i => A i.succ)) (A i.succ)))) =
          dispF M J (fun i => A i.succ)
            (fun i => J.map (envSnocIso M Γ₀ β (A i.succ)).hom ≫ denote J M (hbs i.succ)) := by
        rw [ih]
        simp only [LetIter.Semantics.Categorical.denote_underBinder]
        rw [← dispF_pre_map M J (dropSlot M β (sumTy (fun i => A i.succ)))]
        show J.map (envSnocIso M Γ₀ β (sumTy (fun i => A i.succ))).hom ≫
          extend J (J.map (boundVar (Γ := Γ₀) (β := β.snoc (sumTy (fun i => A i.succ))) M 0 :
            _ ⟶ M.obj (sumTy (fun i => A i.succ)))) ≫
            J.map (dropSlot M β (sumTy (fun i => A i.succ)) ▷ M.obj (sumTy (fun i => A i.succ))) ≫ _ = _
        rw [LetIter.Semantics.Categorical.extend_map]
        have hid := LambdaSSA.Acyclic.FlatLetCase.Graph.lift_cancel
          (envSnocIso M Γ₀ β (sumTy (fun i => A i.succ))).hom (dropSlot M β (sumTy (fun i => A i.succ)))
          (boundVar (Γ := Γ₀) (β := β.snoc (sumTy (fun i => A i.succ))) M 0 :
            _ ⟶ M.obj (sumTy (fun i => A i.succ)))
          (LambdaSSA.Acyclic.FlatLetCase.Graph.envSnoc_dropSlot M β _)
          (LambdaSSA.Acyclic.FlatLetCase.Graph.envSnoc_boundVar M β _)
        refine Eq.trans ?_ ((congrArg (· ≫ _) ((congrArg J.map hid).trans (J.map_id _))).trans
          (Category.id_comp _))
        simp only [J.map_comp, Category.assoc]
        rfl
      change caseWithContext J (denote J M da ≫ J.map (sumIso M A).hom)
        (J.map (envSnocIso M Γ₀ β (A 0)).hom ≫ denote J M (hbs 0))
        (J.map (envSnocIso M Γ₀ β (sumTy (fun i => A i.succ))).hom ≫
          denote J M (dispatchD (fun i => A i.succ) LambdaSSA.Acyclic.Positional.Iter.bvD (fun i => (hbs i.succ).rename
            (LetIter.LocallyNameless.TypedRenaming.underBinder β (sumTy (fun i => A i.succ)) (A i.succ))))) = _
      rw [hr, LetIter.Semantics.Categorical.case_bind_value]
      rfl

/-- Pairing with the newest slot and then forgetting that slot is the identity. -/
theorem envSnoc_extend_drop {m : Nat} (β : BoundCtx τ m) (S : τ) :
    J.map (envSnocIso M Γ₀ β S).hom ≫
        extend J (denote J M (LambdaSSA.Acyclic.Positional.Iter.bvD (Φ := Φ) (Γ := Γ₀) (β := β) (A := S))) ≫
        J.map (dropSlot M β S ▷ M.obj S) = 𝟙 _ := by
  show J.map (envSnocIso M Γ₀ β S).hom ≫
    extend J (J.map (boundVar (Γ := Γ₀) (β := β.snoc S) M 0 : _ ⟶ M.obj S)) ≫
      J.map (dropSlot M β S ▷ M.obj S) = _
  rw [LetIter.Semantics.Categorical.extend_map]
  have hid := LambdaSSA.Acyclic.FlatLetCase.Graph.lift_cancel
    (envSnocIso M Γ₀ β S).hom (dropSlot M β S) (boundVar (Γ := Γ₀) (β := β.snoc S) M 0 : _ ⟶ M.obj S)
    (LambdaSSA.Acyclic.FlatLetCase.Graph.envSnoc_dropSlot M β _)
    (LambdaSSA.Acyclic.FlatLetCase.Graph.envSnoc_boundVar M β _)
  refine Eq.trans ?_ ((congrArg J.map hid).trans (J.map_id _))
  simp only [J.map_comp]
  rfl

omit [InstructionModel J M Φ] in
/-- A case tree restricted along a summand injection is that summand's arm. -/
theorem dispF_inject {E T : V} : {k : Nat} → (A : Fin k → τ) → (i : Fin k) →
    (cs : (i : Fin k) → (J.obj (E ⊗ M.obj (A i)) ⟶ J.obj T)) →
    J.map (E ◁ injVal M A i) ≫ dispF M J A cs = cs i
  | 0, _, i, _ => i.elim0
  | k + 1, A, i, cs => by
      revert cs
      refine Fin.cases (fun cs => ?_) (fun j cs => ?_) i
      · simp only [dispF, injVal, Fin.cases_zero]
        refine (case_pre_map J _ _ _ _).symm.trans ?_
        have hsc : J.map (E ◁ (coprod.inl ≫ (sumIso M A).inv)) ≫ J.map (snd E (M.obj (sumTy A)) ≫ (sumIso M A).hom) =
            J.map (snd _ _) ≫ J.map coprod.inl := by
          rw [← J.map_comp, ← J.map_comp]
          congr 1
          simp only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd_assoc, Iso.inv_hom_id,
            Category.comp_id]
        rw [hsc, LetIter.Semantics.Categorical.case_inl_context]
        change extend J (J.map _) ≫ _ = _
        rw [LetIter.Semantics.Categorical.extend_map, ← J.map_comp_assoc, ← J.map_comp_assoc]
        conv_rhs => rw [← Category.id_comp (cs 0), ← J.map_id]
        congr 2
        ext <;> simp
      · simp only [dispF, injVal, Fin.cases_succ]
        refine (case_pre_map J _ _ _ _).symm.trans ?_
        have hsc : J.map (E ◁ (injVal M (fun i => A i.succ) j ≫ coprod.inr ≫ (sumIso M A).inv)) ≫
            J.map (snd E (M.obj (sumTy A)) ≫ (sumIso M A).hom) =
            J.map (snd _ _ ≫ injVal M (fun i => A i.succ) j) ≫ J.map coprod.inr := by
          rw [← J.map_comp, ← J.map_comp]
          congr 1
          simp only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd_assoc, Iso.inv_hom_id,
            Category.comp_id]
        rw [hsc, LambdaSSA.Semantics.Categorical.SingletonDispatcher.caseWithContext_inr,
          LetIter.Semantics.Categorical.extend_map, ← J.map_comp_assoc, ← J.map_comp_assoc]
        have e : (lift (𝟙 (E ⊗ M.obj (A j.succ))) (snd E (M.obj (A j.succ)) ≫ injVal M (fun i => A i.succ) j) ≫
            ((E ◁ (injVal M (fun i => A i.succ) j ≫ coprod.inr ≫ (sumIso M A).inv)) ▷
              M.obj (sumTy (fun i => A i.succ)))) ≫
              (fst E (M.obj (sumTy A)) ▷ M.obj (sumTy (fun i => A i.succ))) =
            E ◁ injVal M (fun i => A i.succ) j := by
          ext <;> simp
        rw [e]
        exact dispF_inject (fun i => A i.succ) j (fun i => cs i.succ)

omit [InstructionModel J M Φ] in
/-- A case tree whose arms only return their injected payload is a value map. -/
theorem dispF_return [FreydCategory.CentralUnit J] {E Y : V} : {k : Nat} → (A : Fin k → τ) →
    (g : M.obj (sumTy A) ⟶ Y) →
    dispF M J (E := E) A (fun i => J.map (snd _ _ ≫ injVal M A i ≫ g)) = J.map (snd _ _ ≫ g)
  | 0, A, g => by
      simp only [dispF]
      congr 2
      exact (sumInitial M A).hom_ext _ _
  | k + 1, A, g => by
      have h0 : J.map (fst E (M.obj (sumTy A)) ▷ M.obj (A 0)) ≫ J.map (snd _ _ ≫ injVal M A 0 ≫ g) =
          J.map (snd _ _ ≫ (coprod.inl ≫ (sumIso M A).inv ≫ g)) := by
        rw [← J.map_comp, ← Category.assoc, CartesianMonoidalCategory.whiskerRight_snd]
        simp only [injVal, Fin.cases_zero, Category.assoc]
      have hfun : (fun i : Fin k => J.map (snd E (M.obj (A i.succ)) ≫ injVal M A i.succ ≫ g)) =
          (fun i : Fin k => J.map (snd E (M.obj (A i.succ)) ≫
            injVal M (fun i => A i.succ) i ≫ (coprod.inr ≫ (sumIso M A).inv ≫ g))) := by
        funext i
        simp only [injVal, Fin.cases_succ, Category.assoc]
      have h1 : J.map (fst E (M.obj (sumTy A)) ▷ M.obj (sumTy (fun i => A i.succ))) ≫
          dispF M J (fun i => A i.succ) (fun i => J.map (snd _ _ ≫ injVal M A i.succ ≫ g)) =
          J.map (snd _ _ ≫ (coprod.inr ≫ (sumIso M A).inv ≫ g)) := by
        rw [hfun, dispF_return (fun i => A i.succ) (coprod.inr ≫ (sumIso M A).inv ≫ g), ← J.map_comp,
          ← Category.assoc, CartesianMonoidalCategory.whiskerRight_snd]
      change caseWithContext J (J.map (snd _ _ ≫ (sumIso M A).hom))
        (J.map (fst E (M.obj (sumTy A)) ▷ M.obj (A 0)) ≫ J.map (snd _ _ ≫ injVal M A 0 ≫ g))
        (J.map (fst E (M.obj (sumTy A)) ▷ M.obj (sumTy (fun i => A i.succ))) ≫
          dispF M J (fun i => A i.succ) (fun i => J.map (snd _ _ ≫ injVal M A i.succ ≫ g))) = _
      rw [h0, h1, LetIter.Semantics.Categorical.case_return_map, ← J.map_comp, Category.assoc]
      congr 2
      rw [← Category.assoc (coprod.inl) , ← Category.assoc (coprod.inr), ← coprod.desc_comp]
      have hd : coprod.desc (coprod.inl ≫ (sumIso M A).inv) (coprod.inr ≫ (sumIso M A).inv) = (sumIso M A).inv := by
        apply coprod.hom_ext <;> simp
      rw [hd, Iso.hom_inv_id_assoc]

end Denote

end Silmaril.Isotope.Morphism.SSAIter
