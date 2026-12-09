module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Graph.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Thms
public import Silmaril.SSA.Isotope.LetIter.Categorical.Substitution.Thms
public import Silmaril.SSA.Isotope.LetIter.Categorical.Case.Thms
public import Silmaril.SSA.Isotope.LetIter.Categorical.Context.Naturality.Thms
public import Silmaril.SSA.Isotope.LetIter.Categorical.Context.Iteration.Thms
public import Silmaril.SSA.Isotope.LetIter.Categorical.Context.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Dispatcher.Singleton.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Labels.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.LabelRenaming.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Packing.Categorical.Thms

/-! # Proofs: a cyclic flat graph as one LetIter loop -/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory
open CartesianMonoidalCategory (fst snd lift)
open SSA.FiniteSum (append)
open LambdaSSA.Region (packedExitType)
open LambdaSSA.Semantics.Categorical (packedLabelInject)
open LetIter.Semantics.Categorical (TypeModel InstructionModel denote envObj envSnocIso boundVar dropSlot
  case_pre_map case_inl_context extend_map)
open LetIter.ProofRelevant.Semantics.Categorical (caseWithContext)
open LetIter.LocallyNameless renaming Tm → ITm, Derivation → IDer
open Positional.Iter (bvD castCtxD)

universe u v w h k

variable {τ Φ : Type u} [TypeFormers τ] [HasTy Φ τ]
  {V : Type v} {C : Type w} [Category.{h} V] [Category.{k} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [Iteration C] [ElgotCategory C] (J : V ⥤ C) [StrongElgotFreydCategory J]
  (M : TypeModel τ V) [InstructionModel J M Φ]

local notation "Γ₀" => (Ctx.nil : Ctx Empty τ)

namespace Graph

/-- Forget the extra slots of an extended context. -/
noncomputable def dropAll {c : Nat} (β : BoundCtx τ c) :
    (xs : List τ) → envObj M Γ₀ (extendCtx β xs) ⟶ envObj M Γ₀ β
  | [] => 𝟙 _
  | x :: xs => dropSlot M (extendCtx β xs) x ≫ dropAll β xs

omit [SymmetricCategory V] [DistributiveTensor V] [HasTy Φ τ] in
theorem envSnoc_dropSlot {n : Nat} (β : BoundCtx τ n) (A : τ) :
    (envSnocIso M Γ₀ β A).hom ≫ dropSlot M β A = fst _ _ := by
  simp [dropSlot]

omit [SymmetricCategory V] [DistributiveTensor V] [HasTy Φ τ] in
theorem envSnoc_boundVar {n : Nat} (β : BoundCtx τ n) (X : τ) :
    (envSnocIso M Γ₀ β X).hom ≫ boundVar (Γ := Γ₀) (β := β.snoc X) M 0 = snd (envObj M Γ₀ β) (M.obj X) := by
  change (envSnocIso M Γ₀ β X).hom ≫
    snd (LetIter.Semantics.Categorical.ctxObj M Γ₀) (LetIter.Semantics.Categorical.boundObj M β ⊗ M.obj X) ≫
      snd _ _ = _
  exact CartesianMonoidalCategory.associator_hom_snd_snd _ _ _

theorem underIterD_denote {c : Nat} {β : BoundCtx τ c} {R T : τ} {t : ITm Empty Φ (c + 1)}
    (d : IDer Φ Γ₀ (β.snoc R) t T) :
    ∀ xs : List τ,
      J.map (envSnocIso M Γ₀ (extendCtx β xs) R).hom ≫ denote J M (underIterD d xs) =
        J.map (dropAll M β xs ▷ M.obj R) ≫ J.map (envSnocIso M Γ₀ β R).hom ≫ denote J M d
  | [] => by
      change J.map (envSnocIso M Γ₀ β R).hom ≫ denote J M d =
        J.map (𝟙 (envObj M Γ₀ β) ▷ M.obj R) ≫ J.map (envSnocIso M Γ₀ β R).hom ≫ denote J M d
      simp
  | x :: xs => by
      change J.map (envSnocIso M Γ₀ ((extendCtx β xs).snoc x) R).hom ≫
        denote J M ((underIterD d xs).rename
          (LetIter.LocallyNameless.TypedRenaming.underBinder (extendCtx β xs) x R)) = _
      rw [LetIter.Semantics.Categorical.denote_underBinder, underIterD_denote d xs, ← J.map_comp_assoc,
        ← MonoidalCategory.comp_whiskerRight]
      rfl

/-- The arrow of a case tree on a packed sum, reading a shared environment `E`. -/
noncomputable def dispArrow {E T : V} :
    (Ls : List τ) → ((i : Nat) → (h : i < Ls.length) → (J.obj (E ⊗ M.obj Ls[i]) ⟶ J.obj T)) →
      (J.obj (E ⊗ M.obj (packedExitType Ls)) ⟶ J.obj T)
  | [], _ => J.map (snd _ _ ≫ M.emptyIsInitial.to T)
  | B :: Ls, c => caseWithContext J (J.map (snd _ _ ≫ (M.coprodIso B (packedExitType Ls)).hom))
      (J.map (fst _ _ ▷ M.obj B) ≫ c 0 (by simp))
      (J.map (fst _ _ ▷ M.obj (packedExitType Ls)) ≫ dispArrow Ls (fun i h => c (i + 1) (by simpa using h)))

theorem dispatchGD_denote {c : Nat} {β : BoundCtx τ c} {T : τ} :
    ∀ (Ls : List τ) (code : (i : Nat) → i < Ls.length → (k : Nat) → ITm Empty Φ (c + k + 1))
      (hc : ∀ (i : Nat) (h : i < Ls.length) (xs : List τ),
        IDer Φ Γ₀ ((extendCtx β xs).snoc Ls[i]) (code i h xs.length) T)
      (cs : (i : Nat) → (h : i < Ls.length) → (J.obj (envObj M Γ₀ β ⊗ M.obj Ls[i]) ⟶ J.obj (M.obj T)))
      (_ : ∀ (i : Nat) (h : i < Ls.length) (xs : List τ),
        J.map (envSnocIso M Γ₀ (extendCtx β xs) Ls[i]).hom ≫ denote J M (hc i h xs) =
          J.map (dropAll M β xs ▷ M.obj Ls[i]) ≫ cs i h)
      (xs : List τ),
      J.map (envSnocIso M Γ₀ (extendCtx β xs) (packedExitType Ls)).hom ≫
          denote J M (dispatchGD Ls code hc xs) =
        J.map (dropAll M β xs ▷ M.obj (packedExitType Ls)) ≫ dispArrow J M Ls cs
  | [], _, _, _, _, xs => by
      change J.map _ ≫ (J.map (boundVar M 0) ≫ J.map _) = _
      rw [← Category.assoc, ← J.map_comp, envSnoc_boundVar, dispArrow]
      have e : snd (envObj M Γ₀ (extendCtx β xs)) (M.obj Silmaril.empty) ≫ M.emptyIsInitial.to _ =
          (dropAll M β xs ▷ M.obj Silmaril.empty) ≫ snd _ _ ≫ M.emptyIsInitial.to (M.obj T) := by
        rw [← Category.assoc, CartesianMonoidalCategory.whiskerRight_snd]
      exact (J.map_comp _ _).symm.trans ((congrArg J.map e).trans (J.map_comp _ _))
  | B :: Ls, code, hc, cs, hden, xs => by
      have ihr := dispatchGD_denote Ls (fun i h => code (i + 1) (by simpa using h))
        (fun i h xs' => hc (i + 1) (by simpa using h) xs') (fun i h => cs (i + 1) (by simpa using h))
        (fun i h xs' => hden (i + 1) (by simpa using h) xs') (packedExitType (B :: Ls) :: xs)
      have hl : J.map (envSnocIso M Γ₀ ((extendCtx β xs).snoc (packedExitType (B :: Ls))) B).hom ≫
          denote J M (hc 0 (by simp) (packedExitType (B :: Ls) :: xs)) =
          J.map (dropAll M β (packedExitType (B :: Ls) :: xs) ▷ M.obj B) ≫ cs 0 (by simp) :=
        hden 0 (by simp) (packedExitType (B :: Ls) :: xs)
      have hr : J.map (envSnocIso M Γ₀ ((extendCtx β xs).snoc (packedExitType (B :: Ls)))
            (packedExitType Ls)).hom ≫
          denote J M (dispatchGD Ls (fun i h => code (i + 1) (by simpa using h))
            (fun i h xs' => hc (i + 1) (by simpa using h) xs') (packedExitType (B :: Ls) :: xs)) =
          J.map (dropAll M β (packedExitType (B :: Ls) :: xs) ▷ M.obj (packedExitType Ls)) ≫
            dispArrow J M Ls (fun i h => cs (i + 1) (by simpa using h)) := ihr
      have hs : (envSnocIso M Γ₀ (extendCtx β xs) (Silmaril.coprod B (packedExitType Ls))).hom ≫
          boundVar (Γ := Γ₀) (β := (extendCtx β xs).snoc (Silmaril.coprod B (packedExitType Ls))) M 0 =
          (dropAll M β xs ▷ M.obj (Silmaril.coprod B (packedExitType Ls))) ≫ snd _ _ :=
        (envSnoc_boundVar M _ _).trans (CartesianMonoidalCategory.whiskerRight_snd _ _).symm
      have hd : (envSnocIso M Γ₀ (extendCtx β xs) (Silmaril.coprod B (packedExitType Ls))).hom ≫
          dropSlot M (extendCtx β xs) (Silmaril.coprod B (packedExitType Ls)) ≫ dropAll M β xs =
          (dropAll M β xs ▷ M.obj (Silmaril.coprod B (packedExitType Ls))) ≫ fst _ _ := by
        rw [← Category.assoc, envSnoc_dropSlot, CartesianMonoidalCategory.whiskerRight_fst]
      have hd' : (envSnocIso M Γ₀ (extendCtx β xs) (packedExitType (B :: Ls))).hom ≫
          dropAll M β (packedExitType (B :: Ls) :: xs) =
          (dropAll M β xs ▷ M.obj (packedExitType (B :: Ls))) ≫ fst _ _ := hd
      refine (congrArg (J.map _ ≫ ·) (congrArg₂ (caseWithContext J _) hl hr)).trans ?_
      refine (case_pre_map J _ _ _ _).symm.trans ?_
      refine Eq.trans ?_ (case_pre_map J _ _ _ _)
      congr 1
      · exact (J.map_comp_assoc _ _ _).symm.trans ((congrArg (J.map · ≫ _) hs).trans
          ((J.map_comp_assoc _ _ _).trans (congrArg _ (J.map_comp _ _).symm)))
      · exact ((J.map_comp_assoc _ _ _).symm.trans (congrArg (fun x => J.map x ≫ cs 0 (by simp))
          ((MonoidalCategory.comp_whiskerRight _ _ _).symm.trans ((congrArg (· ▷ M.obj B) hd').trans
            (MonoidalCategory.comp_whiskerRight _ _ _))))).trans (J.map_comp_assoc _ _ _)
      · exact ((J.map_comp_assoc _ _ _).symm.trans
          (congrArg (fun x => J.map x ≫ dispArrow J M Ls (fun i h => cs (i + 1) (by simpa using h)))
          ((MonoidalCategory.comp_whiskerRight _ _ _).symm.trans
            ((congrArg (· ▷ M.obj (packedExitType Ls)) hd').trans
              (MonoidalCategory.comp_whiskerRight _ _ _))))).trans (J.map_comp_assoc _ _ _)

omit [TypeFormers τ] [HasTy Φ τ] in
theorem at_eq {Ls : List τ} {i : Nat} {A : τ} (hi : At Ls i A) (h : i < Ls.length) : A = Ls[i] := by
  simp only [At, List.getElem?_eq_getElem h, Option.some.injEq] at hi
  exact hi.symm

omit [HasTy Φ τ] in
theorem dispArrow_inject {E T : V} :
    ∀ (Ls : List τ) (i : Nat) (h : i < Ls.length) {A : τ} (hi : At Ls i A)
      (cs : (i : Nat) → (h : i < Ls.length) → (J.obj (E ⊗ M.obj Ls[i]) ⟶ J.obj T)),
      J.map (E ◁ packedLabelInject M i hi) ≫ dispArrow J M Ls cs =
        J.map (E ◁ eqToHom (congrArg M.obj (at_eq hi h))) ≫ cs i h
  | [], _, h, _, _, _ => absurd h (by simp)
  | B :: Ls, 0, h, A, hi, cs => by
      obtain rfl : B = A := Option.some.inj hi
      refine (case_pre_map J _ _ _ _).symm.trans ?_
      have hsc : J.map (E ◁ packedLabelInject M 0 hi) ≫ J.map (snd E (M.obj (packedExitType (B :: Ls))) ≫
            (M.coprodIso B (packedExitType Ls)).hom) =
          J.map (snd _ _ ≫ eqToHom (congrArg M.obj (Option.some.inj hi).symm)) ≫ J.map coprod.inl := by
        rw [← J.map_comp, ← J.map_comp]
        congr 1
        show E ◁ (eqToHom _ ≫ coprod.inl ≫ (M.coprodIso B (packedExitType Ls)).inv) ≫
          snd E (M.obj (Silmaril.coprod B (packedExitType Ls))) ≫ (M.coprodIso B (packedExitType Ls)).hom = _
        simp only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd_assoc,
          Iso.inv_hom_id, Category.comp_id]
      rw [hsc, case_inl_context]
      change LetIter.ProofRelevant.Semantics.Categorical.extend J (J.map _) ≫ _ = _
      rw [extend_map, ← J.map_comp_assoc, ← J.map_comp_assoc]
      congr 1
      congr 1
      ext <;> simp
  | B :: Ls, i + 1, h, A, hi, cs => by
      refine (case_pre_map J _ _ _ _).symm.trans ?_
      have hsc : J.map (E ◁ packedLabelInject M (i + 1) hi) ≫ J.map (snd E (M.obj (packedExitType (B :: Ls))) ≫
            (M.coprodIso B (packedExitType Ls)).hom) =
          J.map (snd _ _ ≫ packedLabelInject M i hi) ≫ J.map coprod.inr := by
        rw [← J.map_comp, ← J.map_comp]
        congr 1
        show E ◁ (packedLabelInject M i hi ≫ coprod.inr ≫ (M.coprodIso B (packedExitType Ls)).inv) ≫
          snd E (M.obj (Silmaril.coprod B (packedExitType Ls))) ≫ (M.coprodIso B (packedExitType Ls)).hom = _
        simp only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd_assoc,
          Iso.inv_hom_id, Category.comp_id]
      rw [hsc, LambdaSSA.Semantics.Categorical.SingletonDispatcher.caseWithContext_inr, extend_map,
        ← J.map_comp_assoc, ← J.map_comp_assoc]
      have e : (lift (𝟙 (E ⊗ M.obj A)) (snd E (M.obj A) ≫ packedLabelInject M i hi) ≫
          ((E ◁ packedLabelInject M (i + 1) hi) ▷ M.obj (packedExitType Ls))) ≫
            (fst E (M.obj (packedExitType (B :: Ls))) ▷ M.obj (packedExitType Ls)) =
          E ◁ packedLabelInject M i hi := by
        ext <;> simp
      rw [e]
      exact dispArrow_inject Ls i (by simpa using h) hi (fun i h => cs (i + 1) (by simpa using h))

omit [Iteration C] [ElgotCategory C] [StrongElgotFreydCategory J] [InstructionModel J M Φ]
  [TypeFormers τ] [HasTy Φ τ] in
/-- A value map applied to a case scrutinee moves into both branches. -/
theorem case_map_scrutinee [DistributiveFreydCategory J] {R A B A' B' X : V}
    (f : J.obj R ⟶ J.obj (A ⨿ B)) (a : A ⟶ A') (b : B ⟶ B')
    (l : J.obj (R ⊗ A') ⟶ J.obj X) (r : J.obj (R ⊗ B') ⟶ J.obj X) :
    caseWithContext J (f ≫ J.map (coprod.map a b)) l r =
      caseWithContext J f (J.map (R ◁ a) ≫ l) (J.map (R ◁ b) ≫ r) := by
  unfold caseWithContext LetIter.ProofRelevant.Semantics.Categorical.bind
  rw [LetIter.Semantics.Categorical.extend_postmap, Category.assoc]
  congr 1
  have hv : (R ◁ coprod.map a b) ≫ (DistributiveTensor.leftIso R A' B').inv =
      (DistributiveTensor.leftIso R A B).inv ≫ coprod.map (R ◁ a) (R ◁ b) := by
    have hhom : coprod.map (R ◁ a) (R ◁ b) ≫ DistributiveTensor.leftHom R A' B' =
        DistributiveTensor.leftHom R A B ≫ (R ◁ coprod.map a b) := by
      apply coprod.hom_ext
      · rw [coprod.inl_map_assoc, DistributiveTensor.inl_leftHom, DistributiveTensor.inl_leftHom_assoc,
          ← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp, coprod.inl_map]
      · rw [coprod.inr_map_assoc, DistributiveTensor.inr_leftHom, DistributiveTensor.inr_leftHom_assoc,
          ← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp, coprod.inr_map]
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
    exact hhom.symm
  have hs : J.map (coprod.map (R ◁ a) (R ◁ b)) ≫ LetIter.ProofRelevant.Semantics.Categorical.splitMapCoprod J _ _ =
      LetIter.ProofRelevant.Semantics.Categorical.splitMapCoprod J _ _ ≫
        coprod.map (J.map (R ◁ a)) (J.map (R ◁ b)) := by
    unfold LetIter.ProofRelevant.Semantics.Categorical.splitMapCoprod
    rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]
    apply coprod.hom_ext
    · simp only [coprodComparison, coprod.inl_desc_assoc, coprod.inl_map_assoc, coprod.inl_desc]
      rw [← J.map_comp, ← J.map_comp, coprod.inl_map]
    · simp only [coprodComparison, coprod.inr_desc_assoc, coprod.inr_map_assoc, coprod.inr_desc]
      rw [← J.map_comp, ← J.map_comp, coprod.inr_map]
  rw [← J.map_comp_assoc, hv, J.map_comp_assoc, reassoc_of% hs, coprod.map_desc]

theorem denote_castCtxD {c : Nat} {β : BoundCtx τ c} {t : ITm Empty Φ (c + 1)} {A B T : τ} (e : A = B)
    (d : IDer Φ Γ₀ (β.snoc A) t T) :
    J.map (envSnocIso M Γ₀ β B).hom ≫ denote J M (castCtxD e d) =
      J.map (envObj M Γ₀ β ◁ eqToHom (congrArg M.obj e.symm)) ≫ J.map (envSnocIso M Γ₀ β A).hom ≫
        denote J M d := by
  subst e
  simp [castCtxD]

omit [SymmetricCategory V] [DistributiveTensor V] [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts C] [DistributivePremonoidalCategory C] [Iteration C] [ElgotCategory C]
  [StrongElgotFreydCategory J] [InstructionModel J M Φ] [HasTy Φ τ] in
theorem labelInject_cast {L L' : List τ} (e : L = L') {i : Nat} {A : τ} (hi : At L i A) (hi' : At L' i A) :
    LambdaSSA.Semantics.Categorical.labelInject M i hi ≫ eqToHom (congrArg (LambdaSSA.Semantics.Categorical.labelObj M) e) =
      LambdaSSA.Semantics.Categorical.labelInject M i hi' := by
  subst e
  simp

theorem regionDenotes_labels {Γ : VCtx τ} {r : Region Φ} {L L' : LCtx τ} (e : L = L')
    {hr : Region.HasType Γ r L} {hr' : Region.HasType Γ r L'}
    {f : J.obj (LambdaSSA.Semantics.Categorical.ctxObj M Γ) ⟶ J.obj (LambdaSSA.Semantics.Categorical.labelObj M L)}
    (d : LambdaSSA.Semantics.Categorical.RegionDenotes J M hr f) :
    LambdaSSA.Semantics.Categorical.RegionDenotes J M hr'
      (f ≫ J.map (eqToHom (congrArg (LambdaSSA.Semantics.Categorical.labelObj M) e))) := by
  subst e
  simpa using d

open LambdaSSA.Semantics.Categorical (labelInject labelObj labelMap labelAppendSplit unpackLabel ctxObj
  finiteLabelObj finiteLabelInject labelObjToFinite) in
omit [SymmetricCategory V] [DistributiveTensor V] [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts C] [DistributivePremonoidalCategory C] [Iteration C] [ElgotCategory C]
  [StrongElgotFreydCategory J] [InstructionModel J M Φ] [HasTy Φ τ] in
theorem decodeAll_split {blocks exits : Nat} (R : Fin blocks → τ) (D : Fin exits → τ) :
    decodeAll M R D ≫ eqToHom (congrArg (labelObj M) (SSA.FiniteSum.ofFn_append R D)) ≫
        labelAppendSplit M (List.ofFn R) (List.ofFn D) =
      (M.coprodIso _ _).hom ≫ coprod.map (unpackLabel M (List.ofFn D)) (unpackLabel M (List.ofFn R)) := by
  simp only [decodeAll, Category.assoc]
  congr 1
  apply coprod.hom_ext
  · simp only [coprod.inl_desc_assoc, coprod.inl_map, Category.assoc]
    congr 1
    apply LambdaSSA.Semantics.Categorical.SingletonDispatcher.labelHom_ext M
    intro j A hj
    rw [LambdaSSA.Semantics.Categorical.labelInject_labelMap_assoc, ← Category.assoc,
      labelInject_cast M (SSA.FiniteSum.ofFn_append R D) _ ((SSA.FiniteSum.ofFn_append R D) ▸ ren_exit R D hj),
      LambdaSSA.Semantics.Categorical.labelAppendSplit_exit M R (List.ofFn D) hj]
  · simp only [coprod.inr_desc_assoc, coprod.inr_map, Category.assoc]
    congr 1
    apply LambdaSSA.Semantics.Categorical.SingletonDispatcher.labelHom_ext M
    intro j A hj
    have hlt : j < blocks := by
      have := (List.getElem?_eq_some_iff.mp hj).1
      simpa using this
    obtain rfl : R ⟨j, hlt⟩ = A := by
      have t := hj
      simp only [At, List.getElem?_ofFn] at t
      simpa [hlt] using t
    have hj' : At (List.ofFn R ++ List.ofFn D) j (R ⟨j, hlt⟩) := by
      simp only [At] at hj ⊢
      rw [List.getElem?_append_left (by simpa using hlt)]
      exact hj
    rw [LambdaSSA.Semantics.Categorical.labelInject_labelMap_assoc, ← Category.assoc]
    exact (congrArg (· ≫ _) (labelInject_cast M (SSA.FiniteSum.ofFn_append R D) _ hj')).trans
      (LambdaSSA.Semantics.Categorical.labelAppendSplit_local M R (List.ofFn D) ⟨j, hlt⟩ hj' hj)

open LambdaSSA.Semantics.Categorical (labelInject labelObj ctxObj finiteLabelObj finiteLabelInject
  labelObjToFinite) in
omit [Iteration C] [ElgotCategory C] [StrongElgotFreydCategory J] [InstructionModel J M Φ] [HasTy Φ τ] in
/-- Arrows out of a context and the label coproduct of a nonempty block family
agree when they agree at every block injection. -/
theorem labelCtx_ext [DistributiveFreydCategory J] {n : Nat} {Γ : VCtx τ} (R : Fin (n + 1) → τ) {Y : C}
    {f g : J.obj (ctxObj M Γ ⊗ labelObj M (List.ofFn R)) ⟶ Y}
    (hfg : ∀ i : Fin (n + 1), J.map (ctxObj M Γ ◁ labelInject M i.val (SSA.FiniteSum.at_ofFn R i)) ≫ f =
      J.map (ctxObj M Γ ◁ labelInject M i.val (SSA.FiniteSum.at_ofFn R i)) ≫ g) : f = g := by
  let ψ : finiteLabelObj M R ⟶ labelObj M (List.ofFn R) :=
    Sigma.desc fun i => labelInject M i.val (SSA.FiniteSum.at_ofFn R i)
  have hψ : labelObjToFinite M R ≫ ψ = 𝟙 _ := by
    apply LambdaSSA.Semantics.Categorical.SingletonDispatcher.labelHom_ext M
    intro j A hj
    have hlt : j < n + 1 := by
      have := (List.getElem?_eq_some_iff.mp hj).1
      simpa using this
    obtain rfl : R ⟨j, hlt⟩ = A := by
      have t := hj
      simp only [At, List.getElem?_ofFn] at t
      simpa [hlt] using t
    rw [← Category.assoc, LambdaSSA.Semantics.Categorical.labelObjToFinite_local M R ⟨j, hlt⟩ hj,
      Category.comp_id]
    exact Sigma.ι_comp_desc _ _
  have key : J.map (ctxObj M Γ ◁ ψ) ≫ f = J.map (ctxObj M Γ ◁ ψ) ≫ g := by
    refine LambdaSSA.Semantics.Categorical.collective_ext J M n Γ R (fun i => ?_)
    rw [← J.map_comp_assoc, ← J.map_comp_assoc, MonoidalCategory.id_tensorHom,
      ← MonoidalCategory.whiskerLeft_comp]
    have hi : finiteLabelInject M R i ≫ ψ = labelInject M i.val (SSA.FiniteSum.at_ofFn R i) :=
      Sigma.ι_comp_desc _ _
    rw [hi]
    exact hfg i
  calc f = J.map (ctxObj M Γ ◁ (labelObjToFinite M R ≫ ψ)) ≫ f := by rw [hψ]; simp
    _ = J.map (ctxObj M Γ ◁ labelObjToFinite M R) ≫ J.map (ctxObj M Γ ◁ ψ) ≫ f := by
        rw [MonoidalCategory.whiskerLeft_comp, J.map_comp_assoc]
    _ = J.map (ctxObj M Γ ◁ labelObjToFinite M R) ≫ J.map (ctxObj M Γ ◁ ψ) ≫ g := by rw [key]
    _ = g := by rw [← J.map_comp_assoc, ← MonoidalCategory.whiskerLeft_comp, hψ]; simp

omit [SymmetricCategory V] [DistributiveTensor V] [HasTy Φ τ] [TypeFormers τ] [HasFiniteCoproducts V] in
theorem lift_cancel {E E' S : V} (k : E ⊗ S ⟶ E') (d : E' ⟶ E) (q : E' ⟶ S)
    (h1 : k ≫ d = fst E S) (h2 : k ≫ q = snd E S) : k ≫ lift (𝟙 E') q ≫ (d ▷ S) = 𝟙 _ := by
  ext
  · simpa using h1
  · simp [h2]

end Graph

open Graph

section Assembly

variable {n exits c : Nat} {g : FiniteCFG Φ (n + 1) exits c} {β : BoundCtx τ c}
  {R : Fin (n + 1) → τ} {D : Fin exits → τ}

/-- The arrow of block `i`'s compiled code at the dispatch payload type. -/
noncomputable def Witness.blockArrow (w : Witness g β R D) (i : Nat) (h : i < (List.ofFn R).length) :
    J.obj (envObj M Γ₀ β ⊗ M.obj (List.ofFn R)[i]) ⟶ J.obj (M.obj (flatTy R D)) :=
  J.map (envObj M Γ₀ β ◁ eqToHom (congrArg M.obj (getElem_ofFn_block R i h).symm)) ≫
    J.map (envSnocIso M Γ₀ β (R ⟨i, by simpa using h⟩)).hom ≫
      denote J M (w.block ⟨i, by simpa using h⟩).iterD

/-- The loop body of the compiled graph on the reduced environment. -/
noncomputable def Witness.loopBody (w : Witness g β R D) :
    J.obj (envObj M Γ₀ β ⊗ M.obj (packedExitType (List.ofFn R))) ⟶
      J.obj (M.obj (packedExitType (List.ofFn D)) ⨿ M.obj (packedExitType (List.ofFn R))) :=
  dispArrow J M (List.ofFn R) (w.blockArrow J M) ≫ J.map (M.coprodIso _ _).hom

theorem Witness.graphD_denote_eq (w : Witness g β R D) :
    denote J M w.graphD =
      caseWithContext J (denote J M w.entry.iterD ≫ J.map (M.coprodIso _ _).hom)
        (J.map (snd (envObj M Γ₀ β) (M.obj (packedExitType (List.ofFn D)))))
        (LetIter.ProofRelevant.Semantics.Categorical.contextualLoop J (w.loopBody J M)) := by
  have hden : ∀ (i : Nat) (h : i < (List.ofFn R).length) (xs : List τ),
      J.map (envSnocIso M Γ₀ (extendCtx β xs) (List.ofFn R)[i]).hom ≫
          denote J M (castCtxD (getElem_ofFn_block R i h)
            (underIterD (w.block ⟨i, by simpa using h⟩).iterD xs)) =
        J.map (dropAll M β xs ▷ M.obj (List.ofFn R)[i]) ≫ w.blockArrow J M i h := by
    intro i h xs
    rw [denote_castCtxD, underIterD_denote, Witness.blockArrow, ← J.map_comp_assoc, ← J.map_comp_assoc,
      MonoidalCategory.whisker_exchange]
    simp only [J.map_comp, Category.assoc]
  have hbody := dispatchGD_denote J M (List.ofFn R) (graphCode g R)
    (fun i h xs => castCtxD (getElem_ofFn_block R i h)
      (underIterD (w.block ⟨i, by simpa using h⟩).iterD xs)) (w.blockArrow J M) hden
    [packedExitType (List.ofFn R)]
  have hL : J.map (envSnocIso M Γ₀ β (packedExitType (List.ofFn D))).hom ≫
      denote J M (bvD (Φ := Φ) (Γ := Γ₀) (β := β) (A := packedExitType (List.ofFn D))) =
      J.map (snd (envObj M Γ₀ β) (M.obj (packedExitType (List.ofFn D)))) :=
    (J.map_comp _ _).symm.trans (congrArg J.map (envSnoc_boundVar M β _))
  have hb' : J.map (envSnocIso M Γ₀ (β.snoc (packedExitType (List.ofFn R))) (packedExitType (List.ofFn R))).hom ≫
      denote J M (dispatchGD (List.ofFn R) (graphCode g R)
        (fun i h xs => castCtxD (getElem_ofFn_block R i h)
          (underIterD (w.block ⟨i, by simpa using h⟩).iterD xs)) [packedExitType (List.ofFn R)]) ≫
        J.map (M.coprodIso (packedExitType (List.ofFn D)) (packedExitType (List.ofFn R))).hom =
      J.map (dropAll M β [packedExitType (List.ofFn R)] ▷ M.obj (packedExitType (List.ofFn R))) ≫
        w.loopBody J M := by
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hbody).trans (Category.assoc _ _ _))
  have hid : (envSnocIso M Γ₀ β (packedExitType (List.ofFn R))).hom ≫
      lift (𝟙 _) (boundVar (Γ := Γ₀) (β := β.snoc (packedExitType (List.ofFn R))) M 0 :
        _ ⟶ M.obj (packedExitType (List.ofFn R))) ≫
      (dropAll M β [packedExitType (List.ofFn R)] ▷ M.obj (packedExitType (List.ofFn R))) = 𝟙 _ := by
    have h1 : (envSnocIso M Γ₀ β (packedExitType (List.ofFn R))).hom ≫
        dropAll M β [packedExitType (List.ofFn R)] = fst _ _ := by
      exact (congrArg (_ ≫ ·) (Category.comp_id _)).trans (envSnoc_dropSlot M β (packedExitType (List.ofFn R)))
    exact lift_cancel _ _ _ h1 (envSnoc_boundVar M β (packedExitType (List.ofFn R)))
  have hR : J.map (envSnocIso M Γ₀ β (packedExitType (List.ofFn R))).hom ≫
      LetIter.ProofRelevant.Semantics.Categorical.bind J
        (denote J M (bvD (Φ := Φ) (Γ := Γ₀) (β := β) (A := packedExitType (List.ofFn R))))
        (LetIter.ProofRelevant.Semantics.Categorical.contextualLoop J
          (J.map (envSnocIso M Γ₀ (β.snoc (packedExitType (List.ofFn R))) (packedExitType (List.ofFn R))).hom ≫
            denote J M (dispatchGD (List.ofFn R) (graphCode g R)
              (fun i h xs => castCtxD (getElem_ofFn_block R i h)
                (underIterD (w.block ⟨i, by simpa using h⟩).iterD xs)) [packedExitType (List.ofFn R)]) ≫
            J.map (M.coprodIso (packedExitType (List.ofFn D)) (packedExitType (List.ofFn R))).hom)) =
      LetIter.ProofRelevant.Semantics.Categorical.contextualLoop J (w.loopBody J M) := by
    rw [hb']
    refine (congrArg (fun x => J.map _ ≫ LetIter.ProofRelevant.Semantics.Categorical.bind J _ x)
      (LetIter.Semantics.Categorical.contextualLoop_pre_map J (dropAll M β [packedExitType (List.ofFn R)])
        (w.loopBody J M))).trans ?_
    unfold LetIter.ProofRelevant.Semantics.Categorical.bind
    change J.map _ ≫ LetIter.ProofRelevant.Semantics.Categorical.extend J (J.map (boundVar M 0)) ≫ _ = _
    rw [extend_map]
    have hJ := (congrArg (J.map _ ≫ ·) (J.map_comp _ _).symm).trans
      ((J.map_comp _ _).symm.trans ((congrArg J.map hid).trans (J.map_id _)))
    exact (Category.assoc _ _ _).symm.trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) ((Category.assoc _ _ _).trans hJ)).trans (Category.id_comp _)))
  change caseWithContext J _ (J.map _ ≫ denote J M bvD) (J.map _ ≫ LetIter.ProofRelevant.Semantics.Categorical.bind J
    (denote J M bvD) _) = _
  rw [hL, hR]

open LambdaSSA.Semantics.Categorical (labelObj labelAppendSplit unpackLabel) in
omit [Iteration C] [ElgotCategory C] [StrongElgotFreydCategory J] [InstructionModel J M Φ] [HasTy Φ τ]
  [SymmetricCategory V] [PremonoidalCategory C] [SymmetricPremonoidalCategory C] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C] in
theorem decodeAll_split_map {blocks exits : Nat} {R : Fin blocks → τ} {D : Fin exits → τ} {Y Z : C}
    (a : Y ⟶ Z) (b : Z ⟶ J.obj (M.obj (flatTy R D))) :
    ((a ≫ b ≫ J.map (decodeAll M R D)) ≫
        J.map (eqToHom (congrArg (labelObj M) (SSA.FiniteSum.ofFn_append R D)))) ≫
      J.map (labelAppendSplit M (List.ofFn R) (List.ofFn D)) =
    (a ≫ b ≫ J.map (M.coprodIso _ _).hom) ≫
      J.map (coprod.map (unpackLabel M (List.ofFn D)) (unpackLabel M (List.ofFn R))) := by
  simp only [Category.assoc, ← J.map_comp]
  rw [decodeAll_split]

open LambdaSSA.Semantics.Categorical (labelInject labelObj labelAppendSplit unpackLabel packLabel ctxObj
  finiteLabelInject labelObjToFinite CollectiveDenotes) in
theorem Witness.square [FreydCategory.CentralUnit J] (w : Witness g β R D)
    (coll : J.obj (ctxObj M β.toList ⊗ LambdaSSA.Semantics.Categorical.finiteLabelObj M R) ⟶
      J.obj (labelObj M (List.ofFn R ++ List.ofFn D)))
    (dc : CollectiveDenotes J M β.toList R (List.ofFn D)
      (fun i => (J.map (contextMap M (β.snoc (R i))) ≫ denote J M (w.block i).iterD ≫
        J.map (decodeAll M R D)) ≫ J.map (eqToHom (congrArg (labelObj M) (SSA.FiniteSum.ofFn_append R D))))
      coll) :
    caseWithContext J (J.map ((𝟙 _) ⊗ₘ labelObjToFinite M R) ≫ coll ≫
        J.map (labelAppendSplit M (List.ofFn R) (List.ofFn D)))
      (J.map (snd (ctxObj M β.toList ⊗ labelObj M (List.ofFn R)) (labelObj M (List.ofFn D)) ≫ coprod.inl))
      (J.map ((fst (ctxObj M β.toList) (labelObj M (List.ofFn R)) ▷ labelObj M (List.ofFn R)) ≫
        (snd _ _ ≫ packLabel M (List.ofFn R)) ≫ coprod.inr)) =
    J.map (lift (fst (ctxObj M β.toList) (labelObj M (List.ofFn R))) (snd _ _ ≫ packLabel M (List.ofFn R))) ≫
      (J.map (contextMap M β ▷ M.obj (packedExitType (List.ofFn R))) ≫ w.loopBody J M ≫
        J.map (coprod.map (unpackLabel M (List.ofFn D)) (𝟙 _))) := by
  apply labelCtx_ext J M R
  intro i
  refine Eq.trans (case_pre_map J _ _ _ _).symm ?_
  have hn : J.map (ctxObj M β.toList ◁ labelInject M i.val (SSA.FiniteSum.at_ofFn R i)) ≫
      J.map ((𝟙 _) ⊗ₘ labelObjToFinite M R) ≫ coll ≫ J.map (labelAppendSplit M (List.ofFn R) (List.ofFn D)) =
      (J.map (contextMap M (β.snoc (R i))) ≫ denote J M (w.block i).iterD ≫
        J.map (M.coprodIso _ _).hom) ≫ J.map (coprod.map (unpackLabel M (List.ofFn D)) (unpackLabel M (List.ofFn R))) := by
    rw [← J.map_comp_assoc, MonoidalCategory.id_tensorHom, ← MonoidalCategory.whiskerLeft_comp,
      LambdaSSA.Semantics.Categorical.labelObjToFinite_local, ← MonoidalCategory.id_tensorHom,
      ← Category.assoc, dc.restrict i]
    exact decodeAll_split_map J M _ _
  rw [hn]
  refine (case_map_scrutinee J _ _ _ _ _).trans ?_
  have hl : J.map ((ctxObj M β.toList ⊗ M.obj (R i)) ◁ unpackLabel M (List.ofFn D)) ≫
      J.map ((ctxObj M β.toList ◁ labelInject M i.val (SSA.FiniteSum.at_ofFn R i)) ▷ labelObj M (List.ofFn D)) ≫
        J.map (snd (ctxObj M β.toList ⊗ labelObj M (List.ofFn R)) (labelObj M (List.ofFn D)) ≫ coprod.inl) =
      J.map (snd (ctxObj M β.toList ⊗ M.obj (R i)) (M.obj (packedExitType (List.ofFn D))) ≫
        (unpackLabel M (List.ofFn D) ≫
          (coprod.inl : _ ⟶ labelObj M (List.ofFn D) ⨿ M.obj (packedExitType (List.ofFn R))))) := by
    rw [← J.map_comp, ← J.map_comp]
    congr 1
    simp
  have hr : J.map ((ctxObj M β.toList ⊗ M.obj (R i)) ◁ unpackLabel M (List.ofFn R)) ≫
      J.map ((ctxObj M β.toList ◁ labelInject M i.val (SSA.FiniteSum.at_ofFn R i)) ▷ labelObj M (List.ofFn R)) ≫
        J.map ((fst (ctxObj M β.toList) (labelObj M (List.ofFn R)) ▷ labelObj M (List.ofFn R)) ≫
          (snd _ _ ≫ packLabel M (List.ofFn R)) ≫ coprod.inr) =
      J.map (snd (ctxObj M β.toList ⊗ M.obj (R i)) (M.obj (packedExitType (List.ofFn R))) ≫
        (coprod.inr : _ ⟶ labelObj M (List.ofFn D) ⨿ M.obj (packedExitType (List.ofFn R)))) := by
    rw [← J.map_comp, ← J.map_comp]
    congr 1
    simp [reassoc_of% (LambdaSSA.Semantics.Categorical.unpackLabel_packLabel M (List.ofFn R))]
  refine (congrArg₂ (caseWithContext J _) hl hr).trans ?_
  refine (LetIter.Semantics.Categorical.case_return_map J _ _ _).trans ?_
  have hp : (ctxObj M β.toList ◁ labelInject M i.val (SSA.FiniteSum.at_ofFn R i)) ≫
      lift (fst (ctxObj M β.toList) (labelObj M (List.ofFn R))) (snd _ _ ≫ packLabel M (List.ofFn R)) ≫
        (contextMap M β ▷ M.obj (packedExitType (List.ofFn R))) =
      (contextMap M β ▷ M.obj (R i)) ≫
        (envObj M Γ₀ β ◁ packedLabelInject M i.val (SSA.FiniteSum.at_ofFn R i)) := by
    ext
    · simp
    · simp [LambdaSSA.Semantics.Categorical.labelInject_packLabel]
  have hd : coprod.desc (unpackLabel M (List.ofFn D) ≫
      (coprod.inl : _ ⟶ labelObj M (List.ofFn D) ⨿ M.obj (packedExitType (List.ofFn R)))) coprod.inr =
      coprod.map (unpackLabel M (List.ofFn D)) (𝟙 _) := by
    apply coprod.hom_ext <;> simp
  rw [hd, ← J.map_comp_assoc, ← J.map_comp_assoc, Category.assoc, hp, J.map_comp_assoc]
  have hR : J.map (envObj M Γ₀ β ◁ packedLabelInject M i.val (SSA.FiniteSum.at_ofFn R i)) ≫
      w.loopBody J M = J.map (envSnocIso M Γ₀ β (R i)).hom ≫ denote J M (w.block i).iterD ≫
        J.map (M.coprodIso _ _).hom := by
    rw [Witness.loopBody, reassoc_of% (dispArrow_inject J M (List.ofFn R) i.val (by simp)
      (SSA.FiniteSum.at_ofFn R i) (w.blockArrow J M)), Witness.blockArrow]
    simp only [Category.assoc, ← J.map_comp_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc]
    rw [eqToHom_trans]
    erw [eqToHom_refl, MonoidalCategory.whiskerLeft_id, Category.id_comp]
  show (J.map ((contextMap M β ▷ M.obj (R i)) ≫ (envSnocIso M Γ₀ β (R i)).hom) ≫
    denote J M (w.block i).iterD ≫ J.map (M.coprodIso _ _).hom) ≫ _ = _
  rw [J.map_comp, Category.assoc, reassoc_of% hR]
  simp only [Category.assoc]

theorem Witness.toHasType (w : Witness g β R D) : FiniteCFG.HasType β R D g :=
  ⟨w.entry.toHasType, fun i => (w.block i).toHasType⟩

open LambdaSSA.Semantics.Categorical (labelObj labelAppendSplit unpackLabel packLabel ctxObj
  labelObjToFinite RegionDenotes) in
theorem Witness.graphD_denotes_proof [FreydCategory.CentralUnit J] (w : Witness g β R D)
    (central : PremonoidalCategory.IsCentral
      (J.map (LetIter.ProofRelevant.Semantics.Categorical.duplicate (ctxObj M β.toList)) ≫
        (Functor.StrongPremonoidal.tensorIso (J := J) (ctxObj M β.toList) (ctxObj M β.toList)).inv)) :
    RegionDenotes J M w.toHasType.erase
      (J.map (contextMap M β) ≫ denote J M w.graphD ≫ J.map (unpackLabel M (List.ofFn D))) := by
  let fb : ∀ i, J.obj (ctxObj M (R i :: β.toList)) ⟶ J.obj (labelObj M (List.ofFn R ++ List.ofFn D)) :=
    fun i => (J.map (contextMap M (β.snoc (R i))) ≫ denote J M (w.block i).iterD ≫
      J.map (decodeAll M R D)) ≫ J.map (eqToHom (congrArg (labelObj M) (SSA.FiniteSum.ofFn_append R D)))
  obtain ⟨coll, dc⟩ := LambdaSSA.Semantics.Categorical.collectiveDenotes_exists_succ J M n β.toList R
    (List.ofFn D) fb
  have he : Region.HasType β.toList g.entry.erase (List.ofFn R ++ List.ofFn D) := by
    simpa using w.entry.toHasType.erase
  have hb : ∀ i, Region.HasType (R i :: β.toList) (g.block i).erase (List.ofFn R ++ List.ofFn D) :=
    fun i => by simpa [BoundCtx.toList] using (w.block i).toHasType.erase
  have de := regionDenotes_labels J M (SSA.FiniteSum.ofFn_append R D) (hr' := he) (w.entry.iterD_denotes J M)
  have db : ∀ i, RegionDenotes J M (hb i) (fb i) := fun i =>
    regionDenotes_labels J M (SSA.FiniteSum.ofFn_append R D) (hr' := hb i) ((w.block i).iterD_denotes J M)
  have W := LambdaSSA.Semantics.Categorical.RegionDenotes.cfg (R := R) he hb de db dc
  have hu := LetIter.Semantics.Categorical.contextualLoop_uniformity_of_diagonal J central _
    (J.map (contextMap M β ▷ M.obj (packedExitType (List.ofFn R))) ≫ w.loopBody J M ≫
      J.map (coprod.map (unpackLabel M (List.ofFn D)) (𝟙 _)))
    (snd _ _ ≫ packLabel M (List.ofFn R)) (w.square J M coll dc)
  have hloop : J.map (ctxObj M β.toList ◁ unpackLabel M (List.ofFn R)) ≫
      LetIter.ProofRelevant.Semantics.Categorical.contextualLoop J
        (J.map ((𝟙 _) ⊗ₘ labelObjToFinite M R) ≫ coll ≫ J.map (labelAppendSplit M (List.ofFn R) (List.ofFn D))) =
      J.map (contextMap M β ▷ M.obj (packedExitType (List.ofFn R))) ≫
        (LetIter.ProofRelevant.Semantics.Categorical.contextualLoop J (w.loopBody J M) ≫
          J.map (unpackLabel M (List.ofFn D))) := by
    rw [hu, ← J.map_comp_assoc]
    have hid : (ctxObj M β.toList ◁ unpackLabel M (List.ofFn R)) ≫
        lift (fst (ctxObj M β.toList) (labelObj M (List.ofFn R))) (snd _ _ ≫ packLabel M (List.ofFn R)) = 𝟙 _ := by
      ext
      · simp
      · simp only [Category.assoc, CartesianMonoidalCategory.lift_snd, Category.id_comp,
          CartesianMonoidalCategory.whiskerLeft_snd_assoc]
        rw [LambdaSSA.Semantics.Categorical.unpackLabel_packLabel, Category.comp_id]
    rw [hid, J.map_id, Category.id_comp, LetIter.Semantics.Categorical.contextualLoop_pre_map,
      LetIter.Semantics.Categorical.contextualLoop_map_value_exit]
  have hleft : J.map (ctxObj M β.toList ◁ unpackLabel M (List.ofFn D)) ≫
      J.map (snd (ctxObj M β.toList) (labelObj M (List.ofFn D))) =
      J.map (contextMap M β ▷ M.obj (packedExitType (List.ofFn D))) ≫
        (J.map (snd (envObj M Γ₀ β) (M.obj (packedExitType (List.ofFn D)))) ≫
          J.map (unpackLabel M (List.ofFn D))) := by
    simp only [← J.map_comp]
    congr 1
    simp
  have key : caseWithContext J (((J.map (contextMap M β) ≫ denote J M w.entry.iterD ≫
        J.map (decodeAll M R D)) ≫ J.map (eqToHom (congrArg (labelObj M) (SSA.FiniteSum.ofFn_append R D)))) ≫
        J.map (labelAppendSplit M (List.ofFn R) (List.ofFn D)))
      (J.map (snd (ctxObj M β.toList) (labelObj M (List.ofFn D))))
      (LetIter.ProofRelevant.Semantics.Categorical.contextualLoop J
        (J.map ((𝟙 _) ⊗ₘ labelObjToFinite M R) ≫ coll ≫ J.map (labelAppendSplit M (List.ofFn R) (List.ofFn D)))) =
      J.map (contextMap M β) ≫ denote J M w.graphD ≫ J.map (unpackLabel M (List.ofFn D)) := by
    rw [decodeAll_split_map, case_map_scrutinee, hleft, hloop,
      case_pre_map, w.graphD_denote_eq J M, LetIter.Semantics.Categorical.case_postcomp]
  exact key ▸ W

end Assembly

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
