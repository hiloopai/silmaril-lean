module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.Positional.Iter.Defs
public import Silmaril.SSA.Isotope.LetIter.Categorical.Thms
public import Silmaril.SSA.Isotope.LetIter.Categorical.Context.Iteration.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Packing.Categorical.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Labels.Thms
public import Silmaril.SSA.RVSDG.LambdaSSA.LinearChain.Categorical.Dispatcher.Thms

/-! # Proofs: a cyclic positional table as one LetIter loop -/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.Positional

open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory
open CartesianMonoidalCategory (fst snd lift)
open Silmaril.SSA.RVSDG.LambdaSSA
open LinearChain (Site)
open LinearChain.Categorical (siteArrow localInject call choice)
open LambdaSSA.Region (packedExitType)
open LambdaSSA.Semantics.Categorical (labelInject labelObj packedLabelInject packLabel)
open LetIter.Semantics.Categorical (TypeModel InstructionModel denote boundVar envObj envSnocIso)
open LetIter.ProofRelevant.Semantics.Categorical (caseWithContext contextualLoop splitMapCoprod)
open LetIter.LocallyNameless renaming Tm → ITm, Derivation → IDer
open Iter

universe u v w h k w'

variable {τ Φ : Type u} [TypeFormers τ] [HasTy Φ τ]
  {V : Type v} {C : Type w} [Category.{h} V] [Category.{k} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [Iteration C] [ElgotCategory C] (J : V ⥤ C) [StrongElgotFreydCategory J]
  (M : TypeModel τ V) [InstructionModel J M Φ]
  {ν : Type w'} [DecidableEq ν] {Γ : Isotope.Ctx ν τ}

namespace Iter

theorem denote_castD {m : Nat} {β : BoundCtx τ m} {t : ITm ν Φ m} {A B : τ} (e : A = B)
    (d : IDer Φ Γ β t A) :
    denote J M (castD e d) = denote J M d ≫ J.map (eqToHom (congrArg M.obj e)) := by
  subst e
  simp [castD]

theorem denote_castCtxD {m : Nat} {β : BoundCtx τ m} {t : ITm ν Φ (m + 1)} {A B T : τ} (e : A = B)
    (d : IDer Φ Γ (β.snoc A) t T) {c : J.obj (M.obj A) ⟶ J.obj (M.obj T)}
    (hd : denote J M d = J.map (boundVar M 0) ≫ c) :
    denote J M (castCtxD e d) =
      (J.map (boundVar (Γ := Γ) (β := β.snoc B) M 0) : _ ⟶ J.obj (M.obj B)) ≫
        J.map (eqToHom (congrArg M.obj e.symm)) ≫ c := by
  subst e
  refine hd.trans ?_
  simp only [eqToHom_refl]
  erw [J.map_id, Category.id_comp]
  rfl

theorem denote_injD {m : Nat} {β : BoundCtx τ m} {a : ITm ν Φ m} :
    ∀ {L : List τ} (i : Nat) {A : τ} (hi : At L i A) (d : IDer Φ Γ β a A),
      denote J M (injD i hi d) = denote J M d ≫ J.map (packedLabelInject M i hi)
  | [], _, _, hi, _ => absurd hi (by simp [At])
  | _ :: _, 0, _, hi, d => by
      refine (congrArg (· ≫ _) (denote_castD J M _ d)).trans ?_
      exact (Category.assoc _ _ _).trans (congrArg _ (J.map_comp _ _).symm)
  | _ :: _, i + 1, _, hi, d => by
      refine (congrArg (· ≫ _) (denote_injD i hi d)).trans ?_
      exact (Category.assoc _ _ _).trans (congrArg _ (J.map_comp _ _).symm)

theorem denote_opD {A B : τ} {m : Nat} {β : BoundCtx τ m} (op : TwoBlock.Instruction Φ A B) :
    denote J M (opD (Γ := Γ) (β := β) op) = J.map (boundVar M 0) ≫ call J M op := by
  refine (denote_castD J M op.output _).trans ?_
  refine (congrArg (fun x => (x ≫ InstructionModel.denote op.op) ≫ _)
    (denote_castD J M op.input.symm _)).trans ?_
  simp only [call, Category.assoc]
  rfl

omit [SymmetricCategory V] [DistributiveTensor V] [DecidableEq ν] in
theorem envSnoc_boundVar {m : Nat} {β : BoundCtx τ m} {X : τ} :
    (envSnocIso M Γ β X).hom ≫ boundVar (Γ := Γ) (β := β.snoc X) M 0 =
      snd (envObj M Γ β) (M.obj X) := by
  change (envSnocIso M Γ β X).hom ≫
    snd (LetIter.Semantics.Categorical.ctxObj M Γ) (LetIter.Semantics.Categorical.boundObj M β ⊗ M.obj X) ≫
      snd _ _ = _
  exact CartesianMonoidalCategory.associator_hom_snd_snd _ _ _

theorem envSnoc_bvD {m : Nat} {β : BoundCtx τ m} {X : τ} {T : C} (f : J.obj (M.obj X) ⟶ T) :
    J.map (envSnocIso M Γ β X).hom ≫ (denote J M (bvD (Φ := Φ) (Γ := Γ) (β := β) (A := X)) ≫ f) =
      J.map (snd (envObj M Γ β) (M.obj X)) ≫ f :=
  (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ f) ((J.map_comp _ _).symm.trans (congrArg J.map (envSnoc_boundVar M))))

omit [SymmetricCategory V] [DistributiveTensor V] [DecidableEq ν] [PremonoidalCategory C]
  [SymmetricPremonoidalCategory C] [HasFiniteCoproducts C] [DistributivePremonoidalCategory C] [Iteration C] [ElgotCategory C] [StrongElgotFreydCategory J] in
theorem envSnoc_boundVar_map {m : Nat} {β : BoundCtx τ m} {X : τ} {T : C} (f : J.obj (M.obj X) ⟶ T) :
    J.map (envSnocIso M Γ β X).hom ≫ (J.map (boundVar (Γ := Γ) (β := β.snoc X) M 0) ≫ f) =
      J.map (snd (envObj M Γ β) (M.obj X)) ≫ f :=
  (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ f) ((J.map_comp _ _).symm.trans (congrArg J.map (envSnoc_boundVar M))))

/-- The arrow of a case tree on a packed sum. -/
noncomputable def dispatchArrow {T : V} :
    (Ls : List τ) → ((i : Nat) → (h : i < Ls.length) → (J.obj (M.obj Ls[i]) ⟶ J.obj T)) →
      (J.obj (M.obj (packedExitType Ls)) ⟶ J.obj T)
  | [], _ => J.map (M.emptyIsInitial.to T)
  | B :: Ls, c => J.map (M.coprodIso B (packedExitType Ls)).hom ≫ splitMapCoprod J _ _ ≫
      coprod.desc (c 0 (by simp)) (dispatchArrow Ls (fun i h => c (i + 1) (by simpa using h)))

theorem denote_dispatchD [FreydCategory.CentralUnit J] {T : τ} :
    ∀ (Ls : List τ) (code : (i : Nat) → i < Ls.length → ∀ {m : Nat}, ITm ν Φ (m + 1))
      (hc : ∀ (i : Nat) (h : i < Ls.length) {m : Nat} (β : BoundCtx τ m),
        IDer Φ Γ (β.snoc Ls[i]) (code i h) T)
      (c : (i : Nat) → (h : i < Ls.length) → (J.obj (M.obj Ls[i]) ⟶ J.obj (M.obj T)))
      (_ : ∀ (i : Nat) (h : i < Ls.length) {m : Nat} (β : BoundCtx τ m),
        denote J M (hc i h β) = J.map (boundVar M 0) ≫ c i h)
      {m : Nat} (β : BoundCtx τ m),
      denote J M (dispatchD Ls code hc β) = J.map (boundVar M 0) ≫ dispatchArrow J M Ls c
  | [], _, _, _, _, _, _ => rfl
  | B :: Ls, code, hc, c, hden, _, β => by
      have ih := denote_dispatchD Ls (fun i h => code (i + 1) (by simpa using h))
        (fun i h {_} β' => hc (i + 1) (by simpa using h) β') (fun i h => c (i + 1) (by simpa using h))
        (fun i h {_} β' => hden (i + 1) (by simpa using h) β') (β.snoc (packedExitType (B :: Ls)))
      change caseWithContext J (J.map (boundVar M 0) ≫ J.map _)
        (J.map _ ≫ denote J M (hc 0 _ _)) (J.map _ ≫ denote J M (dispatchD Ls _ _ _)) = _
      rw [hden, ih, envSnoc_boundVar_map, envSnoc_boundVar_map, LinearChain.Categorical.case_project]
      simp only [dispatchArrow, Category.assoc]
      rfl

theorem inl_select {X Y : τ} {T : C} (f : J.obj (M.obj X) ⟶ T) (g : J.obj (M.obj Y) ⟶ T) :
    J.map (coprod.inl ≫ (M.coprodIso X Y).inv) ≫ J.map (M.coprodIso X Y).hom ≫
      splitMapCoprod J _ _ ≫ coprod.desc f g = f := by
  rw [← J.map_comp_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, splitMapCoprod,
    map_inl_inv_coprodComparison_assoc, coprod.inl_desc]

theorem inr_select {X Y : τ} {T : C} (f : J.obj (M.obj X) ⟶ T) (g : J.obj (M.obj Y) ⟶ T) :
    J.map (coprod.inr ≫ (M.coprodIso X Y).inv) ≫ J.map (M.coprodIso X Y).hom ≫
      splitMapCoprod J _ _ ≫ coprod.desc f g = g := by
  rw [← J.map_comp_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, splitMapCoprod,
    map_inr_inv_coprodComparison_assoc, coprod.inr_desc]

omit [TypeFormers τ] in
theorem at_eq {Ls : List τ} {i : Nat} {A : τ} (hi : At Ls i A) (h : i < Ls.length) : A = Ls[i] := by
  simp only [At, List.getElem?_eq_getElem h, Option.some.injEq] at hi
  exact hi.symm

theorem dispatch_inject {T : V} :
    ∀ (Ls : List τ) (i : Nat) (h : i < Ls.length) {A : τ} (hi : At Ls i A)
      (c : (i : Nat) → (h : i < Ls.length) → (J.obj (M.obj Ls[i]) ⟶ J.obj T)),
      J.map (packedLabelInject M i hi) ≫ dispatchArrow J M Ls c =
        J.map (eqToHom (congrArg M.obj (at_eq hi h))) ≫ c i h
  | [], _, h, _, _, _ => absurd h (by simp)
  | B :: Ls, 0, h, _, hi, c => by
      simp only [packedLabelInject, dispatchArrow, Functor.map_comp, Category.assoc]
      erw [inl_select]
  | B :: Ls, i + 1, h, _, hi, c => by
      simp only [packedLabelInject, dispatchArrow, Functor.map_comp, Category.assoc]
      exact (congrArg (J.map (packedLabelInject M i hi) ≫ ·) (inr_select J M _ _)).trans
        (dispatch_inject Ls i (by simpa using h) hi (fun i h => c (i + 1) (by simpa using h)))

end Iter

variable {L : LCtx τ} {n : Nat}

/-- The value arrow of routing to a classified target. -/
noncomputable def Destination.arrow {p : Table Φ L n} {A : τ} :
    Destination p A → (M.obj A ⟶ M.obj (stepTy L n p.types))
  | .local i ty => packedLabelInject M i.val (ofFn_at p.types i ty) ≫ coprod.inr ≫ (M.coprodIso _ _).inv
  | .exit j ty => packedLabelInject M j ty ≫ coprod.inl ≫ (M.coprodIso _ _).inv

theorem Destination.denote_der {p : Table Φ L n} {A : τ} {m : Nat} {β : BoundCtx τ m}
    {v : ITm ν Φ m} (d : Destination p A) (hv : IDer Φ Γ β v A) :
    denote J M (d.der hv) = denote J M hv ≫ J.map (d.arrow M) := by
  cases d with
  | «local» i ty =>
    refine (congrArg (· ≫ _) (denote_injD J M i.val _ hv)).trans ?_
    exact (Category.assoc _ _ _).trans (congrArg _ (J.map_comp _ _).symm)
  | exit j ty =>
    refine (congrArg (· ≫ _) (denote_injD J M j ty hv)).trans ?_
    exact (Category.assoc _ _ _).trans (congrArg _ (J.map_comp _ _).symm)

theorem Table.denote_blockD [FreydCategory.CentralUnit J] (p : Table Φ L n) {A : τ} {m : Nat}
    (β : BoundCtx τ m) (b : Acyclic.Block Φ (List.ofFn p.types ++ L) A) :
    denote J M (p.blockD (Γ := Γ) β b) =
      J.map (boundVar M 0) ≫
        Acyclic.Categorical.blockArrow J M (fun _ s => J.map ((p.destination s).arrow M)) b := by
  cases b with
  | jump op s =>
    refine ((p.destination s).denote_der J M (opD op)).trans ?_
    rw [denote_opD, Category.assoc]
    rfl
  | branch op l r =>
    change caseWithContext J (denote J M (opD op) ≫ J.map _)
      (J.map _ ≫ denote J M ((p.destination l).der _))
      (J.map _ ≫ denote J M ((p.destination r).der _)) = _
    rw [Destination.denote_der, Destination.denote_der, denote_opD]
    have hl : J.map (envSnocIso M Γ (β.snoc A) _).hom ≫
        (denote J M (bvD (Φ := Φ) (Γ := Γ) (β := β.snoc A)) ≫ J.map ((p.destination l).arrow M)) =
        J.map (snd _ _) ≫ J.map ((p.destination l).arrow M) := by
      exact envSnoc_bvD J M _
    have hr : J.map (envSnocIso M Γ (β.snoc A) _).hom ≫
        (denote J M (bvD (Φ := Φ) (Γ := Γ) (β := β.snoc A)) ≫ J.map ((p.destination r).arrow M)) =
        J.map (snd _ _) ≫ J.map ((p.destination r).arrow M) := by
      exact envSnoc_bvD J M _
    rw [hl, hr, LinearChain.Categorical.case_project]
    simp only [Acyclic.Categorical.blockArrow, choice, Category.assoc]

/-- The arrow of the code of block `i`. -/
noncomputable def Table.codeArrow (p : Table Φ L n) (i : Nat) (h : i < (List.ofFn p.types).length) :
    J.obj (M.obj (List.ofFn p.types)[i]) ⟶ J.obj (M.obj (stepTy L n p.types)) :=
  J.map (eqToHom (congrArg M.obj (p.getElem_ofFn_types i h).symm)) ≫
    Acyclic.Categorical.blockArrow J M (fun _ s => J.map ((p.destination s).arrow M))
      (p.block ⟨i, by simpa using h⟩)

theorem Table.denote_codeD [FreydCategory.CentralUnit J] (p : Table Φ L n) (i : Nat)
    (h : i < (List.ofFn p.types).length) {m : Nat} (β : BoundCtx τ m) :
    denote J M (p.codeD (Γ := Γ) i h β) = J.map (boundVar M 0) ≫ p.codeArrow J M i h :=
  denote_castCtxD J M _ _ (p.denote_blockD J M β _)

theorem Table.denote_bodyD [FreydCategory.CentralUnit J] (p : Table Φ L n) {m : Nat} (β : BoundCtx τ m) :
    denote J M (p.bodyD (Γ := Γ) β) = J.map (boundVar M 0) ≫ dispatchArrow J M _ (p.codeArrow J M) :=
  denote_dispatchD J M _ _ _ _ (fun i h {_} β' => p.denote_codeD J M i h β') β

omit [InstructionModel J M Φ] in
theorem Table.route_local (p : Table Φ L n) (i : Fin n) {X : τ} (ty : p.types i = X)
    (h1 : At (List.ofFn p.types ++ L) i.val X) :
    J.map (labelInject M i.val h1) ≫ LinearChain.Categorical.decodeLabels J M p.types L ≫
        coprod.map (J.map (packLabel M L)) (J.map (packLabel M (List.ofFn p.types))) =
      J.map (packedLabelInject M i.val (ofFn_at p.types i ty) ≫ coprod.inr ≫ (M.coprodIso _ _).inv) ≫
        J.map (M.coprodIso _ _).hom ≫ splitMapCoprod J _ _ := by
  subst ty
  have e1 := LambdaSSA.Semantics.Categorical.labelAppendSplit_local M p.types L i h1 (ofFn_at p.types i rfl)
  have rhs : J.map (packedLabelInject M i.val (ofFn_at p.types i rfl) ≫ coprod.inr ≫ (M.coprodIso _ _).inv) ≫
      J.map (M.coprodIso (packedExitType L) (packedExitType (List.ofFn p.types))).hom ≫
        splitMapCoprod J _ _ = J.map (packedLabelInject M i.val (ofFn_at p.types i rfl)) ≫ coprod.inr := by
    rw [← J.map_comp_assoc]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [J.map_comp, Category.assoc, splitMapCoprod, map_inr_inv_coprodComparison]
  rw [rhs]
  simp only [LinearChain.Categorical.decodeLabels, Category.assoc, splitMapCoprod]
  rw [← J.map_comp_assoc (labelInject M i.val h1), e1, J.map_comp, Category.assoc,
    map_inr_inv_coprodComparison_assoc, coprod.inr_map, ← J.map_comp_assoc,
    LambdaSSA.Semantics.Categorical.labelInject_packLabel]

omit [InstructionModel J M Φ] in
theorem Table.route_exit (p : Table Φ L n) (j : Nat) {X : τ} (ty : At L j X)
    (h1 : At (List.ofFn p.types ++ L) (n + j) X) :
    J.map (labelInject M (n + j) h1) ≫ LinearChain.Categorical.decodeLabels J M p.types L ≫
        coprod.map (J.map (packLabel M L)) (J.map (packLabel M (List.ofFn p.types))) =
      J.map (packedLabelInject M j ty ≫ coprod.inl ≫ (M.coprodIso _ _).inv) ≫
        J.map (M.coprodIso _ _).hom ≫ splitMapCoprod J _ _ := by
  have e1 := LambdaSSA.Semantics.Categorical.labelAppendSplit_exit M p.types L ty h1
  have rhs : J.map (packedLabelInject M j ty ≫ coprod.inl ≫ (M.coprodIso _ _).inv) ≫
      J.map (M.coprodIso (packedExitType L) (packedExitType (List.ofFn p.types))).hom ≫
        splitMapCoprod J _ _ = J.map (packedLabelInject M j ty) ≫ coprod.inl := by
    rw [← J.map_comp_assoc]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [J.map_comp, Category.assoc, splitMapCoprod, map_inl_inv_coprodComparison]
  rw [rhs]
  simp only [LinearChain.Categorical.decodeLabels, Category.assoc, splitMapCoprod]
  rw [← J.map_comp_assoc (labelInject M (n + j) h1), e1, J.map_comp, Category.assoc,
    map_inl_inv_coprodComparison_assoc, coprod.inl_map, ← J.map_comp_assoc,
    LambdaSSA.Semantics.Categorical.labelInject_packLabel]

omit [InstructionModel J M Φ] in
theorem Table.site_route (p : Table Φ L n) {X : τ} (s : Site (List.ofFn p.types ++ L) X) :
    J.map (siteArrow M s) ≫ LinearChain.Categorical.decodeLabels J M p.types L ≫
        coprod.map (J.map (packLabel M L)) (J.map (packLabel M (List.ofFn p.types))) =
      J.map ((p.destination s).arrow M) ≫ J.map (M.coprodIso _ _).hom ≫ splitMapCoprod J _ _ := by
  obtain ⟨idx, typ⟩ := s
  unfold Table.destination
  split
  · rename_i hlt
    have ty : p.types ⟨idx, hlt⟩ = X := by
      have t := typ
      change (List.ofFn p.types ++ L)[idx]? = some X at t
      rw [List.getElem?_append_left (by simpa using hlt)] at t
      simpa [List.getElem?_eq_getElem, hlt] using t
    exact p.route_local J M ⟨idx, hlt⟩ ty typ
  · rename_i hge
    change ¬ idx < n at hge
    have e : idx = n + (idx - n) := by omega
    have typ' : At (List.ofFn p.types ++ L) (n + (idx - n)) X := e ▸ typ
    have hs : siteArrow M ⟨idx, typ⟩ = labelInject M (n + (idx - n)) typ' := by
      unfold siteArrow
      congr
    rw [hs]
    exact p.route_exit J M (idx - n) _ typ'

theorem Table.block_square (p : Table Φ L n) {A : τ} (b : Acyclic.Block Φ (List.ofFn p.types ++ L) A) :
    Acyclic.Categorical.blockArrow J M (fun _ s => J.map (siteArrow M s)) b ≫
        LinearChain.Categorical.decodeLabels J M p.types L ≫
          coprod.map (J.map (packLabel M L)) (J.map (packLabel M (List.ofFn p.types))) =
      Acyclic.Categorical.blockArrow J M (fun _ s => J.map ((p.destination s).arrow M)) b ≫
        J.map (M.coprodIso _ _).hom ≫ splitMapCoprod J _ _ := by
  cases b with
  | jump op s => simp only [Acyclic.Categorical.blockArrow, Category.assoc, p.site_route J M s]
  | branch op l r =>
    simp only [Acyclic.Categorical.blockArrow, Category.assoc, coprod.desc_comp, p.site_route J M l,
      p.site_route J M r]

/-- One step of the compiled loop body, as an arrow on the packed state. -/
noncomputable def Table.packedStep (p : Table Φ L n) :
    J.obj (M.obj (packedExitType (List.ofFn p.types))) ⟶
      J.obj (M.obj (packedExitType L)) ⨿ J.obj (M.obj (packedExitType (List.ofFn p.types))) :=
  dispatchArrow J M _ (p.codeArrow J M) ≫ J.map (M.coprodIso _ _).hom ≫ splitMapCoprod J _ _

theorem Table.step_square (p : Table Φ L n) :
    p.step J M ≫ coprod.map (J.map (packLabel M L)) (J.map (packLabel M (List.ofFn p.types))) =
      J.map (packLabel M (List.ofFn p.types)) ≫ p.packedStep J M := by
  refine LinearChain.Categorical.local_ext J M p.types (fun j => ?_)
  rw [← Category.assoc, Table.step, LinearChain.Categorical.cfgStepOf_at, Category.assoc,
    ← J.map_comp_assoc]
  unfold Table.blockArrows LinearChain.Categorical.localInject
  rw [p.block_square J M, LambdaSSA.Semantics.Categorical.labelInject_packLabel, Table.packedStep,
    ← Category.assoc (J.map (packedLabelInject M _ _)), dispatch_inject J M _ j.val (by simp),
    Table.codeArrow]
  simp only [Category.assoc, ← J.map_comp_assoc, eqToHom_trans]
  erw [eqToHom_refl, J.map_id, Category.id_comp]

theorem Table.resultAt_pack (p : Table Φ L n) (i : Fin n) :
    p.resultAt J M i ≫ J.map (packLabel M L) =
      J.map (packedLabelInject M i.val (ofFn_at p.types i rfl)) ≫ iterate (p.packedStep J M) := by
  have comm : (p.step J M ≫ coprod.map (J.map (packLabel M L)) (𝟙 _)) ≫
      coprod.map (𝟙 _) (J.map (packLabel M (List.ofFn p.types))) =
      J.map (packLabel M (List.ofFn p.types)) ≫ p.packedStep J M := by
    rw [Category.assoc, coprod.map_map, Category.comp_id, Category.id_comp, p.step_square J M]
  unfold Table.resultAt
  rw [Category.assoc, ElgotCategory.naturality,
    ElgotFreydCategory.pure_uniformity J _ (p.packedStep J M) _ comm, ← Category.assoc, ← J.map_comp]
  unfold LinearChain.Categorical.localInject
  rw [LambdaSSA.Semantics.Categorical.labelInject_packLabel]

omit [Iteration C] [ElgotCategory C] [StrongElgotFreydCategory J] [InstructionModel J M Φ]
  [TypeFormers τ] in
theorem bind_payload [DistributiveFreydCategory J] [FreydCategory.CentralUnit J] {E A T : V}
    (f : J.obj E ⟶ J.obj A) (g : J.obj A ⟶ J.obj T) :
    LetIter.ProofRelevant.Semantics.Categorical.bind J f (J.map (snd E A) ≫ g) = f ≫ g := by
  have drop : LetIter.ProofRelevant.Semantics.Categorical.extend J f ≫ J.map (snd E A) = f := by
    simp only [LetIter.ProofRelevant.Semantics.Categorical.extend, PremonoidalCategory.leftTensor,
      PremonoidalCategory.id_whiskerRight, Category.id_comp, Category.assoc]
    rw [FreydCategory.whiskerLeft_snd J, ← J.map_comp_assoc]
    simp [LetIter.ProofRelevant.Semantics.Categorical.duplicate]
  change LetIter.ProofRelevant.Semantics.Categorical.extend J f ≫ (J.map (snd E A) ≫ g) = _
  rw [← Category.assoc, drop]

theorem Table.denote_iterD [FreydCategory.CentralUnit J] (p : Table Φ L n) (i : Fin n) {m : Nat}
    {β : BoundCtx τ m} {a : ITm ν Φ m} (da : IDer Φ Γ β a (p.types i))
    (shared : ∃ e : J.obj (envObj M Γ β) ⊗ J.obj (M.obj (packedExitType (List.ofFn p.types))) =
        J.obj (envObj M Γ β ⊗ M.obj (packedExitType (List.ofFn p.types))),
      Functor.StrongPremonoidal.tensorIso (J := J) _ _ = eqToIso e) :
    denote J M (p.iterD i da) =
      (denote J M da ≫ J.map (packedLabelInject M i.val (ofFn_at p.types i rfl))) ≫
        iterate (p.packedStep J M) := by
  change LetIter.ProofRelevant.Semantics.Categorical.bind J (denote J M (injD _ _ da))
    (contextualLoop J (J.map (envSnocIso M Γ β _).hom ≫ denote J M (p.bodyD β) ≫
      J.map (M.coprodIso _ _).hom)) = _
  have hbody : J.map (envSnocIso M Γ β _).hom ≫ denote J M (p.bodyD β) ≫ J.map (M.coprodIso _ _).hom =
      J.map (snd _ _) ≫ (dispatchArrow J M _ (p.codeArrow J M) ≫ J.map (M.coprodIso _ _).hom) := by
    rw [p.denote_bodyD J M β]
    exact (congrArg _ (Category.assoc _ _ _)).trans (envSnoc_boundVar_map J M _)
  rw [hbody, LetIter.Semantics.Categorical.contextualLoop_discard J shared, bind_payload,
    denote_injD J M]
  simp only [Table.packedStep, Category.assoc]

theorem Table.iter_denote_proof [FreydCategory.CentralUnit J] (p : Table Φ L n) (i : Fin n) {m : Nat}
    {β : BoundCtx τ m} {a : ITm ν Φ m} (da : IDer Φ Γ β a (p.types i))
    (shared : ∃ e : J.obj (envObj M Γ β) ⊗ J.obj (M.obj (packedExitType (List.ofFn p.types))) =
        J.obj (envObj M Γ β ⊗ M.obj (packedExitType (List.ofFn p.types))),
      Functor.StrongPremonoidal.tensorIso (J := J) _ _ = eqToIso e) :
    denote J M (p.iterD i da) = denote J M da ≫ p.resultAt J M i ≫ J.map (packLabel M L) := by
  rw [p.denote_iterD J M i da shared, p.resultAt_pack J M i, Category.assoc]

end Silmaril.Isotope.LambdaSSA.Acyclic.Positional
