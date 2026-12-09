module

public import Silmaril.Proofs.SSA.Isotope.Bridge.RegionIter.Cfg
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Positional.Iter.Region.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Categorical.Realization.Thms

/-! # Proofs: the native region compiler preserves structural denotations -/

public section

universe u v w h k

namespace Silmaril.Isotope.Morphism.SSAIter

open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory
open CartesianMonoidalCategory (fst snd lift)
open SSA.FiniteSum (sumTy append)
open LambdaSSA.Semantics.Categorical (labelObj labelInject labelMap ctxObj RegionDenotes Denotes)
open LetIter.Semantics.Categorical (TypeModel InstructionModel denote envObj envSnocIso boundVar)
open LetIter.ProofRelevant.Semantics.Categorical (extend)
open LetIter.LocallyNameless renaming Tm → ITm, Derivation → IDer
open LambdaSSA.Acyclic (contextMap)
open LambdaSSA.Acyclic.Positional.Iter (bvD embedD)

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

namespace RegionProofs

omit [SymmetricCategory V] [DistributiveTensor V] [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts C] [DistributivePremonoidalCategory C] [Iteration C] [ElgotCategory C]
  [StrongElgotFreydCategory J] [InstructionModel J M Φ] in
theorem labelInject_eqToHom {K : LambdaSSA.LCtx τ} {i : Nat} {A B : τ} (e : A = B)
    (hA : LambdaSSA.At K i A) (hB : LambdaSSA.At K i B) :
    eqToHom (congrArg M.obj e) ≫ labelInject M i hB = labelInject M i hA := by
  subst e
  simp

/-- Transport typing data along an equality of result types. -/
def castTyD {m : Nat} {β : BoundCtx τ m} {a : ITm Empty Φ m} {A B : τ} (e : A = B)
    (d : IDer Φ Γ₀ β a A) : IDer Φ Γ₀ β a B := e ▸ d

theorem denote_castTyD {m : Nat} {β : BoundCtx τ m} {a : ITm Empty Φ m} {A B : τ} (e : A = B)
    (d : IDer Φ Γ₀ β a A) : denote J M (castTyD e d) = denote J M d ≫ J.map (eqToHom (congrArg M.obj e)) := by
  subst e
  simp [castTyD]

theorem denotes_of_eq {Γ : LambdaSSA.VCtx τ} {t t' : LambdaSSA.Tm Φ} {A : τ} (e : t = t')
    {ht : LambdaSSA.Tm.HasType Γ t A} {ht' : LambdaSSA.Tm.HasType Γ t' A}
    {f : J.obj (ctxObj M Γ) ⟶ J.obj (M.obj A)} (d : Denotes J M ht f) : Denotes J M ht' f := by
  subst e
  exact d

/-- Every exactly typed native expression is the erasure of a LetCase term,
and denotes that term's arrow after the context comparison. -/
theorem readback {m : Nat} {β : BoundCtx τ m} {a : LambdaSSA.Tm Φ} (hs : a.Scoped m) {A : τ}
    (ha : LambdaSSA.Tm.HasType β.toList a A) :
    ∃ dc : LetCase.LocallyNameless.Derivation Φ Γ₀ β (CaseSSA.ofScoped a hs) A,
      Denotes J M ha (J.map (contextMap M β) ≫ LetCase.Semantics.Categorical.denote J M dc) := by
  obtain ⟨dc⟩ := LetCase.LocallyNameless.Derivation.ofHasType ((CaseSSA.ofScoped_hasType_iff hs).mpr ha)
  exact ⟨dc, denotes_of_eq J M (CaseSSA.erase_ofScoped a hs) (LambdaSSA.Acyclic.operandDenotes J M dc)⟩

theorem inject_sound {labels : Nat} (L : Fin labels → τ) :
    EmitSound (Φ := Φ) J M L (sumTy L) (fun i a => inject i a) (decSum M L) := by
  intro m β i a da
  refine ⟨injectD L i da, ?_⟩
  rw [denote_injectD, Category.assoc, ← J.map_comp, SumProofs.injVal_decSum]

theorem emitCFG_sound {blocks exits : Nat} (R : Fin blocks → τ) (L : Fin exits → τ) :
    EmitSound (Φ := Φ) J M (append R L) (Silmaril.coprod (sumTy L) (sumTy R))
      (emitCFG (blocks := blocks) (exits := exits)) (decCFG M R L) := by
  intro m β i a da
  revert da
  refine Fin.addCases (fun j da => ?_) (fun j da => ?_) i
  · have e : append R L (Fin.castAdd exits j) = R j := SSA.FiniteSum.append_left R L j
    have hem : emitCFG (blocks := blocks) (exits := exits) (Fin.castAdd exits j) a = .inr (inject j a) := by
      simp [emitCFG]
    beta_reduce
    rw [hem]
    refine ⟨IDer.inr (A := sumTy L) (injectD R j (castTyD e da)), ?_⟩
    change (denote J M (injectD R j (castTyD e da)) ≫ J.map (coprod.inr ≫ (M.coprodIso _ _).inv)) ≫
      J.map (decCFG M R L) = _
    rw [denote_injectD, denote_castTyD]
    simp only [Category.assoc, ← J.map_comp]
    congr 2
    simp only [decCFG, Iso.inv_hom_id_assoc, coprod.inr_desc]
    rw [reassoc_of% (SumProofs.injVal_decSum M R j), LambdaSSA.Semantics.Categorical.labelInject_labelMap]
    exact labelInject_eqToHom M e _ _
  · have e : append R L (Fin.natAdd blocks j) = L j := SSA.FiniteSum.append_right R L j
    have hem : emitCFG (blocks := blocks) (exits := exits) (Fin.natAdd blocks j) a = .inl (inject j a) := by
      simp [emitCFG]
    beta_reduce
    rw [hem]
    refine ⟨IDer.inl (B := sumTy R) (injectD L j (castTyD e da)), ?_⟩
    change (denote J M (injectD L j (castTyD e da)) ≫ J.map (coprod.inl ≫ (M.coprodIso _ _).inv)) ≫
      J.map (decCFG M R L) = _
    rw [denote_injectD, denote_castTyD]
    simp only [Category.assoc, ← J.map_comp]
    congr 2
    simp only [decCFG, Iso.inv_hom_id_assoc, coprod.inl_desc]
    rw [reassoc_of% (SumProofs.injVal_decSum M L j), LambdaSSA.Semantics.Categorical.labelInject_labelMap]
    exact labelInject_eqToHom M e _ _

omit [InstructionModel J M Φ] in
theorem dispF_postcomp {E T T' : V} (q : J.obj T ⟶ J.obj T') : {k : Nat} → (A : Fin k → τ) →
    (cs : (i : Fin k) → (J.obj (E ⊗ M.obj (A i)) ⟶ J.obj T)) →
    dispF M J A cs ≫ q = dispF M J A (fun i => cs i ≫ q)
  | 0, A, _ =>
      ((LambdaSSA.Acyclic.FlatLetCase.RegionValidity.tensorInitial _ _ (sumInitial M A)).isInitialObj J _).hom_ext _ _
  | _ + 1, A, cs => by
      simp only [dispF]
      rw [LetIter.Semantics.Categorical.case_postcomp, Category.assoc, Category.assoc,
        dispF_postcomp q (fun i => A i.succ) (fun i => cs i.succ)]

/-- Re-emitting every summand of a finite sum through a sound emitter decodes
to the canonical decoding of the sum. -/
theorem reemit [FreydCategory.CentralUnit J] {labels : Nat} {L : Fin labels → τ} {O : τ}
    {emit : {n : Nat} → Fin labels → ITm Empty Φ n → ITm Empty Φ n}
    {dec : M.obj O ⟶ labelObj M (List.ofFn L)} (hemit : EmitSound J M L O emit dec)
    {m : Nat} {β : BoundCtx τ m} {x : ITm Empty Φ m} (dx : IDer Φ Γ₀ β x (sumTy L)) :
    ∃ d : IDer Φ Γ₀ β (dispatch x (fun i => emit i (.bv 0))) O,
      denote J M d ≫ J.map dec = denote J M dx ≫ J.map (decSum M L) := by
  choose des hdes using fun i => hemit (β.snoc (L i)) i (.bv 0) (bvD (Φ := Φ) (Γ := Γ₀) (β := β) (A := L i))
  refine ⟨dispatchD L dx des, ?_⟩
  have harm : (fun i => (J.map (envSnocIso M Γ₀ β (L i)).hom ≫ denote J M (des i)) ≫ J.map dec) =
      (fun i => J.map (snd (envObj M Γ₀ β) (M.obj (L i)) ≫ injVal M L i ≫ decSum M L)) := by
    funext i
    have hbv : J.map (envSnocIso M Γ₀ β (L i)).hom ≫
        denote J M (bvD (Φ := Φ) (Γ := Γ₀) (β := β) (A := L i)) = J.map (snd (envObj M Γ₀ β) (M.obj (L i))) :=
      (J.map_comp _ _).symm.trans (congrArg J.map (LambdaSSA.Acyclic.FlatLetCase.Graph.envSnoc_boundVar M β _))
    rw [Category.assoc, hdes i, ← Category.assoc, hbv, ← J.map_comp, SumProofs.injVal_decSum]
  rw [denote_dispatchD, Category.assoc, dispF_postcomp J M, harm, dispF_return, J.map_comp,
    ← Category.assoc, extend_snd]

theorem encodeRegionWith_denotes [FreydCategory.CentralUnit J]
    (central : ∀ X : V, PremonoidalCategory.IsCentral
      (J.map (LetIter.ProofRelevant.Semantics.Categorical.duplicate X) ≫
        (Functor.StrongPremonoidal.tensorIso (J := J) X X).inv))
    (r : LambdaSSA.Region Φ) : ∀ {labels n : Nat} (hs : r.Scoped labels n) {L : Fin labels → τ} {O : τ}
      {emit : {n : Nat} → Fin labels → ITm Empty Φ n → ITm Empty Φ n}
      {dec : M.obj O ⟶ labelObj M (List.ofFn L)}, EmitSound J M L O emit dec →
      ∀ {β : BoundCtx τ n} (hr : LambdaSSA.Region.HasType β.toList r (List.ofFn L)),
      ∃ d : IDer Φ Γ₀ β (encodeRegionWith emit r hs) O,
        RegionDenotes J M hr (J.map (contextMap M β) ≫ denote J M d ≫ J.map dec) := by
  induction r with
  | br label arg =>
    intro labels n hs L O emit dec hemit β hr
    cases hr with
    | @br _ _ _ _ A hl ha =>
      have eqA : L ⟨label, hs.1⟩ = A :=
        Option.some.inj ((SSA.FiniteSum.at_ofFn L ⟨label, hs.1⟩).symm.trans hl)
      subst eqA
      obtain ⟨dc, hdc⟩ := readback J M hs.2 ha
      obtain ⟨de, hde⟩ := hemit β ⟨label, hs.1⟩ _ (embedD dc)
      refine ⟨de, ?_⟩
      have key : J.map (contextMap M β) ≫ denote J M de ≫ J.map dec =
          (J.map (contextMap M β) ≫ LetCase.Semantics.Categorical.denote J M dc) ≫
            J.map (labelInject M label hl) := by
        rw [hde, LambdaSSA.Acyclic.Positional.Iter.embedD_denote, Category.assoc]
      exact key ▸ RegionDenotes.br hdc
  | let₁ value body ih =>
    intro labels n hs L O emit dec hemit β hr
    cases hr with
    | @let₁ _ _ _ _ A ha hb =>
      obtain ⟨dc, hdc⟩ := readback J M hs.1 ha
      obtain ⟨db, hdb⟩ := ih hs.2 hemit (β := β.snoc A) hb
      refine ⟨.let₁ (embedD dc) db, ?_⟩
      have key : J.map (contextMap M β) ≫ denote J M (IDer.let₁ (embedD dc) db) ≫ J.map dec =
          LetIter.ProofRelevant.Semantics.Categorical.bind J
            (J.map (contextMap M β) ≫ LetCase.Semantics.Categorical.denote J M dc)
            (J.map (contextMap M (β.snoc A)) ≫ denote J M db ≫ J.map dec) := by
        rw [LambdaSSA.Acyclic.contextMap_bind]
        change J.map _ ≫ LetIter.ProofRelevant.Semantics.Categorical.bind J (denote J M (embedD dc))
          (J.map _ ≫ denote J M db) ≫ _ = _
        rw [LambdaSSA.Acyclic.Positional.Iter.embedD_denote]
        simp only [LetIter.ProofRelevant.Semantics.Categorical.bind, Category.assoc]
      exact key ▸ RegionDenotes.let₁ hdc hdb
  | let₂ value body ih =>
    intro labels n hs L O emit dec hemit β hr
    cases hr with
    | @let₂ _ _ _ _ A B ha hb =>
      obtain ⟨dc, hdc⟩ := readback J M hs.1 ha
      obtain ⟨db, hdb⟩ := ih hs.2 hemit (β := (β.snoc A).snoc B) hb
      refine ⟨.let₂ (embedD dc) db, ?_⟩
      have key : J.map (contextMap M β) ≫ denote J M (IDer.let₂ (embedD dc) db) ≫ J.map dec =
          LetIter.ProofRelevant.Semantics.Categorical.bind J
            (J.map (contextMap M β) ≫ LetCase.Semantics.Categorical.denote J M dc)
            (J.map ((𝟙 _) ⊗ₘ (M.productIso _ _).hom) ≫
              J.map (LambdaSSA.Semantics.Categorical.ctxPairIso M _ _ _).hom ≫
                J.map (contextMap M ((β.snoc A).snoc B)) ≫ denote J M db ≫ J.map dec) := by
        rw [LambdaSSA.Acyclic.contextMap_bind_pair]
        change J.map _ ≫ LetIter.ProofRelevant.Semantics.Categorical.bind J (denote J M (embedD dc))
          (J.map _ ≫ J.map _ ≫ denote J M db) ≫ _ = _
        rw [LambdaSSA.Acyclic.Positional.Iter.embedD_denote]
        simp only [LetIter.ProofRelevant.Semantics.Categorical.bind, Category.assoc]
      exact key ▸ RegionDenotes.let₂ hdc hdb
  | case discr left right ihl ihr =>
    intro labels n hs L O emit dec hemit β hr
    cases hr with
    | @case _ _ _ _ _ A B he hl hr =>
      obtain ⟨dc, hdc⟩ := readback J M hs.1 he
      obtain ⟨dl, hdl⟩ := ihl hs.2.1 hemit (β := β.snoc A) hl
      obtain ⟨dr, hdr⟩ := ihr hs.2.2 hemit (β := β.snoc B) hr
      refine ⟨.case (embedD dc) dl dr, ?_⟩
      have key : J.map (contextMap M β) ≫ denote J M (IDer.case (embedD dc) dl dr) ≫ J.map dec =
          LetIter.ProofRelevant.Semantics.Categorical.caseWithContext J
            ((J.map (contextMap M β) ≫ LetCase.Semantics.Categorical.denote J M dc) ≫
              J.map (M.coprodIso _ _).hom)
            (J.map (contextMap M (β.snoc A)) ≫ denote J M dl ≫ J.map dec)
            (J.map (contextMap M (β.snoc B)) ≫ denote J M dr ≫ J.map dec) := by
        rw [LambdaSSA.Acyclic.contextMap_case]
        change J.map _ ≫ LetIter.ProofRelevant.Semantics.Categorical.caseWithContext J
          (denote J M (embedD dc) ≫ J.map _)
          (J.map _ ≫ denote J M dl) (J.map _ ≫ denote J M dr) ≫ _ = _
        rw [LambdaSSA.Acyclic.Positional.Iter.embedD_denote, LetIter.Semantics.Categorical.case_postcomp]
        simp only [Category.assoc]
      exact key ▸ RegionDenotes.case hdc hdl hdr
  | cfg entry count blocks ihe ihb =>
    intro labels n hs L O emit dec hemit β hr
    cases hr with
    | cfg R he hb =>
      have he' : LambdaSSA.Region.HasType β.toList entry (List.ofFn (append R L)) :=
        (SSA.FiniteSum.ofFn_append R L).symm ▸ he
      have hb' : ∀ i, LambdaSSA.Region.HasType (β.snoc (R i)).toList (blocks i) (List.ofFn (append R L)) :=
        fun i => (SSA.FiniteSum.ofFn_append R L).symm ▸ hb i
      obtain ⟨dE, hE⟩ := ihe hs.1 (emitCFG_sound J M R L) he'
      choose dB hB using fun i => ihb i (hs.2 i) (emitCFG_sound J M R L) (hb' i)
      have hE' := LambdaSSA.Acyclic.FlatLetCase.Graph.regionDenotes_labels J M (SSA.FiniteSum.ofFn_append R L)
        (hr' := he) hE
      have hB' := fun i => LambdaSSA.Acyclic.FlatLetCase.Graph.regionDenotes_labels J M
        (SSA.FiniteSum.ofFn_append R L) (hr' := hb i) (hB i)
      have hX := CfgProofs.cfg_denotes_any J M he hb dE dB hE' hB' (central _)
      obtain ⟨d, hd⟩ := reemit J M hemit (encodeDispatchD dE dB)
      refine ⟨d, ?_⟩
      have key : J.map (contextMap M β) ≫ denote J M d ≫ J.map dec =
          J.map (contextMap M β) ≫ denote J M (encodeDispatchD dE dB) ≫ J.map (decSum M L) := by
        rw [hd]
      exact key ▸ hX

end RegionProofs

end Silmaril.Isotope.Morphism.SSAIter
