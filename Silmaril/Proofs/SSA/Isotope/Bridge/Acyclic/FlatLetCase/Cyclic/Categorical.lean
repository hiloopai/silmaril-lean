module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Cyclic.Categorical.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Dispatcher.Singleton.Thms
public import Silmaril.SSA.Isotope.LetIter.Categorical.Context.Naturality.Thms
public import Silmaril.SSA.Isotope.LetIter.Categorical.Case.Thms
public import Silmaril.SSA.Isotope.LetIter.Categorical.Context.Thms

/-! # Proofs: the bounded reachable cycle, categorically -/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.Cyclic

open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory
open CartesianMonoidalCategory (fst snd lift)
open LambdaSSA.Semantics.Categorical
open LambdaSSA.Semantics.Categorical.SingletonDispatcher (cfgOne collectiveOne caseWithContext_inr
  labelAppendSplit_zero labelAppendSplit_succ labelInject_payload)
open LetIter.Semantics.Categorical (TypeModel InstructionModel case_inl_context case_pre_map
  contextualLoop_fixpoint extend_map)
open LetIter.ProofRelevant.Semantics.Categorical (contextualLoop extend caseWithContext)

universe u₁ u₂ v₁ v₂ u₃

variable {V : Type u₁} {C : Type u₂} [Category.{v₁} V] [Category.{v₂} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [Iteration C] [ElgotCategory C] (J : V ⥤ C) [StrongElgotFreydCategory J]
  {τ : Type u₃} [TypeFormers τ] (M : TypeModel τ V)

section Unfold

variable {R A B D E : V}

/-- A pure environment that selects the left branch runs that branch on the selected value. -/
theorem case_map_inl_proof {R' : V} (k : R ⟶ R') (g₁ : R' ⟶ E) (g₂ : E ⟶ A ⨿ B) (x : R ⟶ A)
    (hx : k ≫ g₁ ≫ g₂ = x ≫ coprod.inl) (l : J.obj (R' ⊗ A) ⟶ J.obj D) (r : J.obj (R' ⊗ B) ⟶ J.obj D) :
    J.map k ≫ caseWithContext J (J.map g₁ ≫ J.map g₂) l r = J.map (lift k x) ≫ l := by
  rw [← case_pre_map, ← Functor.map_comp, ← Functor.map_comp, hx, Functor.map_comp, case_inl_context]
  show extend J (J.map x) ≫ _ = _
  rw [extend_map, ← Functor.map_comp_assoc]
  congr 2
  ext <;> simp

/-- A pure environment that selects the right branch runs that branch on the selected value. -/
theorem case_map_inr_proof {R' : V} (k : R ⟶ R') (g₁ : R' ⟶ E) (g₂ : E ⟶ A ⨿ B) (x : R ⟶ B)
    (hx : k ≫ g₁ ≫ g₂ = x ≫ coprod.inr) (l : J.obj (R' ⊗ A) ⟶ J.obj D) (r : J.obj (R' ⊗ B) ⟶ J.obj D) :
    J.map k ≫ caseWithContext J (J.map g₁ ≫ J.map g₂) l r = J.map (lift k x) ≫ r := by
  rw [← case_pre_map, ← Functor.map_comp, ← Functor.map_comp, hx, Functor.map_comp, caseWithContext_inr,
    extend_map, ← Functor.map_comp_assoc]
  congr 2
  ext <;> simp

/-- One real Elgot unfolding of a contextual loop whose body continues from a pure state. -/
theorem loop_step_inr_proof (f : J.obj (R ⊗ A) ⟶ J.obj (B ⨿ A)) (p s : R ⟶ A)
    (h : J.map (lift (𝟙 R) p) ≫ f = J.map s ≫ J.map coprod.inr) :
    J.map (lift (𝟙 R) p) ≫ contextualLoop J f = J.map (lift (𝟙 R) s) ≫ contextualLoop J f := by
  conv_lhs => rw [contextualLoop_fixpoint J f]
  rw [← case_pre_map, h, caseWithContext_inr, extend_map, ← Functor.map_comp_assoc,
    ← Functor.map_comp_assoc]
  congr 2
  ext <;> simp

/-- One real Elgot unfolding of a contextual loop whose body exits from a pure state. -/
theorem loop_step_inl_proof (f : J.obj (R ⊗ A) ⟶ J.obj (B ⨿ A)) (p : R ⟶ A) (s : R ⟶ B)
    (h : J.map (lift (𝟙 R) p) ≫ f = J.map s ≫ J.map coprod.inl) :
    J.map (lift (𝟙 R) p) ≫ contextualLoop J f = J.map s := by
  conv_lhs => rw [contextualLoop_fixpoint J f]
  rw [← case_pre_map, h, case_inl_context]
  show extend J (J.map s) ≫ _ = _
  rw [extend_map, ← Functor.map_comp_assoc, ← Functor.map_comp]
  congr 1
  simp

/-- A dispatcher whose entry jumps once around the loop and then exits denotes that exit. -/
theorem dispatch_two_proof (ent : J.obj R ⟶ J.obj (B ⨿ A)) (f : J.obj (R ⊗ A) ⟶ J.obj (B ⨿ A))
    (q₁ q₂ : R ⟶ A) (q₃ : R ⟶ B) (hent : ent = J.map q₁ ≫ J.map coprod.inr)
    (h₁ : J.map (lift (𝟙 R) q₁) ≫ f = J.map q₂ ≫ J.map coprod.inr)
    (h₂ : J.map (lift (𝟙 R) q₂) ≫ f = J.map q₃ ≫ J.map coprod.inl) :
    caseWithContext J ent (J.map (snd R B)) (contextualLoop J f) = J.map q₃ := by
  rw [hent, caseWithContext_inr, extend_map, loop_step_inr_proof J f q₁ q₂ h₁, loop_step_inl_proof J f q₂ q₃ h₂]

end Unfold

/-- Two real Elgot unfoldings take `loopT`'s dispatcher to its finite residual. -/
theorem dispatcher_eq_proof : dispatcher J M (τ := τ) = residual J M := by
  refine (dispatch_two_proof J _ _
    (unitV M _ ≫ coprod.inl ≫ (TypeModel.coprodIso _ _).inv ≫ labelInject M 0 (L := [tagTy τ]) rfl)
    (unitV M _ ≫ coprod.inr ≫ (TypeModel.coprodIso _ _).inv ≫ labelInject M 0 (L := [tagTy τ]) rfl)
    _ ?_ ?_ ?_).trans (Functor.map_comp _ _ _)
  · simp only [entryArrow, ← Functor.map_comp, Category.assoc, labelAppendSplit_zero]
  · rw [← Functor.map_comp_assoc]
    refine ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ J.map (labelAppendSplit M [tagTy τ] [Silmaril.unit]))
        (case_map_inl_proof J _ _ _ (unitV M _) ?_ _ _))).trans ?_
    · simp only [lookup, ctxObj]
      simp [reassoc_of% (labelInject_payload M (tagTy τ))]
    · dsimp only [ctxObj, List.cons_append, List.nil_append]
      simp only [← Functor.map_comp, Category.assoc, labelAppendSplit_zero]
      congr 1
      simp
  · rw [← Functor.map_comp_assoc]
    refine ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ J.map (labelAppendSplit M [tagTy τ] [Silmaril.unit]))
        (case_map_inr_proof J _ _ _ (unitV M _) ?_ _ _))).trans ?_
    · simp only [lookup, ctxObj]
      simp [reassoc_of% (labelInject_payload M (tagTy τ))]
    · have hs : labelInject M 1 (L := [tagTy τ, Silmaril.unit]) rfl ≫
          labelAppendSplit M [tagTy τ] [Silmaril.unit] =
          labelInject M 0 (L := [Silmaril.unit]) rfl ≫ coprod.inl :=
        labelAppendSplit_succ M (tagTy τ) (i := 0) rfl
      dsimp only [ctxObj, List.cons_append, List.nil_append]
      simp only [← Functor.map_comp, Category.assoc]
      congr 1
      simpa using hs

variable {Φ : Type} [HasTy Φ τ] [InstructionModel J M Φ]

theorem entry_denotes : RegionDenotes J M (entry_typed (Φ := Φ) (τ := τ)) (entryArrow J M) :=
  .br (.inl .unit)

theorem block_denotes : RegionDenotes J M (block_typed (Φ := Φ) (τ := τ)) (blockArrow J M) :=
  .case (.var rfl) (.br (.inr .unit)) (.br .unit)

theorem residual_denotes_proof : RegionDenotes J M (residual_typed (Φ := Φ) (τ := τ)) (residual J M) :=
  .br .unit

theorem loopT_denotes_proof : RegionDenotes J M (loopT_typed (Φ := Φ) (τ := τ)) (residual J M) :=
  dispatcher_eq_proof J M ▸ cfgOne M J (entry_denotes J M) (block_denotes J M)

omit [InstructionModel J M Φ] in
/-- Under coproduct injectivity, the typing of `loopT` fixes its row type. -/
theorem row_type (hinj : CoprodInjective τ) {R : Fin 1 → τ}
    (he : Region.HasType (Φ := Φ) ([] : VCtx τ) (.br 0 (.inl .unit)) (List.ofFn R ++ [Silmaril.unit]))
    (hb : Region.HasType (Φ := Φ) [R 0] (.case (.var 0) (.br 0 (.inr .unit)) (.br 1 .unit))
      (List.ofFn R ++ [Silmaril.unit])) :
    R = fun _ => tagTy τ := by
  cases he with
  | br h ha => cases ha with
    | inl hu =>
      cases hb with
      | case hv hl hr => cases hl with
        | br h' ha' => cases ha' with
          | inr hu' =>
            cases hu
            cases hu'
            simp only [List.ofFn_succ, List.ofFn_zero, List.cons_append, List.nil_append] at h h'
            have hB := (hinj (Option.some.inj (h.symm.trans h'))).2
            funext i
            rw [Fin.fin_one_eq_zero i, Option.some.inj h, hB]

theorem entry_unique (hinj : CoprodInjective τ) {f : J.obj (ctxObj M ([] : VCtx τ)) ⟶ J.obj (labelObj M [tagTy τ, Silmaril.unit])}
    (d : RegionDenotes J M (entry_typed (Φ := Φ) (τ := τ)) f) : f = entryArrow J M := by
  cases d with
  | br d => cases d with
    | inl d =>
      cases d
      rename_i B h
      obtain rfl : Silmaril.unit = B := (hinj (Option.some.inj h)).2
      rfl

theorem block_unique (hinj : CoprodInjective τ) {f : J.obj (ctxObj M [tagTy τ]) ⟶ J.obj (labelObj M [tagTy τ, Silmaril.unit])}
    (d : RegionDenotes J M (block_typed (Φ := Φ) (τ := τ)) f) : f = blockArrow J M := by
  cases d with
  | case de dl dr =>
    cases de
    cases dl with
    | br d => cases d with
      | inr d => cases d; cases dr with
        | br d =>
          cases d
          rename_i X Y hv A hl _
          obtain ⟨rfl, rfl⟩ := hinj (Option.some.inj hv)
          obtain rfl : Silmaril.unit = A := (hinj (Option.some.inj hl)).1
          rfl

theorem residual_unique_proof {f : J.obj (ctxObj M ([] : VCtx τ)) ⟶ J.obj (labelObj M [Silmaril.unit])}
    (d : RegionDenotes J M (residual_typed (Φ := Φ) (τ := τ)) f) : f = residual J M := by
  cases d with
  | br d => cases d; rfl

theorem loopT_unique_proof (hinj : CoprodInjective τ) {f : J.obj (ctxObj M ([] : VCtx τ)) ⟶ J.obj (labelObj M [Silmaril.unit])}
    (d : RegionDenotes J M (loopT_typed (Φ := Φ) (τ := τ)) f) : f = residual J M := by
  cases d with
  | cfg he hb de db dc =>
    obtain rfl := row_type hinj he (hb 0)
    have norm := collectiveOne M J dc
    rw [block_unique J M hinj (db 0)] at norm
    rw [MonoidalCategory.id_tensorHom, ← Category.assoc (J.map (ctxObj M ([] : VCtx τ) ◁ _))]
    refine Eq.trans (congrArg (fun b => caseWithContext J (_ ≫ J.map (labelAppendSplit M [tagTy τ] [Silmaril.unit]))
      (J.map (snd (ctxObj M ([] : VCtx τ)) (labelObj M [Silmaril.unit])))
      (contextualLoop J (b ≫ J.map (labelAppendSplit M [tagTy τ] [Silmaril.unit])))) norm) ?_
    obtain rfl := entry_unique J M hinj de
    exact (congrArg (fun b => caseWithContext J _ _ (contextualLoop J b)) (Category.assoc _ _ _)).trans
      (dispatcher_eq_proof J M)

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.Cyclic
