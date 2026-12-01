module

public import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedLetComposition
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.Model.Readback.LetComposition.Cfg.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithCaseReturns.BinaryFold.WithTripling.WithComputedCalls.WithUnaryReturns.TableReadback.Dispatcher.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.SingletonReification.PackedBody.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Packing.Roundtrip.Labels.Thms
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.JoinedInputPacking

/-! # Packed local CFGs at arbitrary captures and ordered exits -/

public section

namespace Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedCfgComposition

open Silmaril Silmaril.Isotope.LambdaSSA Silmaril.Isotope.LambdaSSA.Region
open Silmaril.DeBruijn (lift)
open Paper.WithCaseReturns.BinaryFold.WithTripling.WithComputedCalls.WithUnaryReturns.TableReadback
  (carryExit entry_route orderedRow dispatcherRep emptyDispatchRep packedReadbackRep)
open Paper.Extension.Singleton.ValueCoproducts (exactCopair)
open Paper.Extension.Singleton.Generation (Generated exactCopair_ofRegion generated_distributor)
open CfgEta.TypeCategory.Retained (distributorRegion_typed)
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.LetComposition
  (routed packedExitArg_branchValue routed_valueFamily routedArm_typed localExits tableEntry tableBlock
    cfgRoute cfgRoute_typed cfgRowIndex cfgRowIndex_get cfgRow_typed orderedDispatch cfgEntryStep cfgRowStep)

universe u v w

variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ]

section Syntax

/-- The exit-tagging continuation of `packExits`. -/
abbrev tagExits : Nat → Region Φ := fun i => .br 0 (packedExitArg i (.var 0))

theorem liftLSubstN_lt (σ : Nat → Region Φ) {k i : Nat} (h : i < k) :
    liftLSubstN k σ i = labelId i := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    cases i with
    | zero => rfl
    | succ i =>
      change (liftLSubstN k σ i).renameLabels Nat.succ = _
      rw [ih (by omega)]
      rfl

theorem liftLSubstN_tag (k m : Nat) :
    liftLSubstN k (tagExits (Φ := Φ)) (k + m) = .br k (packedExitArg m (.var 0)) := by
  induction k with
  | zero => rw [Nat.zero_add]; rfl
  | succ k ih =>
    rw [Nat.succ_add]
    change (liftLSubstN k tagExits (k + m)).renameLabels Nat.succ = _
    rw [ih]
    rfl

/-- Routing an outer tag after keeping the local labels is the ordered return-or-repeat target. -/
theorem compLSubst_carry (c k j : Nat) :
    compLSubst (liftLSubstN k (tagExits (Φ := Φ))) (carryExit c k) j = routed (.var (c + 1)) k j := by
  by_cases h : j < k
  · have e : compLSubst (liftLSubstN k (tagExits (Φ := Φ))) (carryExit c k) j =
        compLSubst labelId (carryExit c k) j := by
      change (liftLSubstN k tagExits j).lsubst _ = (labelId j).lsubst _
      rw [liftLSubstN_lt _ h]
    rw [e, compLSubst_id_left]
    simp [carryExit, routed, h]
  · obtain ⟨m, rfl⟩ : ∃ m, j = k + m := ⟨j - k, by omega⟩
    change (liftLSubstN k tagExits (k + m)).lsubst _ = _
    rw [liftLSubstN_tag]
    have hk : carryExit c k k = (.br 0 (.inl (.var 0)) : Region Φ) := by
      simp [carryExit]
    simp only [Region.lsubst, Region.liftLSubstVars, hk, routed, h, ite_false, Nat.add_sub_cancel_left]
    rfl

/-- Constant continuation families that read only their payload commute with
weakening, even after preserving a prefix of local labels. -/
theorem liftLSubstVars_liftLSubstN {D : τ} {L : LCtx τ} {U : Region Φ} (hU : HasType [D] U L) (k : Nat) :
    liftLSubstVars (liftLSubstN k (fun _ => U)) = liftLSubstN k (fun _ => U) := by
  induction k with
  | zero =>
    funext ℓ
    exact PackedLetComposition.fixed_renameVars hU rfl
  | succ k ih =>
    funext ℓ
    cases ℓ with
    | zero => rfl
    | succ ℓ =>
      change ((liftLSubstN k (fun _ => U) ℓ).renameLabels Nat.succ).renameVars (lift Nat.succ) =
        (liftLSubstN k (fun _ => U) ℓ).renameLabels Nat.succ
      rw [Region.renameVars_renameLabels]
      exact congrArg (Region.renameLabels Nat.succ) (congrFun ih ℓ)

omit [TypeFormers τ] [HasTy Φ τ] in
/-- Destructuring a record does not depend on the type of its newest field. -/
theorem packInputsDestructure_cons (r : Region Φ) (A B : τ) (Γ : VCtx τ) :
    r.packInputsDestructure (A :: Γ) = r.packInputsDestructure (B :: Γ) := by
  have hf : InputDestructure.field (A :: Γ) = InputDestructure.field (B :: Γ) := by
    funext i
    cases i <;> rfl
  unfold packInputsDestructure
  rw [hf]
  rfl

/-- Supplying the constructor input pair keeps value branches at any exit list. -/
theorem applyPacked_valueBranches {X A : τ} {K : LCtx τ} {q : Region Φ}
    (hq : ValueBranches [Silmaril.product X A] q K) :
    ValueBranches [A, X] (Paper.PackedBody.applyPacked q) K :=
  hq.substVars (fun i B hi => by
    cases i with
    | zero => cases Option.some.inj hi; exact .pair (.var (i := 1) rfl) (.var (i := 0) rfl)
    | succ i => simp [At] at hi)

omit [TypeFormers τ] [HasTy Φ τ] in
theorem packedExitArg_subst (j : Nat) (a : Tm Φ) (σ : Nat → Tm Φ) :
    (packedExitArg j a).subst σ = packedExitArg j (a.subst σ) := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg Tm.inr ih

omit [TypeFormers τ] [HasTy Φ τ] in
theorem packedExitArg_rename (j : Nat) (a : Tm Φ) (ρ : Nat → Nat) :
    (packedExitArg j a).rename ρ = packedExitArg j (a.rename ρ) := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg Tm.inr ih

omit [TypeFormers τ] [HasTy Φ τ] in
theorem routed_substVars (t : Tm Φ) (k j : Nat) {σ : Nat → Tm Φ} (h : σ 0 = .var 0) :
    (routed t k j).substVars σ = routed (t.subst σ) k j := by
  unfold routed
  split <;> simp only [Region.substVars, Tm.subst, packedExitArg_subst, h]

end Syntax

section Equivalence

variable {Seed : VCtx τ → Region Φ → Region Φ → LCtx τ → Prop}

/-- Pointwise equivalent outward continuations stay equivalent after a prefix
of local labels is preserved. -/
theorem equiv_liftN {Δ : VCtx τ} {L K : LCtx τ} {σ υ : Nat → Region Φ}
    (h : ∀ ⦃i A⦄, At L i A → Paper.Extension.Eqv Seed (A :: Δ) (σ i) (υ i) K) (Rl : LCtx τ) :
    ∀ ⦃i A⦄, At (Rl ++ L) i A →
      Paper.Extension.Eqv Seed (A :: Δ) (liftLSubstN Rl.length σ i) (liftLSubstN Rl.length υ i) (Rl ++ K) := by
  induction Rl with
  | nil => exact h
  | cons X Rl ih =>
    intro i A hi
    cases i with
    | zero =>
      cases Option.some.inj hi
      exact Paper.Extension.Eqv.refl (.br rfl (.var rfl))
    | succ i => exact (ih hi).renameLabels (fun _ _ h => h)

omit [HasTy Φ τ] in
theorem unpack_substVars_consSubst (q : Region Φ) (t : Tm Φ) :
    ((q.renameVars (lift (lift Nat.succ))).substVars (Tm.liftSubstN 2 (Tm.singleSubst (.pair t (.var 0))))).substVars
        (Tm.consSubst (.var 0) (Tm.singleSubst t)) = q.substVars (Tm.consSubst (.var 0) (Tm.singleSubst t)) := by
  rw [Region.substVars_renameVars, Region.substVars_comp]
  congr 1
  funext i
  match i with
  | 0 => rfl
  | 1 => rfl
  | i + 2 => rfl

set_option backward.isDefEq.respectTransparency false in
/-- On a retained capture and an ordered tag, the captured dispatcher of
destructured rows reduces by β to the selected row. -/
theorem dispatch_beta (X D : τ) {Δ : VCtx τ} {A : τ} {t : Tm Φ} (ht : Tm.BranchValue (A :: Δ) t X) :
    ∀ (M : LCtx τ) (f : Nat → Region Φ) (hf : ∀ i : Fin M.length, ValueBranches [M.get i, X] (f i) [D])
      {j : Nat}, At M j A →
      Paper.Extension.Eqv Seed (A :: Δ)
        ((dispatcherRep X M (fun i => ⟨Paper.RetainedLet.unpackBody (f i),
          Paper.RetainedLet.unpackBody_typed (hf i)⟩)).val.substVars
            (Tm.singleSubst (.pair t (packedExitArg j (.var 0)))))
        ((f j).substVars (Tm.consSubst (.var 0) (Tm.singleSubst t))) [D] := by
  intro M
  induction M with
  | nil => intro f hf j hj; simp [At] at hj
  | cons B M ih =>
    intro f hf j hj
    let rows : ∀ i : Fin (B :: M).length, {r : Region Φ // ValueBranches [Silmaril.product X ((B :: M).get i)] r [D]} :=
      fun i => ⟨Paper.RetainedLet.unpackBody (f i), Paper.RetainedLet.unpackBody_typed (hf i)⟩
    have hrow := (rows 0).property
    have hrest := (dispatcherRep X M (fun i => rows i.succ)).property
    have hC := CfgEta.TypeCategory.caseValueBranches hrow hrest
    let C : Region Φ := .case (.var 0) ((rows 0).val.renameVars (lift Nat.succ))
      ((dispatcherRep X M (fun i => rows i.succ)).val.renameVars (lift Nat.succ))
    let E := packedExitType (B :: M)
    have htag : Tm.BranchValue (A :: Δ) (packedExitArg j (.var 0) : Tm Φ) E :=
      packedExitArg_branchValue hj (.var (i := 0) rfl)
    have e₀ : (dispatcherRep X (B :: M) rows).val.substVars (Tm.singleSubst (.pair t (packedExitArg j (.var 0)))) =
        (Region.let₂ (.pair t (packedExitArg j (.var 0)))
          (.case (.var 0) (.br 0 (.inl (.pair (.var 2) (.var 0)))) (.br 0 (.inr (.pair (.var 2) (.var 0)))))).lsubst
            (fun _ => C) := by
      change ((CfgEta.TypeCategory.Retained.distributorRegion : Region Φ).lsubst
        (fun _ => C.renameVars (lift Nat.succ))).substVars _ = _
      rw [Region.substVars_lsubst]
      congr 1
      funext i
      change ((C.renameVars (lift Nat.succ)).substVars _) = C
      rw [PackedLetComposition.fixed_renameVars hC.hasType rfl]
      exact hC.hasType.substVars_singleton_fixed rfl
    rw [e₀]
    have hbody : HasType (E :: X :: A :: Δ)
        (.case (.var 0) (.br 0 (.inl (.pair (.var 2) (.var 0)))) (.br 0 (.inr (.pair (.var 2) (.var 0)))) : Region Φ)
        [Silmaril.coprod (Silmaril.product X B) (Silmaril.product X (packedExitType M))] :=
      .case (.var (i := 0) rfl) (.br rfl (.inl (.pair (.var (i := 2) rfl) (.var (i := 0) rfl))))
        (.br rfl (.inr (.pair (.var (i := 2) rfl) (.var (i := 0) rfl))))
    have β := Paper.Eqv.productBeta (.let₂Beta ht htag hbody)
    have hσ : LSubst.HasType (A :: Δ) [Silmaril.coprod (Silmaril.product X B) (Silmaril.product X (packedExitType M))]
        [D] (fun _ => C) := by
      intro i Y hi
      cases i with
      | zero => cases Option.some.inj hi; exact PackedLetComposition.head_typed hC.hasType
      | succ i => simp [At] at hi
    have et : (t.rename Nat.succ).subst (Tm.singleSubst (.var 0)) = t := by
      rw [Tm.subst_rename]
      exact Tm.subst_var t
    have hDist : ValueBranches (A :: Δ) (Region.let₂ (.pair t (packedExitArg j (.var 0)))
        (.case (.var 0) (.br 0 (.inl (.pair (.var 2) (.var 0)))) (.br 0 (.inr (.pair (.var 2) (.var 0))))) : Region Φ)
        [Silmaril.coprod (Silmaril.product X B) (Silmaril.product X (packedExitType M))] :=
      .let₂ (Tm.BranchValue.pair ht htag).hasType (.case (.var (i := 0) rfl)
        (.br rfl (.inl (.pair (.var (i := 2) rfl) (.var (i := 0) rfl))))
        (.br rfl (.inr (.pair (.var (i := 2) rfl) (.var (i := 0) rfl)))))
    cases j with
    | zero =>
      have hBA : B = A := Option.some.inj hj
      subst hBA
      have ht₁ : Tm.BranchValue (B :: B :: Δ) (t.rename Nat.succ) X :=
        PackedLetComposition.branchValue_rename ht (Ren.wk _ _)
      have hl : HasType (B :: B :: Δ) (.br 0 (.inl (.pair (t.rename Nat.succ) (.var 0))) : Region Φ)
          [Silmaril.coprod (Silmaril.product X B) (Silmaril.product X (packedExitType M))] :=
        .br rfl (.inl (.pair ht₁.hasType (.var (i := 0) rfl)))
      have hr : HasType (packedExitType M :: B :: Δ) (.br 0 (.inr (.pair (t.rename Nat.succ) (.var 0))) : Region Φ)
          [Silmaril.coprod (Silmaril.product X B) (Silmaril.product X (packedExitType M))] :=
        .br rfl (.inr (.pair (PackedLetComposition.branchValue_rename ht (Ren.wk _ _)).hasType (.var (i := 0) rfl)))
      have d : Paper.Extension.Eqv Seed (B :: Δ) (Region.let₂ (.pair t (packedExitArg 0 (.var 0)))
          (.case (.var 0) (.br 0 (.inl (.pair (.var 2) (.var 0)))) (.br 0 (.inr (.pair (.var 2) (.var 0))))))
          (.br 0 (.inl (.pair t (.var 0))))
          [Silmaril.coprod (Silmaril.product X B) (Silmaril.product X (packedExitType M))] := by
        refine (Paper.Extension.Eqv.paper β).trans ?_
        refine (Paper.Extension.Eqv.paper (.cfgEta (.native (.base (.caseInl (.var (i := 0) rfl) hl hr))))).trans ?_
        refine (Paper.Extension.Eqv.paper (.cfgEta (.native (.letValue (.var (i := 0) rfl) hl)))).trans ?_
        change Paper.Extension.Eqv Seed (B :: Δ)
          (.br 0 (.inl (.pair ((t.rename Nat.succ).subst (Tm.singleSubst (.var 0))) (.var 0)))) _ _
        rw [et]
        exact Paper.Extension.Eqv.refl (.br rfl (.inl (.pair ht.hasType (.var (i := 0) rfl))))
      refine (Paper.Extension.Eqv.lsubstPost d hDist (.br rfl (.inl (.pair ht (.var (i := 0) rfl)))) hσ).trans ?_
      change Paper.Extension.Eqv Seed (B :: Δ) (.case (.inl (.pair t (.var 0)))
        (((rows 0).val.renameVars (lift Nat.succ)).substVars (Tm.liftSubst (Tm.singleSubst (.inl (.pair t (.var 0))))))
        (((dispatcherRep X M (fun i => rows i.succ)).val.renameVars (lift Nat.succ)).substVars
          (Tm.liftSubst (Tm.singleSubst (.inl (.pair t (.var 0))))))) _ _
      rw [PackedLetComposition.fixed_renameVars hrow.hasType rfl,
        PackedLetComposition.fixed_renameVars hrest.hasType rfl,
        hrow.hasType.substVars_singleton_fixed (θ := Tm.liftSubst _) rfl,
        hrest.hasType.substVars_singleton_fixed (θ := Tm.liftSubst _) rfl]
      have hp : Tm.BranchValue (B :: Δ) (.pair t (.var 0) : Tm Φ) (Silmaril.product X B) := .pair ht (.var (i := 0) rfl)
      refine (Paper.Extension.Eqv.paper (.cfgEta (.native (.base (.caseInl hp.hasType
        (PackedLetComposition.head_typed hrow.hasType) (PackedLetComposition.head_typed hrest.hasType)))))).trans ?_
      refine (Paper.Extension.Eqv.paper (.cfgEta (.native (.letValue hp
        (PackedLetComposition.head_typed hrow.hasType))))).trans ?_
      have hθ : Tm.Subst.HasType [Silmaril.product X B] (B :: Δ) (Tm.singleSubst (.pair t (.var 0) : Tm Φ)) := by
        intro i Y hi
        cases i with
        | zero => cases Option.some.inj hi; exact hp.hasType
        | succ i => simp [At] at hi
      have hren : Ren [B, X] [B, X, Silmaril.product X B] (lift (lift Nat.succ)) := by
        intro i Y hi
        match i, hi with
        | 0, hi => exact hi
        | 1, hi => exact hi
      have hbody₂ := ((hf ⟨0, Nat.zero_lt_succ _⟩).hasType.renameVars hren).substVars ((hθ.lift X).lift B)
      have β₂ := Paper.Eqv.productBeta (.let₂Beta ht (.var (i := 0) rfl) hbody₂)
      refine (Paper.Extension.Eqv.paper β₂).trans ?_
      change Paper.Extension.Eqv Seed (B :: Δ) ((((f 0).renameVars (lift (lift Nat.succ))).substVars
        (Tm.liftSubstN 2 (Tm.singleSubst (.pair t (.var 0))))).substVars
          (Tm.consSubst (.var 0) (Tm.singleSubst t))) _ _
      rw [unpack_substVars_consSubst]
      exact Paper.Extension.Eqv.refl ((hf ⟨0, Nat.zero_lt_succ _⟩).hasType.substVars (fun i Y hi => by
        match i, hi with
        | 0, hi => exact .var hi
        | 1, hi => cases Option.some.inj hi; exact ht.hasType))
    | succ j =>
      have hj' : At M j A := hj
      have htag' : Tm.BranchValue (A :: Δ) (packedExitArg j (.var 0) : Tm Φ) (packedExitType M) :=
        packedExitArg_branchValue hj' (.var (i := 0) rfl)
      have ht₁ : Tm.BranchValue (packedExitType M :: A :: Δ) (t.rename Nat.succ) X :=
        PackedLetComposition.branchValue_rename ht (Ren.wk _ _)
      have hl : HasType (B :: A :: Δ) (.br 0 (.inl (.pair (t.rename Nat.succ) (.var 0))) : Region Φ)
          [Silmaril.coprod (Silmaril.product X B) (Silmaril.product X (packedExitType M))] :=
        .br rfl (.inl (.pair (PackedLetComposition.branchValue_rename ht (Ren.wk _ _)).hasType (.var (i := 0) rfl)))
      have hr : HasType (packedExitType M :: A :: Δ) (.br 0 (.inr (.pair (t.rename Nat.succ) (.var 0))) : Region Φ)
          [Silmaril.coprod (Silmaril.product X B) (Silmaril.product X (packedExitType M))] :=
        .br rfl (.inr (.pair ht₁.hasType (.var (i := 0) rfl)))
      have et' : (t.rename Nat.succ).subst (Tm.singleSubst (packedExitArg j (.var 0))) = t := by
        rw [Tm.subst_rename]
        exact Tm.subst_var t
      have d : Paper.Extension.Eqv Seed (A :: Δ) (Region.let₂ (.pair t (packedExitArg (j + 1) (.var 0)))
          (.case (.var 0) (.br 0 (.inl (.pair (.var 2) (.var 0)))) (.br 0 (.inr (.pair (.var 2) (.var 0))))))
          (.br 0 (.inr (.pair t (packedExitArg j (.var 0)))))
          [Silmaril.coprod (Silmaril.product X B) (Silmaril.product X (packedExitType M))] := by
        refine (Paper.Extension.Eqv.paper β).trans ?_
        refine (Paper.Extension.Eqv.paper (.cfgEta (.native (.base (.caseInr htag'.hasType hl hr))))).trans ?_
        refine (Paper.Extension.Eqv.paper (.cfgEta (.native (.letValue htag' hr)))).trans ?_
        change Paper.Extension.Eqv Seed (A :: Δ)
          (.br 0 (.inr (.pair ((t.rename Nat.succ).subst (Tm.singleSubst (packedExitArg j (.var 0))))
            (packedExitArg j (.var 0))))) _ _
        rw [et']
        exact Paper.Extension.Eqv.refl (.br rfl (.inr (.pair ht.hasType htag'.hasType)))
      refine (Paper.Extension.Eqv.lsubstPost d hDist (.br rfl (.inr (.pair ht htag'))) hσ).trans ?_
      change Paper.Extension.Eqv Seed (A :: Δ) (.case (.inr (.pair t (packedExitArg j (.var 0))))
        (((rows 0).val.renameVars (lift Nat.succ)).substVars
          (Tm.liftSubst (Tm.singleSubst (.inr (.pair t (packedExitArg j (.var 0)))))))
        (((dispatcherRep X M (fun i => rows i.succ)).val.renameVars (lift Nat.succ)).substVars
          (Tm.liftSubst (Tm.singleSubst (.inr (.pair t (packedExitArg j (.var 0)))))))) _ _
      rw [PackedLetComposition.fixed_renameVars hrow.hasType rfl,
        PackedLetComposition.fixed_renameVars hrest.hasType rfl,
        hrow.hasType.substVars_singleton_fixed (θ := Tm.liftSubst _) rfl,
        hrest.hasType.substVars_singleton_fixed (θ := Tm.liftSubst _) rfl]
      have hp : Tm.BranchValue (A :: Δ) (.pair t (packedExitArg j (.var 0)) : Tm Φ)
          (Silmaril.product X (packedExitType M)) := .pair ht htag'
      refine (Paper.Extension.Eqv.paper (.cfgEta (.native (.base (.caseInr hp.hasType
        (PackedLetComposition.head_typed hrow.hasType) (PackedLetComposition.head_typed hrest.hasType)))))).trans ?_
      refine (Paper.Extension.Eqv.paper (.cfgEta (.native (.letValue hp
        (PackedLetComposition.head_typed hrest.hasType))))).trans ?_
      exact ih (fun n => f (n + 1)) (fun i => hf i.succ) hj'

end Equivalence

section Presented

open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity
  (Presentation)
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure
  (unpacked)
open Paper.Extension.Singleton (ofRegion ofRegion_eq_iff packedBoundArrow)
open PackedLetComposition
open CategoryTheory

variable {ε : Type w} [HasEff Φ ε] {pe : ε} (p : Presentation (τ := τ) (Φ := Φ) pe)

set_option hygiene false in
local notation "S" => p.Eqv
set_option hygiene false in
local notation "J" => Paper.Extension.Eqv (fun Γ r s L => p.seed Γ r s L ∨ p.Eqv Γ r s L)

variable {Γ : VCtx τ} {L : LCtx τ} {n : Nat} {R : Fin (n + 1) → τ} {e : Region Φ}
  {b : Fin (n + 1) → Region Φ}

theorem localExits_valueFamily (Δ : VCtx τ) (R : Fin (n + 1) → τ) (L : LCtx τ) :
    LSubst.ValueFamily Δ (List.ofFn R ++ L) (List.ofFn R ++ [packedExitType L]) (localExits (Φ := Φ) n) := by
  have h := (packExits_valueFamily (Φ := Φ) Δ L).append (List.ofFn R)
  rwa [List.length_ofFn] at h

theorem tableEntry_typed (he : HasType Γ e (List.ofFn R ++ L)) :
    ValueBranches [packedInputType Γ] (tableEntry Γ n e) (List.ofFn R ++ [packedExitType L]) :=
  he.bindBranchArguments.packInputsDestructure.lsubst (localExits_valueFamily _ R L)

theorem tableBlock_typed (hb : ∀ i, HasType (R i :: Γ) (b i) (List.ofFn R ++ L)) (i : Fin (n + 1)) :
    ValueBranches [R i, packedInputType Γ] (tableBlock Γ n (R i) (b i)) (List.ofFn R ++ [packedExitType L]) :=
  (applyPacked_valueBranches (hb i).bindBranchArguments.packInputsDestructure).lsubst
    (localExits_valueFamily _ R L)

/-- The local table at the packed input with the tagged outer exit. -/
theorem table_typed (he : HasType Γ e (List.ofFn R ++ L)) (hb : ∀ i, HasType (R i :: Γ) (b i) (List.ofFn R ++ L)) :
    ValueBranches [packedInputType Γ] (.cfg (tableEntry Γ n e) (n + 1) (fun i => tableBlock Γ n (R i) (b i)))
      [packedExitType L] :=
  .cfg R (tableEntry_typed he) (tableBlock_typed hb)

/-- Tagging the outer exits and decoding them again is pointwise the identity
continuation at every ordered label, in any capture. -/
theorem roundtrip (Δ : VCtx τ) (R : Fin (n + 1) → τ) (L : LCtx τ) :
    ∀ ⦃j A⦄, At (List.ofFn R ++ L) j A →
      J (A :: Δ) (compLSubst (localExits n) (liftLSubstN (n + 1) (fun _ => (unpackExits L : Region Φ))) j)
        (labelId j) (List.ofFn R ++ L) := by
  intro j A hj
  rw [compLSubst_liftN]
  have h := equiv_liftN (Seed := fun Γ r s L => p.seed Γ r s L ∨ p.Eqv Γ r s L)
    (fun _ _ hi => Paper.Extension.Eqv.paper (.cfgEta (.native (unpack_packExits_pointwise Δ L hi))))
    (List.ofFn R) hj
  rw [List.length_ofFn, liftLSubstN_labelId] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- A nonempty local CFG at an arbitrary capture and ordered exit list packs to
its local table: the destructured entry and rows keep the local labels and
tag only the outer exits. -/
theorem pack_cfg_table (he : HasType Γ e (List.ofFn R ++ L))
    (hb : ∀ i, HasType (R i :: Γ) (b i) (List.ofFn R ++ L)) :
    packedBoundArrow S (HasType.cfg R he hb) = ofRegion S (table_typed he hb) := by
  apply pack_eq_of_unpacked p
  have hU : HasType [packedExitType L] (unpackExits L : Region Φ) L := unpackExits_hasType [] L
  let U : Nat → Region Φ := fun _ => unpackExits L
  let θ : Nat → Tm Φ := Tm.singleSubst (packedInputValue Γ)
  change J Γ (.cfg e (n + 1) b) (.cfg (((tableEntry Γ n e).lsubst (liftLSubstN (n + 1) U)).substVars θ) (n + 1)
    (fun i => ((tableBlock Γ n (R i) (b i)).lsubst (liftLSubstVars (liftLSubstN (n + 1) U))).substVars
      (Tm.liftSubst θ))) L
  refine .cfg R ?_ (fun i => ?_)
  · have hE := he.bindBranchArguments.packInputsDestructure
    have h₁ := Paper.Extension.Eqv.lsubstCongr hE (roundtrip p [packedInputType Γ] R L)
    rw [lsubst_labelId] at h₁
    have h₂ := (JoinedInputPacking.unpack_congr h₁).trans
      ((JoinedInputPacking.unpack_pack he.bindBranchArguments.hasType).trans (bound p he).symm)
    unfold tableEntry
    rw [Region.lsubst_comp]
    exact h₂.symm
  · have hB := (hb i).bindBranchArguments.packInputsDestructure
    unfold tableBlock
    rw [liftLSubstVars_liftLSubstN hU, Region.lsubst_comp, Region.substVars_lsubst]
    have eB : (Paper.PackedBody.applyPacked ((b i).bindBranchArguments.packInputsDestructure (R i :: Γ))).substVars
        (Tm.liftSubst θ) = ((b i).bindBranchArguments.packInputsDestructure (R i :: Γ)).unpackInputs (R i :: Γ) := by
      unfold Paper.PackedBody.applyPacked unpackInputs
      rw [Region.substVars_comp, singleton_substVars hB.hasType, singleton_substVars hB.hasType (Tm.singleSubst _)]
      rfl
    rw [eB]
    have hθ : ∀ A, ∀ ⦃v : Nat⦄ ⦃B : τ⦄, At (A :: R i :: [packedInputType Γ]) v B →
        Tm.BranchValue (A :: R i :: Γ) (Tm.liftSubst (Tm.liftSubst θ) v) B := by
      intro A v B hv
      match v, hv with
      | 0, hv => exact .var hv
      | 1, hv => exact .var hv
      | 2, hv =>
        cases Option.some.inj hv
        exact branchValue_rename (branchValue_rename (packedInputValue_branchValue Γ) (Ren.wk Γ (R i)))
          (Ren.wk (R i :: Γ) A)
    have pointwise : ∀ ⦃j A⦄, At (List.ofFn R ++ L) j A →
        J (A :: R i :: Γ) (mapLSubstVars (Tm.liftSubst θ) (compLSubst (localExits n) (liftLSubstN (n + 1) U)) j)
          (labelId j) (List.ofFn R ++ L) := fun j A hj =>
      (roundtrip p (R i :: [packedInputType Γ]) R L hj).substVars (hθ A)
    have h₁ := Paper.Extension.Eqv.lsubstCongr (JoinedInputPacking.unpack_valueBranches hB) pointwise
    rw [lsubst_labelId] at h₁
    exact (h₁.trans ((JoinedInputPacking.unpack_pack (hb i).bindBranchArguments.hasType).trans
      (bound p (hb i)).symm)).symm

/-- The table seed of the opt-in closure identifies the local table with its
one-label readback around the ordered captured dispatcher. -/
theorem table_eq_readback (he : HasType Γ e (List.ofFn R ++ L))
    (hb : ∀ i, HasType (R i :: Γ) (b i) (List.ofFn R ++ L)) :
    ofRegion S (table_typed he hb) =
      ofRegion S (packedReadbackRep R (tableEntry_typed he) (tableBlock_typed hb)).property := by
  have hc := table_typed he hb
  have hr := (packedReadbackRep R (tableEntry_typed he) (tableBlock_typed hb)).property
  exact (ofRegion_eq_iff S hc hr).2 (.extra hc.hasType hr.hasType (toLeast p
    (.extra hc.hasType hr.hasType (Or.inl (p.includesJoined
      (Or.inl (Or.inl (Or.inr (.table R (tableEntry_typed he) (tableBlock_typed hb))))))))))

set_option backward.isDefEq.respectTransparency false in
theorem dispatcherRep_eq (X D : τ) (K : LCtx τ)
    (rows : ∀ i : Fin K.length, {r : Region Φ // ValueBranches [Silmaril.product X (K.get i)] r [D]}) :
    ofRegion S (dispatcherRep X K rows).property = orderedDispatch S X D K (fun i => ofRegion S (rows i).property) := by
  induction K with
  | nil =>
    change ofRegion S (CfgEta.TypeCategory.seqValueBranches (CfgEta.TypeCategory.productSndBranches X Silmaril.empty)
      (emptyDispatchRep D).property) = _
    rw [ofRegion_seq p _ (emptyDispatchRep D).property]
    exact congrArg _ ((Paper.Extension.Singleton.emptyIsInitial S).hom_ext _ _)
  | cons A K ih =>
    change ofRegion S (CfgEta.TypeCategory.seqValueBranches (distributorRegion_typed X A (packedExitType K))
      (CfgEta.TypeCategory.caseValueBranches (rows 0).property (dispatcherRep X K (fun i => rows i.succ)).property)) = _
    rw [ofRegion_seq p _ (CfgEta.TypeCategory.caseValueBranches (rows 0).property
      (dispatcherRep X K (fun i => rows i.succ)).property),
      ← exactCopair_ofRegion S (rows 0).property (dispatcherRep X K (fun i => rows i.succ)).property, ih]
    rfl

theorem generated_orderedDispatch (X D : τ) (K : LCtx τ)
    (rows : ∀ i : Fin K.length, Paper.Extension.Singleton.ofType S (Silmaril.product X (K.get i)) ⟶
      Paper.Extension.Singleton.ofType S D) (g : ∀ i, Generated S (rows i)) :
    Generated S (orderedDispatch S X D K rows) := by
  induction K with
  | nil => exact .comp (.snd _ _) (.initial _)
  | cons A K ih => exact .comp (generated_distributor S _ _ _) (.copair (g _) (ih _ (fun i => g i.succ)))

set_option backward.isDefEq.respectTransparency false in
/-- The readback runs the routed entry, returns its outer tag, and iterates
the ordered captured dispatcher on the retained repeat state. -/
theorem readback_eq {X D : τ} {E : Region Φ} {B : Fin (n + 1) → Region Φ}
    (hE : ValueBranches [X] E (List.ofFn R ++ [D])) (hB : ∀ i, ValueBranches [R i, X] (B i) (List.ofFn R ++ [D])) :
    ofRegion S (packedReadbackRep R hE hB).property =
      ofRegion S (entry_route R hE) ≫ exactCopair S (𝟙 _) (Paper.Extension.Singleton.iterateSum S
        (orderedDispatch S X _ (List.ofFn R) (fun i => ofRegion S (orderedRow R hB i).property))) := by
  let d := dispatcherRep X (List.ofFn R) (orderedRow R hB)
  change ofRegion S (CfgEta.TypeCategory.seqValueBranches (entry_route R hE)
    (CfgEta.TypeCategory.caseValueBranches (.br (ℓ := 0) rfl (.var (i := 0) rfl))
      (SyntacticCategory.iterateRegion_valueBranches d.property))) = _
  rw [ofRegion_seq p _ (CfgEta.TypeCategory.caseValueBranches (.br (ℓ := 0) rfl (.var (i := 0) rfl))
      (SyntacticCategory.iterateRegion_valueBranches d.property)),
    ← exactCopair_ofRegion S (.br (ℓ := 0) rfl (.var (i := 0) rfl))
      (SyntacticCategory.iterateRegion_valueBranches d.property), ← dispatcherRep_eq p]
  have e₁ : ofRegion S (.br (ℓ := 0) rfl (.var (i := 0) rfl) : ValueBranches [D] (.br 0 (.var 0) : Region Φ) [D]) =
      𝟙 _ :=
    (congrArg (Paper.Extension.Singleton.projection S).map (Paper.TypeCategory.ofRegion_id D)).trans
      (CategoryTheory.Functor.map_id _ _)
  have e₂ : Paper.Extension.Singleton.iterateSum S (ofRegion S d.property) =
      ofRegion S (SyntacticCategory.iterateRegion_valueBranches d.property) :=
    (Paper.Extension.Singleton.iterateSum_map S _).trans
      (congrArg (Paper.Extension.Singleton.projection S).map (Paper.TypeCategory.iterateSum_ofRegion d.property))
  rw [e₁, e₂]

theorem ofRegion_congr {X Y : τ} {r s : Region Φ} (h : r = s) (hr : ValueBranches [X] r [Y])
    (hs : ValueBranches [X] s [Y]) : ofRegion S hr = ofRegion S hs := by
  subst h
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Retain the input record, run a packed body beside it, and route its
tagged exit: the composite substitutes, at each ordered exit, the route
applied to the retained record and that exit's tag. -/
theorem retain_route {X Y : τ} {M : LCtx τ} {W ρ : Region Φ} (hW : ValueBranches [X] W M)
    (hρ : ValueBranches [Silmaril.product X (packedExitType M)] ρ [Y]) {f : Nat → Region Φ}
    (hf : LSubst.ValueFamily [X] M [Y] f)
    (pointwise : ∀ ⦃j A⦄, At M j A →
      J [A, X] (ρ.substVars (Tm.singleSubst (.pair (.var 1) (packedExitArg j (.var 0))))) (f j) [Y]) :
    Paper.Extension.Singleton.diagonalArrow S (Paper.Extension.Singleton.ofType S X) ≫
        (Paper.Extension.Singleton.whiskerLeftFunctor S (Paper.Extension.Singleton.ofType S X)).map
          (ofRegion S hW.packExits) ≫ ofRegion S hρ =
      ofRegion S (hW.lsubst hf) := by
  have hq := hW.packExits
  have hd := Paper.RetainedLet.diagonal_typed (Φ := Φ) X
  have hwl := CfgEta.TypeCategory.whiskerLeftRegion_typed X hq
  have h₁ := CfgEta.TypeCategory.seqValueBranches hd hwl
  have h₂ := CfgEta.TypeCategory.seqValueBranches h₁ hρ
  have ewl : (Paper.Extension.Singleton.whiskerLeftFunctor S (Paper.Extension.Singleton.ofType S X)).map
      (ofRegion S hq) = ofRegion S hwl :=
    (Paper.Extension.Singleton.whiskerLeft_map S (Paper.TypeCategory.ofRegion hq)).trans
      (congrArg (Paper.Extension.Singleton.projection S).map (Paper.TypeCategory.whiskerLeft_ofRegion X hq))
  have ed : Paper.Extension.Singleton.diagonalArrow S (Paper.Extension.Singleton.ofType S X) = ofRegion S hd := rfl
  rw [ewl, ed, ← Category.assoc, ← ofRegion_seq p hd hwl, ← ofRegion_seq p h₁ hρ]
  have hpair : ValueBranches [X] (W.packExits.lsubst (fun _ => .br 0 (.pair (.var 1) (.var 0))))
      [Silmaril.product X (packedExitType M)] :=
    hq.lsubst (fun i A hi => by
      cases i with
      | zero => cases Option.some.inj hi; exact .br rfl (.pair (.var (i := 1) rfl) (.var (i := 0) rfl))
      | succ i => simp [At] at hi)
  have hσ : LSubst.HasType [X] [Silmaril.product X (packedExitType M)] [Y]
      (fun _ => ρ.renameVars (lift Nat.succ)) := by
    intro i C hi
    cases i with
    | zero => cases Option.some.inj hi; exact hρ.hasType.renameVars (weaken_ren _ [X])
    | succ i => simp [At] at hi
  have step₁ : J [X] _ _ [Y] :=
    Paper.Extension.Eqv.lsubstPost (.paper (dup_whisker hq)) h₁ hpair hσ
  have e : (W.packExits.lsubst (fun _ => .br 0 (.pair (.var 1) (.var 0)))).lsubst
      (fun _ => ρ.renameVars (lift Nat.succ)) =
      W.lsubst (fun j => ρ.substVars (Tm.singleSubst (.pair (.var 1) (packedExitArg j (.var 0))))) := by
    unfold packExits
    rw [Region.lsubst_comp, Region.lsubst_comp]
    congr 1
    funext j
    change ((((ρ.renameVars (lift Nat.succ)).renameVars (lift Nat.succ)).substVars
      (Tm.singleSubst (.pair (.var 1) (.var 0)))).renameVars (lift Nat.succ)).substVars
        (Tm.singleSubst (packedExitArg j (.var 0))) = _
    rw [fixed_renameVars hρ.hasType rfl, fixed_renameVars hρ.hasType rfl, Region.renameVars_eq_substVars,
      Region.substVars_comp, Region.substVars_comp, singleton_substVars hρ.hasType,
      singleton_substVars hρ.hasType (Tm.singleSubst _)]
    congr 1
  rw [e] at step₁
  have hg : ValueBranches [X] (W.lsubst (fun j => ρ.substVars
      (Tm.singleSubst (.pair (.var 1) (packedExitArg j (.var 0)))))) [Y] :=
    hW.lsubst (fun j A hj => hρ.substVars (fun i C hi => by
      cases i with
      | zero =>
        cases Option.some.inj hi
        exact .pair (.var (i := 1) rfl) (packedExitArg_branchValue hj (.var (i := 0) rfl))
      | succ i => simp [At] at hi))
  have step₂ : J [X] _ (W.lsubst f) [Y] := Paper.Extension.Eqv.lsubstCongr hW pointwise
  exact (ofRegion_eq_iff S h₂ (hW.lsubst hf)).2 (.extra h₂.hasType (hW.lsubst hf).hasType
    (toLeast p (step₁.trans step₂)))

/-- The route on a retained capture variable and an ordered tag reduces, by
constructor β, to its return-or-repeat target. -/
theorem route_beta {Δ : VCtx τ} {X : τ} (K M : LCtx τ) {k : Nat} (hk : K.length = k) {c : Nat}
    (hc : At Δ c X) {j : Nat} {A : τ} (hj : At (K ++ M) j A) :
    J (A :: Δ) ((cfgRoute X K M k hk : Region Φ).substVars
        (Tm.singleSubst (.pair (.var (c + 1)) (packedExitArg j (.var 0)))))
      (routed (.var (c + 1)) k j)
      [Silmaril.coprod (packedExitType M) (Silmaril.product X (packedExitType K))] := by
  have h := dispatch_beta (Seed := fun Γ r s L => p.seed Γ r s L ∨ p.Eqv Γ r s L) X _
    (.var hc : Tm.BranchValue (A :: Δ) (.var (c + 1) : Tm Φ) X) (K ++ M) (routed (.var 1) k)
    (routedArm_typed X K M hk) hj
  rwa [routed_substVars (σ := Tm.consSubst (.var 0) (Tm.singleSubst (.var (c + 1)))) _ _ _ rfl] at h

/-- The row route: drop the block parameter from the retained record, then route. -/
noncomputable abbrev rowRoute (X : τ) (K M : LCtx τ) (k : Nat) (hk : K.length = k) : Region Φ :=
  (CfgEta.TypeCategory.whiskerRightRegion (.let₂ (.var 0) (.br 0 (.var 1)) : Region Φ)).lsubst
    (fun _ => (cfgRoute X K M k hk : Region Φ).renameVars (lift Nat.succ))

theorem rowRoute_typed (X Z : τ) (K M : LCtx τ) {k : Nat} (hk : K.length = k) :
    ValueBranches [Silmaril.product (Silmaril.product X Z) (packedExitType (K ++ M))] (rowRoute X K M k hk : Region Φ)
      [Silmaril.coprod (packedExitType M) (Silmaril.product X (packedExitType K))] :=
  CfgEta.TypeCategory.seqValueBranches
    (CfgEta.TypeCategory.whiskerRightRegion_typed _ (CfgEta.TypeCategory.productFstBranches X Z))
    (cfgRoute_typed X K M hk)

set_option backward.isDefEq.respectTransparency false in
/-- On a constructor record pair, the row route projects the capture and
continues as the route. -/
theorem rowRoute_beta {Δ : VCtx τ} {X Z : τ} (K M : LCtx τ) {k : Nat} (hk : K.length = k) {c d : Nat}
    (hc : At Δ c X) (hd : At Δ d Z) {j : Nat} {A : τ} (hj : At (K ++ M) j A) :
    J (A :: Δ) ((rowRoute X K M k hk : Region Φ).substVars
        (Tm.singleSubst (.pair (.pair (.var (c + 1)) (.var (d + 1))) (packedExitArg j (.var 0)))))
      ((cfgRoute X K M k hk : Region Φ).substVars (Tm.singleSubst (.pair (.var (c + 1)) (packedExitArg j (.var 0)))))
      [Silmaril.coprod (packedExitType M) (Silmaril.product X (packedExitType K))] := by
  let E := packedExitType (K ++ M)
  let tag : Tm Φ := packedExitArg j (.var 0)
  let p₀ : Tm Φ := .var (c + 1)
  let r₀ : Tm Φ := .var (d + 1)
  let θ : Nat → Tm Φ := Tm.singleSubst (.pair (.pair p₀ r₀) tag)
  have hRoute := cfgRoute_typed (Φ := Φ) X K M hk
  have hp : Tm.BranchValue (A :: Δ) p₀ X := .var hc
  have hr : Tm.BranchValue (A :: Δ) r₀ Z := .var hd
  have hb : Tm.BranchValue (A :: Δ) tag E := packedExitArg_branchValue hj (.var (i := 0) rfl)
  have e₀ : (rowRoute X K M k hk : Region Φ).substVars θ =
      ((CfgEta.TypeCategory.whiskerRightRegion (.let₂ (.var 0) (.br 0 (.var 1)) : Region Φ)).substVars θ).lsubst
        (fun _ => cfgRoute X K M k hk) := by
    rw [Region.substVars_lsubst]
    congr 1
    funext i
    change (((cfgRoute X K M k hk : Region Φ).renameVars (lift Nat.succ)).substVars (Tm.liftSubst θ)) = _
    rw [fixed_renameVars hRoute.hasType rfl, singleton_substVars hRoute.hasType]
    exact hRoute.hasType.substVars_singleton_fixed rfl
  have hbody : HasType (E :: Silmaril.product X Z :: A :: Δ)
      (.let₂ (.var 1) (.br 0 (.pair (.var 1) (.var 2))) : Region Φ) [Silmaril.product X E] :=
    .let₂ (.var (i := 1) rfl) (.br rfl (.pair (.var (i := 1) rfl) (.var (i := 2) rfl)))
  have β₁ := Paper.Eqv.productBeta (.let₂Beta (Tm.BranchValue.pair hp hr) hb hbody)
  have hbody₂ : HasType (Z :: X :: A :: Δ)
      (.br 0 (.pair (.var 1) ((tag.rename Nat.succ).rename Nat.succ)) : Region Φ) [Silmaril.product X E] :=
    .br rfl (.pair (.var (i := 1) rfl)
      ((hb.hasType.rename (Ren.wk (A :: Δ) X)).rename (Ren.wk (X :: A :: Δ) Z)))
  have β₂ := Paper.Eqv.productBeta (.let₂Beta hp hr hbody₂)
  have etag : ((tag.rename Nat.succ).rename Nat.succ).subst (Tm.consSubst r₀ (Tm.singleSubst p₀)) = tag := by
    rw [Tm.subst_rename, Tm.subst_rename]
    exact Tm.subst_var tag
  have w : J (A :: Δ) ((CfgEta.TypeCategory.whiskerRightRegion (.let₂ (.var 0) (.br 0 (.var 1)) : Region Φ)).substVars θ)
      (.br 0 (.pair p₀ tag)) [Silmaril.product X E] := by
    refine (Paper.Extension.Eqv.paper β₁).trans ?_
    refine (Paper.Extension.Eqv.paper β₂).trans ?_
    change J (A :: Δ) (.br 0 (.pair p₀ (((tag.rename Nat.succ).rename Nat.succ).subst
      (Tm.consSubst r₀ (Tm.singleSubst p₀))))) _ _
    rw [etag]
    exact Paper.Extension.Eqv.refl (.br rfl (.pair hp.hasType hb.hasType))
  have hW : ValueBranches (A :: Δ)
      ((CfgEta.TypeCategory.whiskerRightRegion (.let₂ (.var 0) (.br 0 (.var 1)) : Region Φ)).substVars θ)
      [Silmaril.product X E] :=
    (CfgEta.TypeCategory.whiskerRightRegion_typed E (CfgEta.TypeCategory.productFstBranches (Φ := Φ) X Z)).substVars
      (fun i C hi => by
        cases i with
        | zero => cases Option.some.inj hi; exact .pair (.pair hp hr) hb
        | succ i => simp [At] at hi)
  have hσ : LSubst.HasType (A :: Δ) [Silmaril.product X E]
      [Silmaril.coprod (packedExitType M) (Silmaril.product X (packedExitType K))]
      (fun _ => (cfgRoute X K M k hk : Region Φ)) := by
    intro i C hi
    cases i with
    | zero => cases Option.some.inj hi; exact head_typed hRoute.hasType
    | succ i => simp [At] at hi
  rw [e₀]
  exact Paper.Extension.Eqv.lsubstPost w hW (.br rfl (.pair hp hb)) hσ

theorem carry_valueFamily (Δ : VCtx τ) {X : τ} {c : Nat} (hc : At Δ c X) (R : Fin (n + 1) → τ) (D : τ) :
    LSubst.ValueFamily Δ (List.ofFn R ++ [D]) [Silmaril.coprod D (Silmaril.product X (packedExitType (List.ofFn R)))]
      (carryExit c (n + 1) : Nat → Region Φ) := by
  simpa only [List.length_ofFn] using
    Paper.WithCaseReturns.BinaryFold.WithTripling.WithComputedCalls.WithUnaryReturns.TableReadback.carryExit_typed
      (Φ := Φ) (D := D) (List.ofFn R) hc

set_option backward.isDefEq.respectTransparency false in
/-- The routed table entry retains the capture record, runs the packed entry
beside it, and routes the packed exit: local labels repeat with the record,
outer exits return their ordered tag. -/
theorem entry_route_eq (he : HasType Γ e (List.ofFn R ++ L)) :
    ofRegion S (entry_route R (tableEntry_typed (R := R) he)) =
      Paper.Extension.Singleton.diagonalArrow S (Paper.Extension.Singleton.ofType S (packedInputType Γ)) ≫
        (Paper.Extension.Singleton.whiskerLeftFunctor S (Paper.Extension.Singleton.ofType S (packedInputType Γ))).map
          (packedBoundArrow S he) ≫
        ofRegion S (cfgRoute_typed (Φ := Φ) (packedInputType Γ) (List.ofFn R) L (List.length_ofFn (f := R))) := by
  have hW := he.bindBranchArguments.packInputsDestructure
  have hf := (localExits_valueFamily (Φ := Φ) [packedInputType Γ] R L).comp
    (carry_valueFamily [packedInputType Γ] (rfl : At [packedInputType Γ] 0 _) R (packedExitType L))
  refine Eq.trans ?_ (retain_route p hW _ hf (fun j A hj => ?_)).symm
  · apply ofRegion_congr
    exact Region.lsubst_comp _ _ _
  · rw [compLSubst_carry]
    exact route_beta p (List.ofFn R) L (List.length_ofFn (f := R)) (c := 0) rfl hj

set_option backward.isDefEq.respectTransparency false in
/-- Each ordered row retains the row record, runs the packed block beside it,
drops the block parameter from the retained record, and routes the packed exit. -/
theorem orderedRow_eq (hb : ∀ i, HasType (R i :: Γ) (b i) (List.ofFn R ++ L)) (j : Fin (List.ofFn R).length) :
    ofRegion S (orderedRow R (tableBlock_typed hb) j).property =
      Paper.Extension.Singleton.diagonalArrow S
          (Paper.Extension.Singleton.ofType S (packedInputType ((List.ofFn R).get j :: Γ))) ≫
        (Paper.Extension.Singleton.whiskerLeftFunctor S
          (Paper.Extension.Singleton.ofType S (packedInputType ((List.ofFn R).get j :: Γ)))).map
          (packedBoundArrow S (cfgRow_typed hb j)) ≫
        ofRegion S (rowRoute_typed (Φ := Φ) (packedInputType Γ) ((List.ofFn R).get j) (List.ofFn R) L
          (List.length_ofFn (f := R))) := by
  let Z := (List.ofFn R).get j
  let P := packedInputType Γ
  let Y := Silmaril.coprod (packedExitType L) (Silmaril.product P (packedExitType (List.ofFn R)))
  let ρ : Region Φ := rowRoute P (List.ofFn R) L (n + 1) (List.length_ofFn (f := R))
  have hρ := rowRoute_typed (Φ := Φ) P Z (List.ofFn R) L (List.length_ofFn (f := R))
  let B := (b (cfgRowIndex R j)).bindBranchArguments.packInputsDestructure (Z :: Γ)
  have hB : ValueBranches [Silmaril.product P Z] B (List.ofFn R ++ L) :=
    (cfgRow_typed hb j).bindBranchArguments.packInputsDestructure
  let g : Nat → Region Φ := fun j' => ρ.substVars (Tm.singleSubst (.pair (.var 1) (packedExitArg j' (.var 0))))
  have hg : LSubst.ValueFamily [Silmaril.product P Z] (List.ofFn R ++ L) [Y] g := fun j' A hj =>
    hρ.substVars (fun i C hi => by
      cases i with
      | zero =>
        cases Option.some.inj hi
        exact .pair (.var (i := 1) rfl) (packedExitArg_branchValue hj (.var (i := 0) rfl))
      | succ i => simp [At] at hi)
  refine Eq.trans ?_ (retain_route p hB hρ hg (fun j' A hj => Paper.Extension.Eqv.refl (hg hj).hasType)).symm
  have hBg := hB.lsubst hg
  have hrow := (orderedRow R (tableBlock_typed hb) j).property
  refine (ofRegion_eq_iff S hrow hBg).2 (.extra hrow.hasType hBg.hasType (toLeast p ?_))
  refine Paper.Extension.Eqv.trans ?_ (Paper.Extension.Eqv.paper (Paper.PackedBody.unpack_applyPacked hBg))
  have hren : Ren [Z, P] [Z, P, Silmaril.product P Z] (lift (lift Nat.succ)) := by
    intro i C hi
    match i, hi with
    | 0, hi => exact hi
    | 1, hi => exact hi
  refine .let₂ (.var (i := 0) rfl) (Paper.Extension.Eqv.renameVars ?_ hren)
  have eB : tableBlock Γ n (R (cfgRowIndex R j)) (b (cfgRowIndex R j)) =
      (Paper.PackedBody.applyPacked B).lsubst (localExits n) := by
    unfold tableBlock
    rw [packInputsDestructure_cons _ _ Z]
  change J [Z, P] ((tableBlock Γ n (R (cfgRowIndex R j)) (b (cfgRowIndex R j))).lsubst (carryExit 1 (n + 1)))
    ((B.lsubst g).substVars (Tm.consSubst (.pair (.var 1) (.var 0)) (Tm.var ∘ (Nat.succ ∘ Nat.succ)))) [Y]
  rw [eB]
  rw [Region.lsubst_comp, Region.substVars_lsubst]
  refine Paper.Extension.Eqv.lsubstCongr (applyPacked_valueBranches hB) (fun j' A hj => ?_)
  rw [compLSubst_carry]
  have e : mapLSubstVars (Tm.consSubst (.pair (.var 1) (.var 0)) (Tm.var ∘ (Nat.succ ∘ Nat.succ))) g j' =
      ρ.substVars (Tm.singleSubst (.pair (.pair (.var 2) (.var 1)) (packedExitArg j' (.var 0)))) := by
    change (ρ.substVars (Tm.singleSubst (.pair (.var 1) (packedExitArg j' (.var 0))))).substVars
      (Tm.liftSubst (Tm.consSubst (.pair (.var 1) (.var 0)) (Tm.var ∘ (Nat.succ ∘ Nat.succ)))) = _
    rw [Region.substVars_comp, singleton_substVars hρ.hasType, singleton_substVars hρ.hasType (Tm.singleSubst _)]
    congr 2
    funext i
    change Tm.pair _ ((packedExitArg j' (.var 0)).subst _) = Tm.pair _ (packedExitArg j' (.var 0))
    rw [packedExitArg_subst]
    rfl
  rw [e]
  exact ((rowRoute_beta p (List.ofFn R) L (List.length_ofFn (f := R)) (c := 1) (d := 0)
    (rfl : At [Z, P] 1 P) (rfl : At [Z, P] 0 Z) hj).trans
    (route_beta p (List.ofFn R) L (List.length_ofFn (f := R)) (c := 1) (rfl : At [Z, P] 1 P) hj)).symm

section Generation

open Paper.Extension.Singleton.Generation (generated_branchValue)

set_option backward.isDefEq.respectTransparency false in
/-- Each ordered arm of the route is generated: a local arm keeps the record
beside the tag injection and repeats, an outer arm drops the record and returns
its ordered tag. -/
theorem generated_routedArm (X : τ) (K M : LCtx τ) {k : Nat} (hk : K.length = k) (i : Fin (K ++ M).length) :
    Generated S (ofRegion S (Paper.RetainedLet.unpackBody_typed (routedArm_typed (Φ := Φ) X K M hk i))) := by
  have hi : At (K ++ M) i ((K ++ M).get i) := by simp [At]
  by_cases h : (i : Nat) < k
  · have hl : At K i ((K ++ M).get i) := by
      subst hk
      exact (List.getElem?_append_left h).symm.trans hi
    have hv : Tm.BranchValue [(K ++ M).get i] (packedExitArg i (.var 0) : Tm Φ) (packedExitType K) :=
      packedExitArg_branchValue hl (.var (i := 0) rfl)
    have hw := CfgEta.TypeCategory.whiskerLeftRegion_typed X (.br (ℓ := 0) (L := [packedExitType K]) rfl hv)
    have hinr : ValueBranches [Silmaril.product X (packedExitType K)] (.br 0 (.inr (.var 0)) : Region Φ)
        [Silmaril.coprod (packedExitType M) (Silmaril.product X (packedExitType K))] :=
      .br rfl (.inr (.var (i := 0) rfl))
    have e : ofRegion S (Paper.RetainedLet.unpackBody_typed (routedArm_typed (Φ := Φ) X K M hk i)) =
        ofRegion S hw ≫ ofRegion S hinr := by
      rw [← ofRegion_seq p hw hinr]
      apply ofRegion_congr
      simp only [Paper.RetainedLet.unpackBody, routed, h, ite_true, CfgEta.TypeCategory.whiskerLeftRegion,
        CfgEta.TypeCategory.whiskerLeftBody, Region.renameVars, Region.lsubst, Region.substVars,
        Region.liftLSubstVars, Tm.rename, Tm.subst, packedExitArg_rename]
      rfl
    have ew : ofRegion S hw = (Paper.Extension.Singleton.whiskerLeftFunctor S (Paper.Extension.Singleton.ofType S X)).map
        (ofRegion S (.br (ℓ := 0) (L := [packedExitType K]) rfl hv)) :=
      ((Paper.Extension.Singleton.whiskerLeft_map S _).trans (congrArg (Paper.Extension.Singleton.projection S).map
        (Paper.TypeCategory.whiskerLeft_ofRegion X _))).symm
    rw [e, ew]
    exact .comp (.left _ (generated_branchValue S hv)) (generated_branchValue S (.inr (.var (i := 0) rfl)))
  · have hl : At M (i - k) ((K ++ M).get i) := by
      subst hk
      exact (List.getElem?_append_right (Nat.le_of_not_lt h)).symm.trans hi
    have hv : Tm.BranchValue [(K ++ M).get i] (.inl (packedExitArg (i - k) (.var 0)) : Tm Φ)
        (Silmaril.coprod (packedExitType M) (Silmaril.product X (packedExitType K))) :=
      .inl (packedExitArg_branchValue hl (.var (i := 0) rfl))
    have hs := CfgEta.TypeCategory.productSndBranches (Φ := Φ) X ((K ++ M).get i)
    have e : ofRegion S (Paper.RetainedLet.unpackBody_typed (routedArm_typed (Φ := Φ) X K M hk i)) =
        ofRegion S hs ≫ ofRegion S (.br (ℓ := 0) rfl hv) := by
      rw [← ofRegion_seq p hs (.br (ℓ := 0) rfl hv)]
      apply ofRegion_congr
      simp only [Paper.RetainedLet.unpackBody, routed, h, ite_false, Region.renameVars, Region.lsubst,
        Region.liftLSubstVars, Region.substVars, Tm.rename, Tm.subst, packedExitArg_rename, packedExitArg_subst,
        Silmaril.DeBruijn.lift]
      rfl
    rw [e]
    exact .comp (.snd _ _) (generated_branchValue S hv)

/-- The ordered outer-exit map is generated. -/
theorem generated_route (X : τ) (K M : LCtx τ) {k : Nat} (hk : K.length = k) :
    Generated S (ofRegion S (cfgRoute_typed (Φ := Φ) X K M hk)) := by
  change Generated S (ofRegion S (dispatcherRep X (K ++ M) _).property)
  rw [dispatcherRep_eq p]
  exact generated_orderedDispatch p _ _ _ _ (generated_routedArm p X K M hk)

end Generation

section Main

open Paper.Extension.Singleton (ofType diagonalArrow whiskerLeftFunctor whiskerRightFunctor productFst iterateSum)

set_option backward.isDefEq.respectTransparency false in
/-- A nonempty local CFG at any capture and ordered exit list: the entry step,
then return of an outer exit or one feedback loop around the ordered row
dispatcher on the retained repeat state. -/
theorem pack_cfg (he : HasType Γ e (List.ofFn R ++ L)) (hb : ∀ i, HasType (R i :: Γ) (b i) (List.ofFn R ++ L)) :
    packedBoundArrow S (HasType.cfg R he hb) =
      cfgEntryStep he ≫ exactCopair S (𝟙 _)
        (iterateSum S (orderedDispatch S (packedInputType Γ) _ (List.ofFn R) (cfgRowStep hb))) := by
  rw [pack_cfg_table p he hb, table_eq_readback p he hb, readback_eq p, entry_route_eq p he]
  have rows : (fun j => ofRegion S (orderedRow R (tableBlock_typed hb) j).property) = cfgRowStep hb := by
    funext j
    rw [orderedRow_eq p hb j]
    congr 2
    rw [ofRegion_seq p (CfgEta.TypeCategory.whiskerRightRegion_typed _
      (CfgEta.TypeCategory.productFstBranches (Φ := Φ) (packedInputType Γ) ((List.ofFn R).get j)))
      (cfgRoute_typed (Φ := Φ) (packedInputType Γ) (List.ofFn R) L (List.length_ofFn (f := R)))]
    congr 1
    exact ((Paper.Extension.Singleton.whiskerRight_map S _).trans
      (congrArg (Paper.Extension.Singleton.projection S).map (Paper.TypeCategory.whiskerRight_ofRegion _ _))).symm
  rw [rows]

theorem generated_cfgRow (hb : ∀ i, HasType (R i :: Γ) (b i) (List.ofFn R ++ L))
    (gb : ∀ i, Generated S (packedBoundArrow S (hb i))) (j : Fin (List.ofFn R).length) :
    Generated S (packedBoundArrow S (cfgRow_typed hb j)) := by
  have key : ∀ (Z : τ) (_ : Z = R (cfgRowIndex R j)) (h : HasType (Z :: Γ) (b (cfgRowIndex R j)) (List.ofFn R ++ L)),
      Generated S (packedBoundArrow S h) := by
    intro Z hZ h
    subst hZ
    exact gb _
  exact key _ (cfgRowIndex_get R j) (cfgRow_typed hb j)

/-- Generation of packed arrows is closed under local CFGs of any arity at any
capture and ordered exit list. -/
theorem generated_pack_cfg {n : Nat} (R : Fin n → τ) {b : Fin n → Region Φ}
    (he : HasType Γ e (List.ofFn R ++ L)) (hb : ∀ i, HasType (R i :: Γ) (b i) (List.ofFn R ++ L))
    (ge : Generated S (packedBoundArrow S he)) (gb : ∀ i, Generated S (packedBoundArrow S (hb i))) :
    Generated S (packedBoundArrow S (HasType.cfg R he hb)) := by
  cases n with
  | zero =>
    rw [(pack_eq_iff p (HasType.cfg R he hb) he).2
      (toLeast p (.paper (.cfgEta (.native (.base (.entry (.cfgZero he b)))))))]
    exact ge
  | succ n =>
    rw [pack_cfg p he hb]
    refine .comp (.comp (.copy _) (.comp (.left _ ge) (generated_route p _ _ _ _))) (.copair (.id _) (.iterate ?_))
    exact generated_orderedDispatch p _ _ _ _ (fun j =>
      .comp (.copy _) (.comp (.left _ (generated_cfgRow p hb gb j))
        (.comp (.right _ (.fst _ _)) (generated_route p _ _ _ _))))

end Main

end Presented

end Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedCfgComposition
