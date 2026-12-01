module

public import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedLetComposition
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.Category.Singleton.Tensor.Coherence.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.Category.Singleton.Tensor.Associator.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.BinaryLetBind.Defs
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.JoinedInputPacking

/-! # Packed destructuring of the newest product capture -/

public section

namespace Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedLet2Composition

open Silmaril Silmaril.Isotope.LambdaSSA Silmaril.Isotope.LambdaSSA.Region
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity (Presentation)
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure (unpacked)
open Paper.Extension.Singleton (ofRegion packedBoundArrow)
open Paper.Extension.Singleton.Generation (Generated)
open Silmaril.DeBruijn (lift)
open PackedLetComposition
open CategoryTheory

universe u v w

variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ]
  {ε : Type w} [HasEff Φ ε] {pe : ε} (p : Presentation (τ := τ) (Φ := Φ) pe)

set_option hygiene false in
local notation "S" => p.Eqv
set_option hygiene false in
local notation "J" => Paper.Extension.Eqv (fun Γ r s L => p.seed Γ r s L ∨ p.Eqv Γ r s L)

variable {Γ : VCtx τ} {L : LCtx τ}

theorem destructured_typed {A B : τ} {r : Region Φ} (hr : HasType (B :: A :: Γ) r L) :
    HasType (Silmaril.product A B :: Γ) (.let₂ (.var 0) (r.renameVars (lift (lift Nat.succ)))) L :=
  .let₂ (.var (i := 0) rfl) (hr.renameVars (((Ren.wk Γ (Silmaril.product A B)).lift A).lift B))

set_option backward.isDefEq.respectTransparency false in
/-- Destructuring the newest product capture is the inverse associator of the
record followed by the packed body at the two exposed fields. -/
theorem pack_destructHead {A B : τ} {r : Region Φ} (hr : HasType (B :: A :: Γ) r L) :
    packedBoundArrow S (destructured_typed hr) =
      ofRegion S (Paper.TypeCategory.unassociate_typed (Φ := Φ) (packedInputType Γ) A B) ≫ packedBoundArrow S hr := by
  have hU := Paper.TypeCategory.unassociate_typed (Φ := Φ) (packedInputType Γ) A B
  have hPr := hr.bindBranchArguments.packInputsDestructure.packExits
  refine Eq.trans ?_ (ofRegion_seq p hU hPr)
  apply pack_eq_of_unpacked p
  refine Paper.Extension.Eqv.symm ?_
  have hUx : HasType [packedExitType L] (unpackExits L : Region Φ) L := unpackExits_hasType [] L
  have h₂ : HasType [packedInputType (B :: A :: Γ)]
      ((r.bindBranchArguments.packInputsDestructure (B :: A :: Γ)).packExits.lsubst (fun _ => unpackExits L)) L :=
    (hPr.lsubst (unpackExits_valueFamily [packedInputType (B :: A :: Γ)] L)).hasType
  change J (Silmaril.product A B :: Γ) ((((Paper.TypeCategory.unassociateRegion : Region Φ).lsubst (fun _ =>
      ((r.bindBranchArguments.packInputsDestructure (B :: A :: Γ)).packExits).renameVars (lift Nat.succ))).lsubst
        (fun _ => unpackExits L)).unpackInputs (Silmaril.product A B :: Γ)) _ L
  rw [seq_lsubst hUx, unpack_seq _ h₂]
  have e : ((Paper.TypeCategory.unassociateRegion : Region Φ).unpackInputs (Silmaril.product A B :: Γ)) =
      .let₂ (.pair ((packedInputValue Γ).rename Nat.succ) (.var 0))
        ((Region.let₂ (.var 0) (.br 0 (.pair (.pair (.var 3) (.var 1)) (.var 0))) : Region Φ).substVars
          (Tm.liftSubstN 2 (Tm.singleSubst (packedInputValue (Silmaril.product A B :: Γ))))) := rfl
  rw [e]
  have hl := branchValue_rename (packedInputValue_branchValue (Φ := Φ) Γ) (Ren.wk Γ (Silmaril.product A B))
  have hR := packedInputValue_branchValue (Φ := Φ) (Silmaril.product A B :: Γ)
  have hθ : Tm.Subst.HasType [packedInputType (Silmaril.product A B :: Γ)] (Silmaril.product A B :: Γ)
      (Tm.singleSubst (packedInputValue (Silmaril.product A B :: Γ) : Tm Φ)) := by
    intro i C hi
    cases i with
    | zero => cases Option.some.inj hi; exact hR.hasType
    | succ i => simp [At] at hi
  have hinner : HasType [Silmaril.product A B, packedInputType Γ, packedInputType (Silmaril.product A B :: Γ)]
      (Region.let₂ (.var 0) (.br 0 (.pair (.pair (.var 3) (.var 1)) (.var 0))) : Region Φ)
      [packedInputType (B :: A :: Γ)] :=
    .let₂ (.var (i := 0) rfl) (.br rfl (.pair (.pair (.var (i := 3) rfl) (.var (i := 1) rfl)) (.var (i := 0) rfl)))
  have hinner' := hinner.substVars ((hθ.lift (packedInputType Γ)).lift (Silmaril.product A B))
  have β₀ := Paper.Eqv.productBeta (.let₂Beta hl (.var (i := 0) (rfl : At (Silmaril.product A B :: Γ) 0 _)) hinner')
  have hR0 : ValueBranches (Silmaril.product A B :: Γ) (.let₂ (.pair ((packedInputValue Γ).rename Nat.succ) (.var 0))
        ((Region.let₂ (.var 0) (.br 0 (.pair (.pair (.var 3) (.var 1)) (.var 0))) : Region Φ).substVars
          (Tm.liftSubstN 2 (Tm.singleSubst (packedInputValue (Silmaril.product A B :: Γ))))))
      [packedInputType (B :: A :: Γ)] :=
    e ▸ JoinedInputPacking.unpack_valueBranches hU
  have eR1 : ((Region.let₂ (.var 0) (.br 0 (.pair (.pair (.var 3) (.var 1)) (.var 0))) : Region Φ).substVars
          (Tm.liftSubstN 2 (Tm.singleSubst (packedInputValue (Silmaril.product A B :: Γ))))).substVars
        (Tm.consSubst (.var 0) (Tm.singleSubst ((packedInputValue Γ).rename Nat.succ))) =
      .let₂ (.var 0) (.br 0 (.pair (.pair ((((packedInputValue Γ).rename Nat.succ).rename Nat.succ).rename Nat.succ)
        (.var 1)) (.var 0))) := by
    rw [Region.substVars_comp]
    rfl
  have hc := branchValue_rename (branchValue_rename hl (Ren.wk _ A)) (Ren.wk _ B)
  have hR1 : ValueBranches (Silmaril.product A B :: Γ)
      (.let₂ (.var 0) (.br 0 (.pair (.pair ((((packedInputValue Γ).rename Nat.succ).rename Nat.succ).rename Nat.succ)
        (.var 1)) (.var 0))) : Region Φ) [packedInputType (B :: A :: Γ)] :=
    .let₂ (.var (i := 0) rfl) (.br rfl (.pair (.pair hc (.var (i := 1) rfl)) (.var (i := 0) rfl)))
  have β : Paper.Eqv (Silmaril.product A B :: Γ) (.let₂ (.pair ((packedInputValue Γ).rename Nat.succ) (.var 0))
        ((Region.let₂ (.var 0) (.br 0 (.pair (.pair (.var 3) (.var 1)) (.var 0))) : Region Φ).substVars
          (Tm.liftSubstN 2 (Tm.singleSubst (packedInputValue (Silmaril.product A B :: Γ))))))
      (.let₂ (.var 0) (.br 0 (.pair (.pair ((((packedInputValue Γ).rename Nat.succ).rename Nat.succ).rename Nat.succ)
        (.var 1)) (.var 0)))) [packedInputType (B :: A :: Γ)] := by
    rw [← eR1]
    exact β₀
  have hσ : LSubst.HasType (Silmaril.product A B :: Γ) [packedInputType (B :: A :: Γ)] L (fun _ =>
      ((r.bindBranchArguments.packInputsDestructure (B :: A :: Γ)).packExits.lsubst
        (fun _ => unpackExits L)).renameVars (lift Nat.succ)) := by
    intro i C hi
    cases i with
    | zero => cases Option.some.inj hi; exact h₂.renameVars (weaken_ren _ _)
    | succ i => simp [At] at hi
  refine (Paper.Extension.Eqv.lsubstPost (.paper β) hR0 hR1 hσ).trans ?_
  have eσ : (Region.let₂ (.var 0) (.br 0 (.pair (.pair ((((packedInputValue Γ).rename Nat.succ).rename Nat.succ).rename Nat.succ)
        (.var 1)) (.var 0))) : Region Φ).lsubst (fun _ =>
        ((r.bindBranchArguments.packInputsDestructure (B :: A :: Γ)).packExits.lsubst
          (fun _ => unpackExits L)).renameVars (lift Nat.succ)) =
      .let₂ (.var 0) (((r.bindBranchArguments.packInputsDestructure (B :: A :: Γ)).packExits.lsubst
          (fun _ => unpackExits L)).substVars (fun _ =>
            .pair (.pair ((((packedInputValue Γ).rename Nat.succ).rename Nat.succ).rename Nat.succ) (.var 1)) (.var 0))) := by
    change Region.let₂ (.var 0) (((((_ : Region Φ).renameVars (lift Nat.succ)).renameVars (lift Nat.succ)).renameVars
      (lift Nat.succ)).substVars (Tm.singleSubst _)) = _
    congr 1
    simp only [Region.renameVars_eq_substVars, Region.substVars_comp]
    rw [singleton_substVars h₂, singleton_substVars h₂ (fun _ => _)]
    rfl
  rw [eσ]
  refine .let₂ (.var (i := 0) rfl) ?_
  have shifted := (decoded_body p hr).substVars (Δ := B :: A :: Silmaril.product A B :: Γ)
    (θ := Tm.var ∘ lift (lift Nat.succ))
    (fun _ _ hi => .var ((((Ren.wk Γ (Silmaril.product A B)).lift A).lift B) hi))
  have e₁ : (((r.bindBranchArguments.packInputsDestructure (B :: A :: Γ)).packExits.lsubst
        (fun _ => unpackExits L)).unpackInputs (B :: A :: Γ)).substVars (Tm.var ∘ lift (lift Nat.succ)) =
      ((r.bindBranchArguments.packInputsDestructure (B :: A :: Γ)).packExits.lsubst
          (fun _ => unpackExits L)).substVars (fun _ =>
            .pair (.pair ((((packedInputValue Γ).rename Nat.succ).rename Nat.succ).rename Nat.succ) (.var 1)) (.var 0)) := by
    unfold unpackInputs
    rw [Region.substVars_comp, singleton_substVars h₂]
    congr 1
    funext _
    change Tm.pair (Tm.pair (Tm.subst (Tm.var ∘ lift (lift Nat.succ)) (((packedInputValue Γ).rename Nat.succ).rename Nat.succ))
      (.var 1)) (.var 0) = _
    rw [← Tm.rename_eq_subst]
    simp only [Tm.rename_comp]
    rfl
  have e₂ : r.substVars (Tm.var ∘ lift (lift Nat.succ)) = r.renameVars (lift (lift Nat.succ)) :=
    (Region.renameVars_eq_substVars _ _).symm
  rw [← e₁, ← e₂]
  exact shifted

set_option backward.isDefEq.respectTransparency false in
/-- The inverse associator of three types is generated. -/
theorem generated_unassociate (X A B : τ) :
    Generated S (ofRegion S (Paper.TypeCategory.unassociate_typed (Φ := Φ) X A B)) := by
  let i := (Paper.Extension.Singleton.projection S).mapIso (Paper.TypeCategory.associateIso (Φ := Φ) X A B)
  have hom : Generated S i.hom := by
    change Generated S ((Paper.Extension.Singleton.projection S).map (Paper.TypeCategory.associate X A B))
    rw [Paper.TypeCategory.associate_eq_pair, Paper.Extension.Singleton.map_pairArrows,
      Paper.Extension.Singleton.map_pairArrows, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
    exact Generated.pair S (.comp (.fst _ _) (.fst _ _)) (Generated.pair S (.comp (.fst _ _) (.snd _ _)) (.snd _ _))
  exact Generated.inv i hom

theorem generated_pack_destructHead {A B : τ} {r : Region Φ} (hr : HasType (B :: A :: Γ) r L)
    (g : Generated S (packedBoundArrow S hr)) :
    Generated S (packedBoundArrow S (destructured_typed hr)) := by
  rw [pack_destructHead p hr]
  exact .comp (generated_unassociate p _ A B) g

section Bind

variable (includeBind : ∀ {Δ : VCtx τ} {r s : Region Φ} {K : LCtx τ}, BinaryLetBind.Step Δ r s K → p.Eqv Δ r s K)

set_option backward.isDefEq.respectTransparency false in
include includeBind in
/-- Binary let at an arbitrary capture and ordered exit list: retain the
product scrutinee once, reassociate the record, then run the packed body. -/
theorem pack_let₂ {A B : τ} {a : Tm Φ} {r : Region Φ} (ha : Tm.HasType Γ a (Silmaril.product A B))
    (hr : HasType (B :: A :: Γ) r L) :
    packedBoundArrow S (HasType.let₂ ha hr) =
      ofRegion S (retainRegion_typed ha) ≫
        ofRegion S (Paper.TypeCategory.unassociate_typed (Φ := Φ) (packedInputType Γ) A B) ≫ packedBoundArrow S hr := by
  have hb : HasType Γ (BinaryLetBind.rebound a r) L := .let₁ ha (destructured_typed hr)
  rw [(pack_eq_iff p (HasType.let₂ ha hr) hb).2 (includeBind (.bind ha hr))]
  change packedBoundArrow S (HasType.let₁ ha (destructured_typed hr)) = _
  rw [pack_let p ha (destructured_typed hr), pack_destructHead p hr]

include includeBind in
theorem generated_pack_let₂ {A B : τ} {a : Tm Φ} {r : Region Φ} (ha : Tm.HasType Γ a (Silmaril.product A B))
    (hr : HasType (B :: A :: Γ) r L)
    (ga : Generated S (packedBoundArrow S (HasType.br (L := [Silmaril.product A B]) (ℓ := 0) rfl ha)))
    (gr : Generated S (packedBoundArrow S hr)) :
    Generated S (packedBoundArrow S (HasType.let₂ ha hr)) := by
  have hb : HasType Γ (BinaryLetBind.rebound a r) L := .let₁ ha (destructured_typed hr)
  rw [(pack_eq_iff p (HasType.let₂ ha hr) hb).2 (includeBind (.bind ha hr))]
  exact generated_pack_let p ha (destructured_typed hr) ga (generated_pack_destructHead p hr gr)

end Bind

end Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedLet2Composition
