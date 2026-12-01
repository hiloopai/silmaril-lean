module

public import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedLetComposition
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing.Defs
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.JoinedInputPacking

/-! # Packed computed injections and empty elimination at arbitrary captures -/

public section

namespace Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedSumComposition

open Silmaril Silmaril.Isotope.LambdaSSA Silmaril.Isotope.LambdaSSA.Region
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity (Presentation)
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.WithPairReturns.WithBinaryLetBind.WithSumSequencing (Step)
open Paper.Extension.Singleton (ofRegion packedBoundArrow)
open Paper.Extension.Singleton.Generation (Generated generated_branchValue)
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

theorem headExits_typed {Y : τ} {q : Region Φ} (hq : HasType [Y] q L) : HasType (Y :: Γ) q L := by
  simpa only [Region.renameVars_id] using hq.renameVars (head_ren Y Γ)

set_option backward.isDefEq.respectTransparency false in
/-- A region reading only the newest capture, with an arbitrary ordered exit
list, is the record's second projection followed by its tagged singleton form. -/
theorem pack_headExits {Y : τ} {q : Region Φ} (hq : ValueBranches [Y] q L) :
    packedBoundArrow S (headExits_typed (Γ := Γ) hq.hasType) =
      Paper.Extension.Singleton.productSnd S (packedInputType Γ) Y ≫ ofRegion S hq.packExits := by
  have hsnd := CfgEta.TypeCategory.productSndBranches (Φ := Φ) (packedInputType Γ) Y
  refine Eq.trans ?_ (ofRegion_seq p hsnd hq.packExits)
  apply pack_eq_of_unpacked p
  refine Paper.Extension.Eqv.symm ?_
  have hUx : HasType [packedExitType L] (unpackExits L : Region Φ) L := unpackExits_hasType [] L
  have h₂ : HasType [Y] (q.packExits.lsubst (fun _ => unpackExits L)) L :=
    (hq.packExits.lsubst (unpackExits_valueFamily [Y] L)).hasType
  change J (Y :: Γ) (((((Region.let₂ (.var 0) (.br 0 (.var 0)) : Region Φ)).lsubst (fun _ =>
      q.packExits.renameVars (lift Nat.succ))).lsubst (fun _ => unpackExits L)).unpackInputs (Y :: Γ)) _ L
  rw [seq_lsubst hUx, unpack_seq (Y :: Γ) h₂]
  have opened : ValueBranches (Y :: Γ) (unpackInputs (Y :: Γ) (Region.let₂ (.var 0) (.br 0 (.var 0)) : Region Φ)) [Y] :=
    JoinedInputPacking.unpack_valueBranches hsnd
  have β : J (Y :: Γ) (unpackInputs (Y :: Γ) (Region.let₂ (.var 0) (.br 0 (.var 0)) : Region Φ))
      (.br 0 (.var 0)) [Y] :=
    .paper (.productBeta (.let₂Beta (branchValue_rename (packedInputValue_branchValue (Φ := Φ) Γ) (Ren.wk Γ Y))
      (.var (i := 0) rfl) (.br rfl (.var (i := 0) rfl))))
  have hσ : LSubst.HasType (Y :: Γ) [Y] L (fun _ =>
      (q.packExits.lsubst (fun _ => unpackExits L)).renameVars (lift Nat.succ)) := by
    intro i C hi
    cases i with
    | zero => cases Option.some.inj hi; exact h₂.renameVars (weaken_ren Y (Y :: Γ))
    | succ i => simp [At] at hi
  refine (Paper.Extension.Eqv.lsubstPost β opened (.br rfl (.var (i := 0) rfl)) hσ).trans ?_
  have e : (Region.br 0 (.var 0) : Region Φ).lsubst (fun _ =>
      (q.packExits.lsubst (fun _ => unpackExits L)).renameVars (lift Nat.succ)) =
      q.packExits.lsubst (fun _ => unpackExits L) := by
    change ((_ : Region Φ).renameVars (lift Nat.succ)).substVars (Tm.singleSubst (.var 0)) = _
    rw [Region.substVars_renameVars, singleton_substVars h₂]
    exact h₂.substVars_singleton_fixed rfl
  rw [e]
  have decoded : J [Y] (q.packExits.lsubst (fun _ => unpackExits L)) q L :=
    .paper (.cfgEta (.native hq.unpack_packExits))
  have lifted := decoded.substVars (Δ := Y :: Γ) (θ := Tm.var) (fun _ _ hi => .var (head_ren Y Γ hi))
  rwa [Region.substVars_var, Region.substVars_var] at lifted

theorem generated_pack_headExits {Y : τ} {q : Region Φ} (hq : ValueBranches [Y] q L)
    (g : Generated S (ofRegion S hq.packExits)) :
    Generated S (packedBoundArrow S (headExits_typed (Γ := Γ) hq.hasType)) := by
  rw [pack_headExits p hq]
  exact .comp (.snd _ _) g

section Sequencing

variable (includeSum : ∀ {Δ : VCtx τ} {r s : Region Φ} {K : LCtx τ}, Step Δ r s K → p.Eqv Δ r s K)

set_option backward.isDefEq.respectTransparency false in
include includeSum in
/-- A computed left injection evaluates its payload once, then tags it. -/
theorem generated_pack_inl {A B : τ} {a : Tm Φ} (ha : Tm.HasType Γ a A)
    (ga : Generated S (packedBoundArrow S (HasType.br (L := [A]) (ℓ := 0) rfl ha))) :
    Generated S (packedBoundArrow S (HasType.br (L := [Silmaril.coprod A B]) (ℓ := 0) rfl (.inl ha))) := by
  have hs : HasType Γ (.let₁ a (.br 0 (.inl (.var 0))) : Region Φ) [Silmaril.coprod A B] :=
    .let₁ ha (.br rfl (.inl (.var (i := 0) rfl)))
  rw [(pack_eq_iff p _ hs).2 (toLeast p ((bound p (HasType.br (L := [Silmaril.coprod A B]) (ℓ := 0) rfl (.inl ha))).trans
    (.extra (.let₁ (.inl ha) (.br rfl (.var (i := 0) rfl))) hs (Or.inr (includeSum (.inl rfl ha))))))]
  exact generated_pack_let p ha (.br rfl (.inl (.var (i := 0) rfl))) ga
    (generated_pack_head p (ValueBranches.br (L := [Silmaril.coprod A B]) (ℓ := 0) rfl (.inl (.var (i := 0) rfl)))
      (generated_branchValue _ (.inl (.var (i := 0) rfl))))

set_option backward.isDefEq.respectTransparency false in
include includeSum in
/-- A computed right injection evaluates its payload once, then tags it. -/
theorem generated_pack_inr {A B : τ} {a : Tm Φ} (ha : Tm.HasType Γ a B)
    (ga : Generated S (packedBoundArrow S (HasType.br (L := [B]) (ℓ := 0) rfl ha))) :
    Generated S (packedBoundArrow S (HasType.br (L := [Silmaril.coprod A B]) (ℓ := 0) rfl (.inr ha))) := by
  have hs : HasType Γ (.let₁ a (.br 0 (.inr (.var 0))) : Region Φ) [Silmaril.coprod A B] :=
    .let₁ ha (.br rfl (.inr (.var (i := 0) rfl)))
  rw [(pack_eq_iff p _ hs).2 (toLeast p ((bound p (HasType.br (L := [Silmaril.coprod A B]) (ℓ := 0) rfl (.inr ha))).trans
    (.extra (.let₁ (.inr ha) (.br rfl (.var (i := 0) rfl))) hs (Or.inr (includeSum (.inr rfl ha))))))]
  exact generated_pack_let p ha (.br rfl (.inr (.var (i := 0) rfl))) ga
    (generated_pack_head p (ValueBranches.br (L := [Silmaril.coprod A B]) (ℓ := 0) rfl (.inr (.var (i := 0) rfl)))
      (generated_branchValue _ (.inr (.var (i := 0) rfl))))

set_option backward.isDefEq.respectTransparency false in
include includeSum in
/-- Empty elimination at an arbitrary exit of an arbitrary ordered exit list
evaluates its operand once, then leaves through the initial arrow. -/
theorem generated_pack_abort {i : Nat} {D : τ} {a : Tm Φ} (hi : At L i D) (ha : Tm.HasType Γ a Silmaril.empty)
    (ga : Generated S (packedBoundArrow S (HasType.br (L := [Silmaril.empty]) (ℓ := 0) rfl ha))) :
    Generated S (packedBoundArrow S (HasType.br hi (.abort ha) : HasType Γ (.br i (.abort a)) L)) := by
  have hq : ValueBranches [Silmaril.empty] (.let₁ (.abort (.var 0)) (.br i (.var 0)) : Region Φ) L :=
    .let₁ (.abort (.var (i := 0) rfl)) (.br hi (.var (i := 0) rfl))
  have hs : HasType Γ (.let₁ a (.let₁ (.abort (.var 0)) (.br i (.var 0))) : Region Φ) L :=
    .let₁ ha (headExits_typed hq.hasType)
  rw [(pack_eq_iff p _ hs).2 (toLeast p ((bound p (HasType.br hi (.abort ha))).trans
    (.extra (.let₁ (.abort ha) (.br hi (.var (i := 0) rfl))) hs (Or.inr (includeSum (.abort hi ha))))))]
  exact generated_pack_let p ha (headExits_typed hq.hasType) ga
    (generated_pack_headExits p hq (.initial _))

end Sequencing

end Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedSumComposition
