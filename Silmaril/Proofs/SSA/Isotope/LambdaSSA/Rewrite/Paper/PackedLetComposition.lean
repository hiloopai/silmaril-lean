module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.Extension.Singleton.Generation.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.Extension.Singleton.ExactPacking.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Packing.Roundtrip.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Family.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.RetainedLet.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.CfgEta.Category.Tensor.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Packing.Input.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.Model.Readback.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.Model.Readback.LetComposition.Defs
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithBoundEntryEta.Thms
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Packing.Roundtrip.CfgEta.Thms
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.BranchNormalization.Thms
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Packing.Input.Destructure.Thms
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.JoinedInputPacking
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.ChosenInstructionFreeSeeds

/-! # Packed composition of unary let at arbitrary captures -/

public section

namespace Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedLetComposition

open Silmaril Silmaril.Isotope.LambdaSSA Silmaril.Isotope.LambdaSSA.Region
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity (Presentation)
open Paper.Extension.Singleton (ofRegion ofRegion_eq_iff packedBoundArrow packedBoundArrow_eq_iff)
open Silmaril.DeBruijn (lift)
open CategoryTheory CategoryTheory.Limits
open CfgEta.TypeCategory (whiskerLeftRegion whiskerLeftBody whiskerLeftBody_typed whiskerLeftRegion_typed)
open Paper.RetainedLet (diagonal)

universe u v w

variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ]

section Syntax

theorem singleton_substVars {X : τ} {L : LCtx τ} {q : Region Φ} (hq : HasType [X] q L) (θ : Nat → Tm Φ) :
    q.substVars θ = q.substVars (fun _ => θ 0) := by
  conv_lhs => rw [← hq.substVars_singleton_fixed (θ := fun _ => .var 0) rfl]
  rw [Region.substVars_comp]
  rfl

theorem singleton_renameVars {X : τ} {L : LCtx τ} {q : Region Φ} (hq : HasType [X] q L) (ρ : Nat → Nat) :
    q.renameVars ρ = q.substVars (fun _ => .var (ρ 0)) := by
  rw [Region.renameVars_eq_substVars, singleton_substVars hq]
  rfl

theorem unpack_seq (Γ : VCtx τ) {B : τ} {K : LCtx τ} {q₁ q₂ : Region Φ} (h₂ : HasType [B] q₂ K) :
    (q₁.lsubst (fun _ => q₂.renameVars (lift Nat.succ))).unpackInputs Γ =
      (q₁.unpackInputs Γ).lsubst (fun _ => q₂.renameVars (lift Nat.succ)) := by
  unfold unpackInputs
  rw [Region.substVars_lsubst]
  congr 1
  funext ℓ
  simp only [Region.mapLSubstVars]
  rw [singleton_renameVars h₂, Region.substVars_comp, singleton_substVars h₂]
  rfl

theorem fixed_renameVars {X : τ} {L : LCtx τ} {q : Region Φ} (hq : HasType [X] q L) {ρ : Nat → Nat} (h : ρ 0 = 0) :
    q.renameVars ρ = q := by
  rw [singleton_renameVars hq, h]
  exact hq.substVars_singleton_fixed rfl

/-- Decode after a sequence: the decoded tail is weakened past the head's result. -/
theorem seq_lsubst {E : τ} {K : LCtx τ} {q₁ q₂ : Region Φ} {U : Region Φ} (hU : HasType [E] U K) :
    (q₁.lsubst (fun _ => q₂.renameVars (lift Nat.succ))).lsubst (fun _ => U) =
      q₁.lsubst (fun _ => (q₂.lsubst (fun _ => U)).renameVars (lift Nat.succ)) := by
  rw [Region.lsubst_comp]
  congr 1
  funext ℓ
  simp only [Region.compLSubst]
  rw [Region.renameVars_lsubst]
  congr 1
  funext i
  simp only [Region.liftLSubstVars]
  rw [fixed_renameVars hU rfl, fixed_renameVars hU rfl]


theorem dup_whisker {X A : τ} {q : Region Φ} (hq : ValueBranches [X] q [A]) :
    Paper.Eqv [X] (diagonal.lsubst (fun _ => (whiskerLeftRegion q).renameVars (lift Nat.succ)))
      (q.lsubst (fun _ => .br 0 (.pair (.var 1) (.var 0)))) [Silmaril.product X A] := by
  let pairTerm := Tm.pair (.var 0) (.var 0) (Φ := Φ)
  let body := ((whiskerLeftBody q).renameVars (DeBruijn.liftN 2 (lift Nat.succ))).substVars
    (Tm.liftSubstN 2 (Tm.singleSubst pairTerm))
  have hp : Tm.BranchValue [X] pairTerm (Silmaril.product X X) := .pair (.var (i := 0) rfl) (.var (i := 0) rfl)
  have hb : HasType [X, X, X] body [Silmaril.product X A] :=
    ((whiskerLeftBody_typed X hq).hasType.renameVars
      ((((Ren.wk ([] : VCtx τ) X).lift (Silmaril.product X X)).lift X).lift X)).substVars
      (((Tm.Subst.HasType.single hp.hasType).lift X).lift X)
  have hβ := Paper.Eqv.productBeta (.let₂Beta (.var (i := 0) (rfl : At [X] 0 X))
    (.var (i := 0) (rfl : At [X] 0 X)) hb)
  have e1 : diagonal.lsubst (fun _ => (whiskerLeftRegion q).renameVars (lift Nat.succ)) =
      Region.let₂ pairTerm body := by
    simp only [diagonal, Region.lsubst, whiskerLeftRegion, Region.renameVars, Region.substVars]
    rfl
  have e2 : body.substVars (Tm.consSubst (.var 0) (Tm.singleSubst (.var 0))) =
      q.lsubst (fun _ => .br 0 (.pair (.var 1) (.var 0))) := by
    simp only [body, whiskerLeftBody, Region.renameVars_lsubst, Region.substVars_lsubst]
    congr 1
    · simp only [Region.renameVars_eq_substVars, Region.substVars_comp]
      rw [singleton_substVars hq.hasType]
      exact hq.hasType.substVars_singleton_fixed rfl
  rw [e1, ← e2]
  exact hβ


variable {Seed : VCtx τ → Region Φ → Region Φ → LCtx τ → Prop}

theorem retain_unpack {Γ : VCtx τ} {A : τ} {a : Tm Φ} (ha : Tm.HasType Γ a A) :
    Paper.Extension.Eqv Seed Γ
      ((diagonal.lsubst (fun _ => (whiskerLeftRegion
        ((Region.br 0 a).bindBranchArguments.packInputsDestructure Γ)).renameVars (lift Nat.succ))).unpackInputs Γ)
      (.let₁ a (.br 0 (packedInputValue (A :: Γ)))) [packedInputType (A :: Γ)] := by
  have hbr : HasType Γ (.br 0 a) [A] := .br rfl ha
  have hTa := hbr.bindBranchArguments.packInputsDestructure
  have dup := JoinedInputPacking.unpack_congr (Seed := Seed) (Γ := Γ) (.paper (dup_whisker hTa))
  refine dup.trans ?_
  have e1 : ((((Region.br 0 a).bindBranchArguments.packInputsDestructure Γ).lsubst
      (fun _ => (Region.br 0 (.pair (.var 1) (.var 0)) : Region Φ))).unpackInputs Γ) =
      (((Region.br 0 a).bindBranchArguments.packInputsDestructure Γ).unpackInputs Γ).lsubst
        (fun _ => Region.br 0 (packedInputValue (A :: Γ))) := by
    unfold unpackInputs
    rw [Region.substVars_lsubst]
    rfl
  rw [e1]
  have hσ : LSubst.HasType Γ [A] [packedInputType (A :: Γ)]
      (fun _ => (Region.br 0 (packedInputValue (A :: Γ)) : Region Φ)) := by
    intro i C hi
    cases i with
    | zero => cases Option.some.inj hi; exact .br rfl (packedInputValue_branchValue (A :: Γ)).hasType
    | succ i => simp [At] at hi
  have post := Paper.Extension.Eqv.lsubstPost (JoinedInputPacking.unpack_pack (Seed := Seed) hbr.bindBranchArguments.hasType)
    (JoinedInputPacking.unpack_valueBranches hTa) hbr.bindBranchArguments hσ
  refine post.trans ?_
  have e2 : ((Region.br 0 a).bindBranchArguments).lsubst
      (fun _ => (Region.br 0 (packedInputValue (A :: Γ)) : Region Φ)) = .let₁ a (.br 0 (packedInputValue (A :: Γ))) := by
    change Region.let₁ a (((Region.br 0 (packedInputValue (A :: Γ))).renameVars (lift Nat.succ)).substVars
      (Tm.singleSubst (.var 0))) = _
    rw [Region.substVars_renameVars]
    have id : ((Tm.singleSubst (.var 0)) ∘ lift Nat.succ : Nat → Tm Φ) = Tm.var := by
      funext i; cases i <;> rfl
    rw [id, Region.substVars_var]
  rw [e2]
  exact .refl ((HasType.let₁ ha (.br rfl (packedInputValue_branchValue (A :: Γ)).hasType)))

end Syntax

section Presented

open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure (unpacked)
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.LetComposition (packedReturn retainRegion untag)

variable {ε : Type w} [HasEff Φ ε] {pe : ε} (p : Presentation (τ := τ) (Φ := Φ) pe)

set_option hygiene false in
local notation "S" => p.Eqv
set_option hygiene false in
local notation "J" => Paper.Extension.Eqv (fun Γ r s L => p.seed Γ r s L ∨ p.Eqv Γ r s L)

variable {Γ : VCtx τ} {L : LCtx τ}

theorem toLeast {Δ : VCtx τ} {K : LCtx τ} {r s : Region Φ} (h : J Δ r s K) : S Δ r s K :=
  Paper.Extension.Singleton.Uniformity.closed.contextual h

theorem bound {Δ : VCtx τ} {K : LCtx τ} {r : Region Φ} (hr : HasType Δ r K) :
    J Δ r r.bindBranchArguments K :=
  (Paper.WithBoundEntryEta.bindBranchArguments_eqv hr).mapSeed (fun h => Or.inl (p.includesJoined (Or.inr h)))

theorem pack_eq_iff {r s : Region Φ} (hr : HasType Γ r L) (hs : HasType Γ s L) :
    packedBoundArrow S hr = packedBoundArrow S hs ↔ S Γ r s L :=
  (packedBoundArrow_eq_iff S (fun h => by cases h with
    | reentry R he hb => exact p.of_joined ((Paper.WithBoundEntryEta.reentry R he hb).mapSeed Or.inr))
    hr hs).trans (Paper.Extension.Singleton.Uniformity.eqv_iff hr hs)

theorem unpacked_valueBranches {q : Region Φ}
    (hq : ValueBranches [packedInputType Γ] q [packedExitType L]) :
    ValueBranches Γ (unpacked Γ L q) L :=
  JoinedInputPacking.unpack_valueBranches (hq.lsubst (unpackExits_valueFamily [packedInputType Γ] L))

set_option backward.isDefEq.respectTransparency false in
theorem pack_unpacked {q : Region Φ} (hq : ValueBranches [packedInputType Γ] q [packedExitType L]) :
    packedBoundArrow S (unpacked_valueBranches hq).hasType = ofRegion S hq := by
  have hR := unpacked_valueBranches (Γ := Γ) hq
  have hU : ValueBranches [packedInputType Γ] (q.lsubst (fun _ => unpackExits L)) L :=
    hq.lsubst (unpackExits_valueFamily [packedInputType Γ] L)
  have hX := hR.hasType.bindBranchArguments.packInputsDestructure
  have packed : J [packedInputType Γ]
      ((unpacked Γ L q).bindBranchArguments.packInputsDestructure Γ)
      ((unpacked Γ L q).packInputsDestructure Γ) L :=
    JoinedInputPacking.pack_congr (bound p hR.hasType).symm
  have repacked : J [packedInputType Γ] ((unpacked Γ L q).packInputsDestructure Γ)
      (q.lsubst (fun _ => unpackExits L)) L :=
    (JoinedInputPacking.repack_unpack hU.hasType).mapSeed
      (fun h => Or.inr (h.elim (ChosenInstructionFreeSeeds.includeProjection p) p.includesUnitEta))
  have exits := Paper.Extension.Eqv.lsubstPost (packed.trans repacked) hX hU
    (fun _ _ hi => (packExits_valueFamily [packedInputType Γ] L hi).hasType)
  have decoded : J [packedInputType Γ] (q.lsubst (fun _ => unpackExits L)).packExits q [packedExitType L] :=
    .paper (.cfgEta (.native hq.pack_unpackExits))
  exact (ofRegion_eq_iff S hX.packExits hq).2 (.extra hX.packExits.hasType hq.hasType
    (toLeast p (exits.trans decoded)))

/-- Compare a packed arrow with a singleton representative at the original interface. -/
theorem pack_eq_of_unpacked {r q : Region Φ} (hr : HasType Γ r L)
    (hq : ValueBranches [packedInputType Γ] q [packedExitType L]) (h : J Γ r (unpacked Γ L q) L) :
    packedBoundArrow S hr = ofRegion S hq :=
  ((pack_eq_iff p hr (unpacked_valueBranches hq).hasType).2 (toLeast p h)).trans (pack_unpacked p hq)

theorem packedReturn_typed {A : τ} {a : Tm Φ} (ha : Tm.HasType Γ a A) :
    ValueBranches [packedInputType Γ] (packedReturn Γ a) [A] :=
  (HasType.br (L := [A]) (ℓ := 0) rfl ha).bindBranchArguments.packInputsDestructure

theorem retainRegion_typed {A : τ} {a : Tm Φ} (ha : Tm.HasType Γ a A) :
    ValueBranches [packedInputType Γ] (retainRegion Γ a) [packedInputType (A :: Γ)] :=
  CfgEta.TypeCategory.seqValueBranches (Paper.RetainedLet.diagonal_typed _)
    (whiskerLeftRegion_typed _ (packedReturn_typed ha))

omit [TypeFormers τ] in
theorem weaken_ren (X : τ) (Δ : VCtx τ) : Ren [X] (X :: Δ) (lift Nat.succ) := by
  intro i C hi
  cases i with
  | zero => exact hi
  | succ i => simp [At] at hi

set_option backward.isDefEq.respectTransparency false in
/-- Unary let at an arbitrary capture and ordered exit list is the retaining
evaluation of its scrutinee followed by the packed body at the extended record. -/
theorem pack_let {A : τ} {a : Tm Φ} {r : Region Φ} (ha : Tm.HasType Γ a A) (hr : HasType (A :: Γ) r L) :
    packedBoundArrow S (HasType.let₁ ha hr) =
      ofRegion S (retainRegion_typed ha) ≫ packedBoundArrow S hr := by
  have hPr := hr.bindBranchArguments.packInputsDestructure.packExits
  have hq := CfgEta.TypeCategory.seqValueBranches (retainRegion_typed ha) hPr
  have comp : ofRegion S (retainRegion_typed ha) ≫ packedBoundArrow S hr = ofRegion S hq :=
    ((Paper.Extension.Singleton.projection S).map_comp _ _).symm.trans
      (congrArg (Paper.Extension.Singleton.projection S).map (Paper.TypeCategory.ofRegion_comp _ _ hq))
  rw [comp]
  apply pack_eq_of_unpacked p _ hq
  refine Paper.Extension.Eqv.symm ?_
  have hU : HasType [packedExitType L] (unpackExits L : Region Φ) L := unpackExits_hasType [] L
  have hX := hr.bindBranchArguments.packInputsDestructure
  have h₂ : HasType [packedInputType (A :: Γ)]
      ((r.bindBranchArguments.packInputsDestructure (A :: Γ)).packExits.lsubst (fun _ => unpackExits L)) L :=
    (hPr.lsubst (unpackExits_valueFamily [packedInputType (A :: Γ)] L)).hasType
  change J Γ ((((retainRegion Γ a).lsubst (fun _ =>
      ((r.bindBranchArguments.packInputsDestructure (A :: Γ)).packExits).renameVars (lift Nat.succ))).lsubst
        (fun _ => unpackExits L)).unpackInputs Γ) _ L
  rw [seq_lsubst hU, unpack_seq Γ h₂]
  have hσ : LSubst.HasType Γ [packedInputType (A :: Γ)] L (fun _ =>
      ((r.bindBranchArguments.packInputsDestructure (A :: Γ)).packExits.lsubst
        (fun _ => unpackExits L)).renameVars (lift Nat.succ)) := by
    intro i C hi
    cases i with
    | zero => cases Option.some.inj hi; exact h₂.renameVars (weaken_ren _ Γ)
    | succ i => simp [At] at hi
  have retained : ValueBranches Γ (.let₁ a (.br 0 (packedInputValue (A :: Γ)))) [packedInputType (A :: Γ)] :=
    .let₁ ha (.br rfl (packedInputValue_branchValue (A :: Γ)))
  have step₁ := Paper.Extension.Eqv.lsubstPost (retain_unpack (Seed := fun Γ r s L => p.seed Γ r s L ∨ p.Eqv Γ r s L) ha)
    (JoinedInputPacking.unpack_valueBranches (retainRegion_typed ha)) retained hσ
  refine step₁.trans ?_
  have e : (Region.let₁ a (.br 0 (packedInputValue (A :: Γ)))).lsubst (fun _ =>
      ((r.bindBranchArguments.packInputsDestructure (A :: Γ)).packExits.lsubst
        (fun _ => unpackExits L)).renameVars (lift Nat.succ)) =
      .let₁ a (((r.bindBranchArguments.packInputsDestructure (A :: Γ)).packExits.lsubst
        (fun _ => unpackExits L)).unpackInputs (A :: Γ)) := by
    change Region.let₁ a ((((_ : Region Φ).renameVars (lift Nat.succ)).renameVars (lift Nat.succ)).substVars
      (Tm.singleSubst (packedInputValue (A :: Γ)))) = _
    congr 1
    unfold unpackInputs
    simp only [Region.renameVars_eq_substVars, Region.substVars_comp]
    rw [singleton_substVars h₂, singleton_substVars h₂ (Tm.singleSubst _)]
    rfl
  rw [e]
  refine .let₁ ha ?_
  refine (JoinedInputPacking.unpack_congr (.paper (.cfgEta (.native hX.unpack_packExits)))).trans ?_
  exact (JoinedInputPacking.unpack_pack hr.bindBranchArguments.hasType).trans (bound p hr).symm

theorem tag_typed (D : τ) :
    ValueBranches [D] (.br 0 (.inl (.var 0)) : Region Φ) [packedExitType [D]] :=
  .br (ℓ := 0) rfl (.inl (.var (i := 0) rfl))

set_option backward.isDefEq.respectTransparency false in
/-- Sequencing with a singleton-exit region is a composite of singleton arrows. -/
theorem ofRegion_seq {X B D : τ} {q₁ q₂ : Region Φ} (h₁ : ValueBranches [X] q₁ [B])
    (h₂ : ValueBranches [B] q₂ [D]) :
    ofRegion S (CfgEta.TypeCategory.seqValueBranches h₁ h₂) = ofRegion S h₁ ≫ ofRegion S h₂ :=
  (congrArg (Paper.Extension.Singleton.projection S).map
    (Paper.TypeCategory.ofRegion_comp _ _ (CfgEta.TypeCategory.seqValueBranches h₁ h₂))).symm.trans
    ((Paper.Extension.Singleton.projection S).map_comp _ _)

set_option backward.isDefEq.respectTransparency false in
/-- The packed return is the untagged packed return followed by the exit tag. -/
theorem pack_return {A : τ} {a : Tm Φ} (ha : Tm.HasType Γ a A) :
    packedBoundArrow S (HasType.br (L := [A]) (ℓ := 0) rfl ha) =
      ofRegion S (packedReturn_typed ha) ≫ ofRegion S (tag_typed (Φ := Φ) A) := by
  rw [← ofRegion_seq p]
  apply (ofRegion_eq_iff S _ _).2
  refine .paper (.lsubstCongr (packedReturn_typed ha) ?_)
  intro i C hi
  cases i with
  | zero => cases Option.some.inj hi; exact Paper.Eqv.refl (.br (ℓ := 0) rfl (.inl (.var (i := 0) rfl)))
  | succ i => simp [At] at hi

set_option backward.isDefEq.respectTransparency false in
theorem tag_untag (A : τ) : ofRegion S (tag_typed (Φ := Φ) A) ≫ untag p A = 𝟙 _ := by
  have h : ofRegion S (tag_typed (Φ := Φ) A) = (Paper.Extension.Singleton.sumCofan S A Silmaril.empty).inl := by
    change _ = (Paper.Extension.Singleton.projection S).map (Paper.TypeCategory.sumCofan A Silmaril.empty).inl
    rw [Paper.TypeCategory.sumCofan_inl]
  rw [h]
  exact (Paper.Extension.Singleton.sumCofanIsColimit S A Silmaril.empty).fac _ ⟨WalkingPair.left⟩

theorem packedReturn_eq {A : τ} {a : Tm Φ} (ha : Tm.HasType Γ a A) :
    ofRegion S (packedReturn_typed ha) =
      packedBoundArrow S (HasType.br (L := [A]) (ℓ := 0) rfl ha) ≫ untag p A := by
  rw [pack_return p ha, Category.assoc, tag_untag, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- Retention is the diagonal followed by the packed return on the right factor. -/
theorem retain_eq {A : τ} {a : Tm Φ} (ha : Tm.HasType Γ a A) :
    ofRegion S (retainRegion_typed ha) =
      Paper.Extension.Singleton.diagonalArrow S (Paper.Extension.Singleton.ofType S (packedInputType Γ)) ≫
        (Paper.Extension.Singleton.whiskerLeftFunctor S
          (Paper.Extension.Singleton.ofType S (packedInputType Γ))).map (ofRegion S (packedReturn_typed ha)) := by
  rw [ofRegion_seq p (Paper.RetainedLet.diagonal_typed _)]
  congr 1
  exact ((Paper.Extension.Singleton.whiskerLeft_map S (Paper.TypeCategory.ofRegion (packedReturn_typed ha))).trans
    (congrArg (Paper.Extension.Singleton.projection S).map
      (Paper.TypeCategory.whiskerLeft_ofRegion _ (packedReturn_typed ha)))).symm

/-- Decoding the tags of a sequenced exit recovers the region before the tag. -/
theorem untag_decode {X D : τ} {q : Region Φ} (hq : ValueBranches [X] q [D]) :
    J [X] ((q.lsubst (fun _ => (Region.br 0 (.inl (.var 0)) : Region Φ).renameVars (lift Nat.succ))).lsubst
      (fun _ => unpackExits [D])) q [D] := by
  have hseq := CfgEta.TypeCategory.seqValueBranches hq (tag_typed (Φ := Φ) D)
  have tagged : J [X] (q.lsubst (fun _ => (Region.br 0 (.inl (.var 0)) : Region Φ).renameVars (lift Nat.succ)))
      q.packExits [packedExitType [D]] := by
    refine .paper (.lsubstCongr hq ?_)
    intro i C hi
    cases i with
    | zero => cases Option.some.inj hi; exact Paper.Eqv.refl (.br (ℓ := 0) rfl (.inl (.var (i := 0) rfl)))
    | succ i => simp [At] at hi
  exact (Paper.Extension.Eqv.lsubstPost tagged hseq hq.packExits
    (fun _ _ hi => (unpackExits_valueFamily [X] [D] hi).hasType)).trans
      (.paper (.cfgEta (.native hq.unpack_packExits)))

omit [HasTy Φ τ] in
theorem branchValue_rename {Δ Δ' : VCtx τ} {a : Tm Φ} {A : τ} (ha : Tm.BranchValue Δ a A) {ρ : Nat → Nat}
    (hρ : Ren Δ Δ' ρ) : Tm.BranchValue Δ' (a.rename ρ) A := by
  induction ha with
  | var hi => exact .var (hρ hi)
  | unit => exact .unit
  | pair _ _ iha ihb => exact .pair iha ihb
  | inl _ ih => exact .inl ih
  | inr _ ih => exact .inr ih

omit [TypeFormers τ] in
theorem head_ren (Y : τ) (Δ : VCtx τ) : Ren [Y] (Y :: Δ) id := by
  intro i C hi
  cases i with
  | zero => exact hi
  | succ i => simp [At] at hi

theorem head_typed {Y D : τ} {q : Region Φ} (hq : HasType [Y] q [D]) : HasType (Y :: Γ) q [D] := by
  simpa only [Region.renameVars_id] using hq.renameVars (head_ren Y Γ)

set_option backward.isDefEq.respectTransparency false in
/-- At an arbitrary capture, a region that reads only the newest variable is
the record's second projection followed by that region and the exit tag. -/
theorem pack_head {Y D : τ} {q : Region Φ} (hq : ValueBranches [Y] q [D]) :
    packedBoundArrow S (head_typed (Γ := Γ) hq.hasType) =
      Paper.Extension.Singleton.productSnd S (packedInputType Γ) Y ≫ ofRegion S hq ≫
        ofRegion S (tag_typed (Φ := Φ) D) := by
  have hsnd := CfgEta.TypeCategory.productSndBranches (Φ := Φ) (packedInputType Γ) Y
  have hsq := CfgEta.TypeCategory.seqValueBranches hsnd hq
  rw [← Category.assoc, ← ofRegion_seq p hsnd hq, ← ofRegion_seq p hsq (tag_typed D)]
  apply pack_eq_of_unpacked p
  refine Paper.Extension.Eqv.symm ?_
  have decoded := JoinedInputPacking.unpack_congr (Γ := Y :: Γ) (untag_decode p hsq)
  refine decoded.trans ?_
  rw [unpack_seq (Y :: Γ) hq.hasType]
  have hpv := packedInputValue_branchValue (Φ := Φ) (Y :: Γ)
  have opened : ValueBranches (Y :: Γ) (unpackInputs (Y :: Γ) (Region.let₂ (.var 0) (.br 0 (.var 0)) : Region Φ)) [Y] :=
    JoinedInputPacking.unpack_valueBranches hsnd
  have β : J (Y :: Γ) (unpackInputs (Y :: Γ) (Region.let₂ (.var 0) (.br 0 (.var 0)) : Region Φ))
      (.br 0 (.var 0)) [Y] := by
    exact .paper (.productBeta (.let₂Beta (branchValue_rename (packedInputValue_branchValue (Φ := Φ) Γ) (Ren.wk Γ Y))
      (.var (i := 0) rfl) (.br rfl (.var (i := 0) rfl))))
  have hσ : LSubst.HasType (Y :: Γ) [Y] [D] (fun _ => q.renameVars (lift Nat.succ)) := by
    intro i C hi
    cases i with
    | zero => cases Option.some.inj hi; exact hq.hasType.renameVars (weaken_ren Y (Y :: Γ))
    | succ i => simp [At] at hi
  refine (Paper.Extension.Eqv.lsubstPost β opened (.br rfl (.var (i := 0) rfl)) hσ).trans ?_
  have e : (Region.br 0 (.var 0) : Region Φ).lsubst (fun _ => q.renameVars (lift Nat.succ)) = q := by
    change (q.renameVars (lift Nat.succ)).substVars (Tm.singleSubst (.var 0)) = q
    rw [Region.substVars_renameVars, singleton_substVars hq.hasType]
    exact hq.hasType.substVars_singleton_fixed rfl
  rw [e]
  exact .paper (.refl (head_typed hq.hasType))

/-- The packed body at the original interface after decoding its exits. -/
theorem decoded_body {r : Region Φ} (hr : HasType Γ r L) :
    J Γ (((r.bindBranchArguments.packInputsDestructure Γ).packExits.lsubst (fun _ => unpackExits L)).unpackInputs Γ)
      r L :=
  (JoinedInputPacking.unpack_congr (.paper (.cfgEta (.native hr.bindBranchArguments.packInputsDestructure.unpack_packExits)))).trans
    ((JoinedInputPacking.unpack_pack hr.bindBranchArguments.hasType).trans (bound p hr).symm)

set_option backward.isDefEq.respectTransparency false in
/-- Weakening by a new newest capture is the first projection of the record
followed by the original packed arrow. -/
theorem pack_weaken (A : τ) {r : Region Φ} (hr : HasType Γ r L) :
    packedBoundArrow S (hr.renameVars (Ren.wk Γ A)) =
      Paper.Extension.Singleton.productFst S (packedInputType Γ) A ≫ packedBoundArrow S hr := by
  have hfst := CfgEta.TypeCategory.productFstBranches (Φ := Φ) (packedInputType Γ) A
  have hPr := hr.bindBranchArguments.packInputsDestructure.packExits
  refine Eq.trans ?_ (ofRegion_seq p hfst hPr)
  apply pack_eq_of_unpacked p
  refine Paper.Extension.Eqv.symm ?_
  have hU : HasType [packedExitType L] (unpackExits L : Region Φ) L := unpackExits_hasType [] L
  have h₂ : HasType [packedInputType Γ]
      ((r.bindBranchArguments.packInputsDestructure Γ).packExits.lsubst (fun _ => unpackExits L)) L :=
    (hPr.lsubst (unpackExits_valueFamily [packedInputType Γ] L)).hasType
  change J (A :: Γ) (((((Region.let₂ (.var 0) (.br 0 (.var 1)) : Region Φ)).lsubst (fun _ =>
      ((r.bindBranchArguments.packInputsDestructure Γ).packExits).renameVars (lift Nat.succ))).lsubst
        (fun _ => unpackExits L)).unpackInputs (A :: Γ)) _ L
  rw [seq_lsubst hU, unpack_seq (A :: Γ) h₂]
  have opened : ValueBranches (A :: Γ) (unpackInputs (A :: Γ) (Region.let₂ (.var 0) (.br 0 (.var 1)) : Region Φ))
      [packedInputType Γ] :=
    JoinedInputPacking.unpack_valueBranches hfst
  have hl := branchValue_rename (packedInputValue_branchValue (Φ := Φ) Γ) (Ren.wk Γ A)
  have β : J (A :: Γ) (unpackInputs (A :: Γ) (Region.let₂ (.var 0) (.br 0 (.var 1)) : Region Φ))
      (.br 0 ((packedInputValue Γ).rename Nat.succ)) [packedInputType Γ] :=
    .paper (.productBeta (.let₂Beta hl (.var (i := 0) rfl) (.br rfl (.var (i := 1) rfl))))
  have hσ : LSubst.HasType (A :: Γ) [packedInputType Γ] L (fun _ =>
      ((r.bindBranchArguments.packInputsDestructure Γ).packExits.lsubst
        (fun _ => unpackExits L)).renameVars (lift Nat.succ)) := by
    intro i C hi
    cases i with
    | zero => cases Option.some.inj hi; exact h₂.renameVars (weaken_ren _ (A :: Γ))
    | succ i => simp [At] at hi
  refine (Paper.Extension.Eqv.lsubstPost β opened (.br rfl hl) hσ).trans ?_
  have shifted := (decoded_body p hr).substVars (Δ := A :: Γ) (θ := fun i => .var (i + 1))
    (fun _ _ hi => .var hi)
  have e₁ : (Region.br 0 ((packedInputValue Γ).rename Nat.succ) : Region Φ).lsubst (fun _ =>
      ((r.bindBranchArguments.packInputsDestructure Γ).packExits.lsubst
        (fun _ => unpackExits L)).renameVars (lift Nat.succ)) =
      (((r.bindBranchArguments.packInputsDestructure Γ).packExits.lsubst
        (fun _ => unpackExits L)).unpackInputs Γ).substVars (fun i => .var (i + 1)) := by
    change ((_ : Region Φ).renameVars (lift Nat.succ)).substVars (Tm.singleSubst ((packedInputValue Γ).rename Nat.succ)) = _
    unfold unpackInputs
    rw [Region.substVars_renameVars, Region.substVars_comp, singleton_substVars h₂,
      singleton_substVars h₂ (fun i => Tm.subst (fun i => .var (i + 1)) (Tm.singleSubst (packedInputValue Γ) i))]
    congr 1
    funext i
    exact Tm.rename_eq_subst _ _
  have e₂ : r.substVars (fun i => .var (i + 1)) = r.renameVars Nat.succ := by
    rw [Region.renameVars_eq_substVars]
    rfl
  rw [e₁, ← e₂]
  exact shifted

open CfgEta.TypeCategory (whiskerRightRegion whiskerRightBody whiskerRightBody_typed whiskerRightRegion_typed) in
set_option backward.isDefEq.respectTransparency false in
/-- Returning the two newest captures as a pair drops the older record:
right whiskering of the second projection followed by the exit tag. -/
theorem pack_newestPair (A B : τ) :
    packedBoundArrow S (HasType.br (L := [Silmaril.product A B]) (ℓ := 0) rfl
      (.pair (.var (Γ := B :: A :: Γ) (i := 1) rfl) (.var (i := 0) rfl)) : HasType (B :: A :: Γ)
        (.br 0 (.pair (.var 1) (.var 0)) : Region Φ) [Silmaril.product A B]) =
      ofRegion S (whiskerRightRegion_typed B (CfgEta.TypeCategory.productSndBranches (Φ := Φ) (packedInputType Γ) A)) ≫
        ofRegion S (tag_typed (Φ := Φ) (Silmaril.product A B)) := by
  have hsnd := CfgEta.TypeCategory.productSndBranches (Φ := Φ) (packedInputType Γ) A
  have hwr := whiskerRightRegion_typed B hsnd
  rw [← ofRegion_seq p hwr (tag_typed _)]
  apply pack_eq_of_unpacked p
  refine Paper.Extension.Eqv.symm ?_
  refine (JoinedInputPacking.unpack_congr (Γ := B :: A :: Γ) (untag_decode p hwr)).trans ?_
  have hR := packedInputValue_branchValue (Φ := Φ) (B :: A :: Γ)
  have hc := branchValue_rename (packedInputValue_branchValue (Φ := Φ) (A :: Γ)) (Ren.wk (A :: Γ) B)
  have hθ : Tm.Subst.HasType [packedInputType (B :: A :: Γ)] (B :: A :: Γ)
      (Tm.singleSubst (packedInputValue (B :: A :: Γ) : Tm Φ)) := by
    intro i C hi
    cases i with
    | zero => cases Option.some.inj hi; exact hR.hasType
    | succ i => simp [At] at hi
  have hbody := (whiskerRightBody_typed B hsnd).hasType.substVars
    ((hθ.lift (Silmaril.product (packedInputType Γ) A)).lift B)
  have β₁ := Paper.Eqv.productBeta (.let₂Beta hc (.var (i := 0) (rfl : At (B :: A :: Γ) 0 B)) hbody)
  refine (Paper.Extension.Eqv.paper β₁).trans ?_
  have hX := branchValue_rename (branchValue_rename (packedInputValue_branchValue (Φ := Φ) Γ) (Ren.wk Γ A))
    (Ren.wk (A :: Γ) B)
  have inner : ValueBranches (B :: A :: Γ)
      (.let₂ (.pair (((packedInputValue Γ).rename Nat.succ).rename Nat.succ) (.var 1)) (.br 0 (.var 0)) : Region Φ) [A] :=
    .let₂ (Tm.BranchValue.pair hX (.var (i := 1) rfl)).hasType (.br rfl (.var (i := 0) rfl))
  have β₂ : J (B :: A :: Γ)
      (.let₂ (.pair (((packedInputValue Γ).rename Nat.succ).rename Nat.succ) (.var 1)) (.br 0 (.var 0)) : Region Φ)
      (.br 0 (.var 1)) [A] :=
    .paper (.productBeta (.let₂Beta hX (.var (i := 1) rfl) (.br rfl (.var (i := 0) rfl))))
  have hσ : LSubst.HasType (B :: A :: Γ) [A] [Silmaril.product A B]
      (fun _ => (Region.br 0 (.pair (.var 0) (.var 1)) : Region Φ)) := by
    intro i C hi
    cases i with
    | zero => cases Option.some.inj hi; exact .br rfl (.pair (.var (i := 0) rfl) (.var (i := 1) rfl))
    | succ i => simp [At] at hi
  exact Paper.Extension.Eqv.lsubstPost β₂ inner (.br rfl (.var (i := 1) rfl)) hσ

section Generation

open Paper.Extension.Singleton.Generation (Generated generated_branchValue)

theorem generated_untag (A : τ) : Generated S (untag p A) :=
  .copair (.id A) (.initial _)

/-- Generation is closed under unary let at arbitrary captures and exits. -/
theorem generated_pack_let {A : τ} {a : Tm Φ} {r : Region Φ} (ha : Tm.HasType Γ a A) (hr : HasType (A :: Γ) r L)
    (ga : Generated S (packedBoundArrow S (HasType.br (L := [A]) (ℓ := 0) rfl ha)))
    (gr : Generated S (packedBoundArrow S hr)) :
    Generated S (packedBoundArrow S (HasType.let₁ ha hr)) := by
  rw [pack_let p ha hr, retain_eq p ha, packedReturn_eq p ha]
  exact .comp (.comp (.copy _) (.left _ (.comp ga (generated_untag p A)))) gr

theorem generated_pack_weaken (A : τ) {r : Region Φ} (hr : HasType Γ r L)
    (g : Generated S (packedBoundArrow S hr)) :
    Generated S (packedBoundArrow S (hr.renameVars (Ren.wk Γ A))) := by
  rw [pack_weaken p A hr]
  exact .comp (.fst _ _) g

theorem generated_pack_head {Y D : τ} {q : Region Φ} (hq : ValueBranches [Y] q [D])
    (g : Generated S (ofRegion S hq)) :
    Generated S (packedBoundArrow S (head_typed (Γ := Γ) hq.hasType)) := by
  rw [pack_head p hq]
  exact .comp (.snd _ _) (.comp g (generated_branchValue _ (.inl (.var (i := 0) rfl))))

/-- A returned term is generated exactly when its once-bound return is. -/
theorem generated_pack_return_iff {A : τ} {a : Tm Φ} (ha : Tm.HasType Γ a A)
    (hb : HasType Γ (Region.br 0 a).bindBranchArguments [A]) :
    Generated S (packedBoundArrow S (HasType.br (L := [A]) (ℓ := 0) rfl ha)) ↔
      Generated S (packedBoundArrow S hb) := by
  rw [(pack_eq_iff p _ hb).2 (toLeast p (bound p (HasType.br (L := [A]) (ℓ := 0) rfl ha)))]

end Generation

end Presented

end Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedLetComposition
