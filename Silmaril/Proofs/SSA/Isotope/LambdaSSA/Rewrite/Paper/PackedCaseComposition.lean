module

public import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedLetComposition
public import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedSumComposition
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.RetainedCase.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithCaseBind.Defs
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.JoinedInputPacking

/-! # Packed case dispatch at arbitrary captures -/

public section

namespace Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedCaseComposition

open Silmaril Silmaril.Isotope.LambdaSSA Silmaril.Isotope.LambdaSSA.Region
open Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity (Presentation)
open Paper.Extension.Singleton (ofRegion packedBoundArrow)
open Paper.Extension.Singleton.ValueCoproducts (exactCopair)
open Paper.Extension.Singleton.Generation (Generated generated_branchValue)
open Paper.RetainedCase (boundCase boundCase_hasType)
open CfgEta.TypeCategory.Retained (distributorRegion distributorRegion_typed)
open Silmaril.DeBruijn (lift)
open PackedLetComposition PackedSumComposition
open CategoryTheory

universe u v w

variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ]
  {ε : Type w} [HasEff Φ ε] {pe : ε} (p : Presentation (τ := τ) (Φ := Φ) pe)

set_option hygiene false in
local notation "S" => p.Eqv
set_option hygiene false in
local notation "J" => Paper.Extension.Eqv (fun Γ r s L => p.seed Γ r s L ∨ p.Eqv Γ r s L)

variable {Γ : VCtx τ} {L : LCtx τ}

set_option backward.isDefEq.respectTransparency false in
/-- A decoded packed arm, substituted at the distributed record of an older
capture and the newly exposed sum component, is the arm weakened past the sum. -/
theorem decoded_arm (C D : τ) {q : Region Φ} (hq : HasType (C :: Γ) q L) :
    J (C :: D :: Γ) (((q.bindBranchArguments.packInputsDestructure (C :: Γ)).packExits.lsubst
        (fun _ => unpackExits L)).substVars
          (Tm.singleSubst (.pair (((packedInputValue Γ).rename Nat.succ).rename Nat.succ) (.var 0))))
      (q.renameVars (lift Nat.succ)) L := by
  have hQ : HasType [packedInputType (C :: Γ)] ((q.bindBranchArguments.packInputsDestructure (C :: Γ)).packExits.lsubst
      (fun _ => unpackExits L)) L :=
    (hq.bindBranchArguments.packInputsDestructure.packExits.lsubst
      (unpackExits_valueFamily [packedInputType (C :: Γ)] L)).hasType
  have shifted := (decoded_body p hq).substVars (Δ := C :: D :: Γ) (θ := Tm.var ∘ lift Nat.succ)
    (fun _ _ hi => .var (((Ren.wk Γ D).lift C) hi))
  have e₁ : (((q.bindBranchArguments.packInputsDestructure (C :: Γ)).packExits.lsubst
        (fun _ => unpackExits L)).unpackInputs (C :: Γ)).substVars (Tm.var ∘ lift Nat.succ) =
      ((q.bindBranchArguments.packInputsDestructure (C :: Γ)).packExits.lsubst
        (fun _ => unpackExits L)).substVars
          (Tm.singleSubst (.pair (((packedInputValue Γ).rename Nat.succ).rename Nat.succ) (.var 0))) := by
    unfold unpackInputs
    rw [Region.substVars_comp, singleton_substVars hQ, singleton_substVars hQ (Tm.singleSubst _)]
    congr 1
    funext _
    change Tm.pair (Tm.subst (Tm.var ∘ lift Nat.succ) ((packedInputValue Γ).rename Nat.succ)) (.var 0) = _
    rw [← Tm.rename_eq_subst]
    simp only [Tm.rename_comp]
    rfl
  have e₂ : q.substVars (Tm.var ∘ lift Nat.succ) = q.renameVars (lift Nat.succ) :=
    (Region.renameVars_eq_substVars _ _).symm
  rw [← e₁, ← e₂]
  exact shifted

set_option backward.isDefEq.respectTransparency false in
/-- Case on the newest sum capture distributes the record over the sum and
then runs the packed arm at its extended record. -/
theorem pack_caseHead {A B : τ} {l r : Region Φ} (hl : HasType (A :: Γ) l L) (hr : HasType (B :: Γ) r L) :
    packedBoundArrow S (boundCase_hasType hl hr) =
      ofRegion S (distributorRegion_typed (Φ := Φ) (packedInputType Γ) A B) ≫
        exactCopair S (packedBoundArrow S hl) (packedBoundArrow S hr) := by
  have hd := distributorRegion_typed (Φ := Φ) (packedInputType Γ) A B
  have hPl := hl.bindBranchArguments.packInputsDestructure.packExits
  have hPr := hr.bindBranchArguments.packInputsDestructure.packExits
  have hc := CfgEta.TypeCategory.caseValueBranches hPl hPr
  have ec : exactCopair S (packedBoundArrow S hl) (packedBoundArrow S hr) = ofRegion S hc :=
    Paper.Extension.Singleton.Generation.exactCopair_ofRegion S hPl hPr
  rw [ec]
  refine Eq.trans ?_ (ofRegion_seq p hd hc)
  apply pack_eq_of_unpacked p
  refine Paper.Extension.Eqv.symm ?_
  have hUx : HasType [packedExitType L] (unpackExits L : Region Φ) L := unpackExits_hasType [] L
  have h₂ := (hc.lsubst (unpackExits_valueFamily _ L)).hasType
  change J (Silmaril.coprod A B :: Γ) ((((distributorRegion : Region Φ).lsubst (fun _ =>
      (Region.case (.var 0) (((l.bindBranchArguments.packInputsDestructure (A :: Γ)).packExits).renameVars (lift Nat.succ))
        (((r.bindBranchArguments.packInputsDestructure (B :: Γ)).packExits).renameVars (lift Nat.succ))).renameVars
          (lift Nat.succ))).lsubst (fun _ => unpackExits L)).unpackInputs (Silmaril.coprod A B :: Γ)) _ L
  rw [seq_lsubst hUx, unpack_seq _ h₂]
  have e : ((distributorRegion : Region Φ).unpackInputs (Silmaril.coprod A B :: Γ)) =
      .let₂ (.pair ((packedInputValue Γ).rename Nat.succ) (.var 0))
        ((Region.case (.var 0) (.br 0 (.inl (.pair (.var 2) (.var 0)))) (.br 0 (.inr (.pair (.var 2) (.var 0)))) :
          Region Φ).substVars
          (Tm.liftSubstN 2 (Tm.singleSubst (packedInputValue (Silmaril.coprod A B :: Γ))))) := rfl
  rw [e]
  have hl0 := branchValue_rename (packedInputValue_branchValue (Φ := Φ) Γ) (Ren.wk Γ (Silmaril.coprod A B))
  have hR := packedInputValue_branchValue (Φ := Φ) (Silmaril.coprod A B :: Γ)
  have hθ : Tm.Subst.HasType [packedInputType (Silmaril.coprod A B :: Γ)] (Silmaril.coprod A B :: Γ)
      (Tm.singleSubst (packedInputValue (Silmaril.coprod A B :: Γ) : Tm Φ)) := by
    intro i C hi
    cases i with
    | zero => cases Option.some.inj hi; exact hR.hasType
    | succ i => simp [At] at hi
  have hinner : HasType [Silmaril.coprod A B, packedInputType Γ, packedInputType (Silmaril.coprod A B :: Γ)]
      (Region.case (.var 0) (.br 0 (.inl (.pair (.var 2) (.var 0)))) (.br 0 (.inr (.pair (.var 2) (.var 0)))) :
        Region Φ)
      [Silmaril.coprod (Silmaril.product (packedInputType Γ) A) (Silmaril.product (packedInputType Γ) B)] :=
    .case (.var (i := 0) rfl) (.br rfl (.inl (.pair (.var (i := 2) rfl) (.var (i := 0) rfl))))
      (.br rfl (.inr (.pair (.var (i := 2) rfl) (.var (i := 0) rfl))))
  have hinner' := hinner.substVars ((hθ.lift (packedInputType Γ)).lift (Silmaril.coprod A B))
  have β₀ := Paper.Eqv.productBeta (.let₂Beta hl0 (.var (i := 0) (rfl : At (Silmaril.coprod A B :: Γ) 0 _)) hinner')
  have hR0 := e ▸ JoinedInputPacking.unpack_valueBranches (Γ := Silmaril.coprod A B :: Γ) hd
  let c : Tm Φ := (((packedInputValue Γ).rename Nat.succ).rename Nat.succ)
  have eR1 : ((Region.case (.var 0) (.br 0 (.inl (.pair (.var 2) (.var 0)))) (.br 0 (.inr (.pair (.var 2) (.var 0)))) :
          Region Φ).substVars
          (Tm.liftSubstN 2 (Tm.singleSubst (packedInputValue (Silmaril.coprod A B :: Γ))))).substVars
        (Tm.consSubst (.var 0) (Tm.singleSubst ((packedInputValue Γ).rename Nat.succ))) =
      .case (.var 0) (.br 0 (.inl (.pair c (.var 0)))) (.br 0 (.inr (.pair c (.var 0)))) := by
    rw [Region.substVars_comp]
    rfl
  have hcA := branchValue_rename hl0 (Ren.wk _ A)
  have hcB := branchValue_rename hl0 (Ren.wk _ B)
  have hR1 : ValueBranches (Silmaril.coprod A B :: Γ)
      (.case (.var 0) (.br 0 (.inl (.pair c (.var 0)))) (.br 0 (.inr (.pair c (.var 0)))) : Region Φ)
      [Silmaril.coprod (Silmaril.product (packedInputType Γ) A) (Silmaril.product (packedInputType Γ) B)] :=
    .case (.var (i := 0) rfl) (.br rfl (.inl (.pair hcA (.var (i := 0) rfl))))
      (.br rfl (.inr (.pair hcB (.var (i := 0) rfl))))
  have β : Paper.Eqv (Silmaril.coprod A B :: Γ) (.let₂ (.pair ((packedInputValue Γ).rename Nat.succ) (.var 0))
        ((Region.case (.var 0) (.br 0 (.inl (.pair (.var 2) (.var 0)))) (.br 0 (.inr (.pair (.var 2) (.var 0)))) :
          Region Φ).substVars
          (Tm.liftSubstN 2 (Tm.singleSubst (packedInputValue (Silmaril.coprod A B :: Γ))))))
      (.case (.var 0) (.br 0 (.inl (.pair c (.var 0)))) (.br 0 (.inr (.pair c (.var 0)))))
      [Silmaril.coprod (Silmaril.product (packedInputType Γ) A) (Silmaril.product (packedInputType Γ) B)] := by
    rw [← eR1]
    exact β₀
  have hσ : LSubst.HasType (Silmaril.coprod A B :: Γ)
      [Silmaril.coprod (Silmaril.product (packedInputType Γ) A) (Silmaril.product (packedInputType Γ) B)] L
      (fun _ => ((Region.case (.var 0)
        (((l.bindBranchArguments.packInputsDestructure (A :: Γ)).packExits).renameVars (lift Nat.succ))
        (((r.bindBranchArguments.packInputsDestructure (B :: Γ)).packExits).renameVars (lift Nat.succ))).lsubst
          (fun _ => unpackExits L)).renameVars (lift Nat.succ)) := by
    intro i C hi
    cases i with
    | zero => cases Option.some.inj hi; exact h₂.renameVars (weaken_ren _ _)
    | succ i => simp [At] at hi
  refine (Paper.Extension.Eqv.lsubstPost (.paper β) hR0 hR1 hσ).trans ?_
  have hQL : HasType [packedInputType (A :: Γ)] ((l.bindBranchArguments.packInputsDestructure (A :: Γ)).packExits.lsubst
      (fun _ => unpackExits L)) L := (hPl.lsubst (unpackExits_valueFamily _ L)).hasType
  have hQR : HasType [packedInputType (B :: Γ)] ((r.bindBranchArguments.packInputsDestructure (B :: Γ)).packExits.lsubst
      (fun _ => unpackExits L)) L := (hPr.lsubst (unpackExits_valueFamily _ L)).hasType
  have eZ : (Region.case (.var 0)
        (((l.bindBranchArguments.packInputsDestructure (A :: Γ)).packExits).renameVars (lift Nat.succ))
        (((r.bindBranchArguments.packInputsDestructure (B :: Γ)).packExits).renameVars (lift Nat.succ))).lsubst
          (fun _ => unpackExits L) =
      .case (.var 0)
        (((l.bindBranchArguments.packInputsDestructure (A :: Γ)).packExits.lsubst (fun _ => unpackExits L)).renameVars
          (lift Nat.succ))
        (((r.bindBranchArguments.packInputsDestructure (B :: Γ)).packExits.lsubst (fun _ => unpackExits L)).renameVars
          (lift Nat.succ)) := by
    have f₁ : (fun ℓ : Nat => ((fun _ : Nat => unpackExits L) ℓ : Region Φ).renameVars (lift (lift Nat.succ))) =
        fun _ : Nat => unpackExits L := funext fun _ => fixed_renameVars hUx rfl
    have f₂ : Region.liftLSubstVars (fun _ : Nat => (unpackExits L : Region Φ)) = fun _ : Nat => unpackExits L :=
      funext fun _ => fixed_renameVars hUx rfl
    rw [Region.renameVars_lsubst, Region.renameVars_lsubst, f₁]
    change Region.case _ (Region.lsubst (Region.liftLSubstVars _) _) (Region.lsubst (Region.liftLSubstVars _) _) = _
    rw [f₂]
  rw [eZ]
  have hZ : HasType [Silmaril.coprod (packedInputType (A :: Γ)) (packedInputType (B :: Γ))]
      (.case (.var 0)
        (((l.bindBranchArguments.packInputsDestructure (A :: Γ)).packExits.lsubst (fun _ => unpackExits L)).renameVars
          (lift Nat.succ))
        (((r.bindBranchArguments.packInputsDestructure (B :: Γ)).packExits.lsubst (fun _ => unpackExits L)).renameVars
          (lift Nat.succ))) L :=
    .case (.var (i := 0) rfl) (hQL.renameVars (weaken_ren _ _)) (hQR.renameVars (weaken_ren _ _))
  have eArm : ∀ w : Tm Φ, (Region.br 0 w : Region Φ).lsubst (Region.liftLSubstVars (fun _ =>
      (Region.case (.var 0)
        (((l.bindBranchArguments.packInputsDestructure (A :: Γ)).packExits.lsubst (fun _ => unpackExits L)).renameVars
          (lift Nat.succ))
        (((r.bindBranchArguments.packInputsDestructure (B :: Γ)).packExits.lsubst (fun _ => unpackExits L)).renameVars
          (lift Nat.succ))).renameVars (lift Nat.succ))) =
      .case w ((l.bindBranchArguments.packInputsDestructure (A :: Γ)).packExits.lsubst (fun _ => unpackExits L))
        ((r.bindBranchArguments.packInputsDestructure (B :: Γ)).packExits.lsubst (fun _ => unpackExits L)) := by
    intro w
    change (((Region.case _ _ _ : Region Φ).renameVars (lift Nat.succ)).renameVars (lift Nat.succ)).substVars
      (Tm.singleSubst w) = _
    rw [fixed_renameVars hZ rfl, fixed_renameVars hZ rfl, singleton_substVars hZ]
    change Region.case w (((_ : Region Φ).renameVars (lift Nat.succ)).substVars (Tm.liftSubst fun _ => w))
      (((_ : Region Φ).renameVars (lift Nat.succ)).substVars (Tm.liftSubst fun _ => w)) = _
    rw [Region.substVars_renameVars, Region.substVars_renameVars,
      hQL.substVars_singleton_fixed (θ := (Tm.liftSubst fun _ => w) ∘ lift Nat.succ) rfl,
      hQR.substVars_singleton_fixed (θ := (Tm.liftSubst fun _ => w) ∘ lift Nat.succ) rfl]
  change J _ (Region.case (.var 0) ((Region.br 0 _).lsubst (Region.liftLSubstVars _))
    ((Region.br 0 _).lsubst (Region.liftLSubstVars _))) _ L
  rw [eArm, eArm]
  have hwA : Tm.BranchValue (A :: Silmaril.coprod A B :: Γ) (.pair c (.var 0)) (packedInputType (A :: Γ)) :=
    .pair hcA (.var (i := 0) rfl)
  have hwB : Tm.BranchValue (B :: Silmaril.coprod A B :: Γ) (.pair c (.var 0)) (packedInputType (B :: Γ)) :=
    .pair hcB (.var (i := 0) rfl)
  refine .case (.var (i := 0) rfl) ?_ ?_
  · refine (Paper.Extension.Eqv.paper (.cfgEta (.native (.base (.caseInl hwA.hasType
      (headExits_typed hQL) (headExits_typed hQR)))))).trans ?_
    refine (Paper.Extension.Eqv.paper (.cfgEta (.native (.letValue hwA (headExits_typed hQL))))).trans ?_
    exact decoded_arm p A (Silmaril.coprod A B) hl
  · refine (Paper.Extension.Eqv.paper (.cfgEta (.native (.base (.caseInr hwB.hasType
      (headExits_typed hQL) (headExits_typed hQR)))))).trans ?_
    refine (Paper.Extension.Eqv.paper (.cfgEta (.native (.letValue hwB (headExits_typed hQR))))).trans ?_
    exact decoded_arm p B (Silmaril.coprod A B) hr

/-- Case on the newest sum capture is generated from its two packed arms. -/
theorem generated_caseHead {A B : τ} {l r : Region Φ} (hl : HasType (A :: Γ) l L) (hr : HasType (B :: Γ) r L)
    (gl : Generated S (packedBoundArrow S hl)) (gr : Generated S (packedBoundArrow S hr)) :
    Generated S (packedBoundArrow S (boundCase_hasType hl hr)) := by
  rw [pack_caseHead p hl hr]
  exact .comp (Paper.Extension.Singleton.Generation.generated_distributor S _ A B) (.copair gl gr)

theorem packedExitArg_var_subst (ℓ : Nat) :
    (packedExitArg ℓ (.var 0 : Tm Φ)).subst (Tm.singleSubst (.var 0)) = packedExitArg ℓ (.var 0) := by
  induction ℓ with
  | zero => rfl
  | succ ℓ ih => exact congrArg Tm.inr ih

omit [HasTy Φ τ] in
theorem packedExitArg_typed {ℓ : Nat} {X D : τ} (hi : At L ℓ D) (hv : Tm.BranchValue [X] (.var 0 : Tm Φ) D) :
    Tm.BranchValue [X] (packedExitArg ℓ (.var 0 : Tm Φ)) (packedExitType L) := by
  induction L generalizing ℓ with
  | nil => simp [At] at hi
  | cons E L ih =>
      cases ℓ with
      | zero => cases Option.some.inj hi; exact .inl hv
      | succ ℓ => exact .inr (ih hi)

set_option backward.isDefEq.respectTransparency false in
/-- Branching to an arbitrary exit of an arbitrary ordered exit list evaluates
the argument once, then tags it with the exit's position. -/
theorem generated_pack_br {ℓ : Nat} {D : τ} {a : Tm Φ} (hi : At L ℓ D) (ha : Tm.HasType Γ a D)
    (ga : Generated S (packedBoundArrow S (HasType.br (L := [D]) (ℓ := 0) rfl ha))) :
    Generated S (packedBoundArrow S (HasType.br hi ha)) := by
  have hq : ValueBranches [D] (.br ℓ (.var 0) : Region Φ) L := .br hi (.var (i := 0) rfl)
  have hs : HasType Γ (.let₁ a (.br ℓ (.var 0)) : Region Φ) L := .let₁ ha (headExits_typed hq.hasType)
  rw [(pack_eq_iff p (HasType.br hi ha) hs).2 (toLeast p (bound p (HasType.br hi ha)))]
  refine generated_pack_let p ha (headExits_typed hq.hasType) ga (generated_pack_headExits p hq ?_)
  have hv := packedExitArg_typed hi (.var (i := 0) rfl : Tm.BranchValue [D] (.var 0 : Tm Φ) D)
  have e : (Region.br ℓ (.var 0) : Region Φ).packExits = .br 0 (packedExitArg ℓ (.var 0)) :=
    congrArg (Region.br 0) (packedExitArg_var_subst ℓ)
  have g := generated_branchValue S hv
  have eq : ofRegion S hq.packExits = ofRegion S (ValueBranches.br (L := [packedExitType L]) (ℓ := 0) rfl hv) := by
    congr 1
  exact eq ▸ g

section CaseBind

variable (includeCaseBind : ∀ {Δ : VCtx τ} {r s : Region Φ} {K : LCtx τ},
  Paper.WithCaseBind.Step Δ r s K → p.Eqv Δ r s K)

theorem bound_typed {A B : τ} {a : Tm Φ} {l r : Region Φ} (ha : Tm.HasType Γ a (Silmaril.coprod A B))
    (hl : HasType (A :: Γ) l L) (hr : HasType (B :: Γ) r L) :
    HasType Γ (.let₁ a (boundCase l.bindBranchArguments r.bindBranchArguments)) L :=
  .let₁ ha (boundCase_hasType hl.bindBranchArguments.hasType hr.bindBranchArguments.hasType)

include includeCaseBind in
/-- A computed case is its scrutinee bound once, followed by case on the newest capture. -/
theorem case_eqv {A B : τ} {a : Tm Φ} {l r : Region Φ} (ha : Tm.HasType Γ a (Silmaril.coprod A B))
    (hl : HasType (A :: Γ) l L) (hr : HasType (B :: Γ) r L) :
    S Γ (.case a l r) (.let₁ a (boundCase l.bindBranchArguments r.bindBranchArguments)) L :=
  toLeast p ((bound p (HasType.case ha hl hr)).trans
    (.extra (HasType.case ha hl.bindBranchArguments.hasType hr.bindBranchArguments.hasType) (bound_typed ha hl hr)
      (Or.inr (includeCaseBind (.bind ha hl.bindBranchArguments hr.bindBranchArguments)))))

set_option backward.isDefEq.respectTransparency false in
include includeCaseBind in
/-- Case dispatch at an arbitrary capture and ordered exit list: retain the
computed scrutinee exactly once, distribute the original capture record over
the sum, then copair the packed arms at their extended records. -/
theorem pack_case {A B : τ} {a : Tm Φ} {l r : Region Φ} (ha : Tm.HasType Γ a (Silmaril.coprod A B))
    (hl : HasType (A :: Γ) l L) (hr : HasType (B :: Γ) r L) :
    packedBoundArrow S (HasType.case ha hl hr) =
      ofRegion S (retainRegion_typed ha) ≫
        ofRegion S (distributorRegion_typed (Φ := Φ) (packedInputType Γ) A B) ≫
          exactCopair S (packedBoundArrow S hl) (packedBoundArrow S hr) := by
  have hl' := hl.bindBranchArguments.hasType
  have hr' := hr.bindBranchArguments.hasType
  rw [(pack_eq_iff p _ (bound_typed ha hl hr)).2 (case_eqv p includeCaseBind ha hl hr)]
  change packedBoundArrow S (HasType.let₁ ha (boundCase_hasType hl' hr')) = _
  rw [pack_let p ha (boundCase_hasType hl' hr'), pack_caseHead p hl' hr',
    (pack_eq_iff p hl' hl).2 (toLeast p (bound p hl).symm), (pack_eq_iff p hr' hr).2 (toLeast p (bound p hr).symm)]

include includeCaseBind in
theorem generated_pack_case {A B : τ} {a : Tm Φ} {l r : Region Φ} (ha : Tm.HasType Γ a (Silmaril.coprod A B))
    (hl : HasType (A :: Γ) l L) (hr : HasType (B :: Γ) r L)
    (ga : Generated S (packedBoundArrow S (HasType.br (L := [Silmaril.coprod A B]) (ℓ := 0) rfl ha)))
    (gl : Generated S (packedBoundArrow S hl)) (gr : Generated S (packedBoundArrow S hr)) :
    Generated S (packedBoundArrow S (HasType.case ha hl hr)) := by
  have hl' := hl.bindBranchArguments.hasType
  have hr' := hr.bindBranchArguments.hasType
  rw [(pack_eq_iff p _ (bound_typed ha hl hr)).2 (case_eqv p includeCaseBind ha hl hr)]
  refine generated_pack_let p ha (boundCase_hasType hl' hr') ga (generated_caseHead p hl' hr' ?_ ?_)
  · rw [(pack_eq_iff p hl' hl).2 (toLeast p (bound p hl).symm)]; exact gl
  · rw [(pack_eq_iff p hr' hr).2 (toLeast p (bound p hr).symm)]; exact gr

end CaseBind

end Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.PackedCaseComposition
