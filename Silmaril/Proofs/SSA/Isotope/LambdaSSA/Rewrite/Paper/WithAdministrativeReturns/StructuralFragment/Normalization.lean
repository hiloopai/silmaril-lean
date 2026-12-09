module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.StructuralFragment.Defs
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.Thms

public section

namespace Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.StructuralFragment

open Silmaril Silmaril.Isotope Silmaril.Isotope.LambdaSSA Silmaril.Isotope.LambdaSSA.Region
open Paper.WithAdministrativeReturns Paper.WithAdministrativeReturns.StructuralFragment
open Silmaril.DeBruijn (lift)

variable {τ Φ : Type} [TypeFormers τ] [HasTy Φ τ]
  {Γ : VCtx τ} {A : τ} {L : LCtx τ}

theorem operand_written_typed (a : LetOperand (Φ := Φ) Γ A) : Tm.HasType Γ a.written A := by
  induction a with
  | term _ ha => exact ha
  | prefixUnit _ ih => exact .let₁ .unit (ih.rename (Ren.wk Γ unit))

theorem operand_emitted_typed (a : LetOperand (Φ := Φ) Γ A) : Tm.HasType Γ a.emitted A := by
  induction a with
  | term _ ha => exact ha
  | prefixUnit _ ih => exact ih

private theorem operand_replay [HasEff Φ Bool] (a : LetOperand (Φ := Φ) Γ A) {r : Region Φ}
    (hr : HasType (A :: Γ) r L) : Eqv false Γ (.let₁ a.written r) (.let₁ a.emitted r) L := by
  induction a with
  | term _ ha => exact .refl (.let₁ ha hr)
  | prefixUnit a ih =>
    let wk := Ren.wk Γ unit
    have step := let₁_let₁ false (Tm.HasType.unit (Γ := Γ) (Φ := Φ))
      ((operand_written_typed a).rename wk) hr
    let tail : Region Φ := .let₁ (a.written.rename Nat.succ) (r.renameVars (lift Nat.succ))
    have tailTyped : HasType (unit :: Γ) tail L :=
      .let₁ ((operand_written_typed a).rename wk) (hr.renameVars (wk.lift A))
    have drop : Eqv false Γ (.let₁ .unit tail) (tail.substVars (Tm.singleSubst .unit)) L :=
      .paper (.cfgEta (.native (.letValue .unit tailTyped)))
    have same : Tm.liftSubst (Tm.singleSubst (.unit : Tm Φ)) ∘ lift Nat.succ = Tm.var := by
      funext i
      cases i <;> rfl
    have dropTerm : Tm.singleSubst (.unit : Tm Φ) ∘ Nat.succ = Tm.var := rfl
    simp only [tail, Region.substVars, Tm.subst_rename, dropTerm, Tm.subst_var, substVars_renameVars, same, substVars_var] at drop
    exact step.trans (drop.trans ih)

theorem blockFree_typed (p : BlockFree (Φ := Φ) L Γ) (normalize : Bool) :
    ValueBranches Γ (p.region normalize) L := by
  induction p with
  | ret _ _ atExit value => exact .br atExit value
  | let₁ arg _ ih =>
    cases normalize
    · exact .let₁ (operand_written_typed arg) ih
    · exact .let₁ (operand_emitted_typed arg) ih
  | let₂ _ typed _ ih => exact .let₂ typed ih
  | case _ typed _ _ il ir => exact .case typed il ir

theorem blockFree_replay [HasEff Φ Bool] (p : BlockFree (Φ := Φ) L Γ) :
    Eqv false Γ (p.region false) (p.region true) L := by
  induction p with
  | ret _ _ atExit value => exact .refl (.br atExit value.hasType)
  | let₁ arg body ih =>
    have under : Eqv false _ (.let₁ arg.written (body.region false))
        (.let₁ arg.written (body.region true)) L := .let₁ (operand_written_typed arg) ih
    exact under.trans (operand_replay arg (blockFree_typed body true).hasType)
  | let₂ _ typed _ ih => exact .let₂ typed ih
  | case _ typed _ _ il ir => exact .case typed il ir

/-- Substituting one exit for every outward label is stable under the
term binders of this block-free grammar. -/
private theorem blockFree_outward (p : BlockFree (Φ := Φ) L Γ) (normalize : Bool)
    (arg : Nat → Tm Φ) :
    Acyclic.Native.Outward 0 ((p.region normalize).lsubst (fun i => .br 0 (arg i))) := by
  induction p generalizing arg with
  | ret => exact .br _
  | let₁ _ _ ih => exact .let₁ _ (ih _)
  | let₂ _ _ _ ih => exact .let₂ _ (ih _)
  | case _ _ _ _ il ir => exact .case _ (il _) (ir _)

theorem blockFree_packed_outward (p : BlockFree (Φ := Φ) L Γ) (normalize : Bool) :
    Acyclic.Native.Outward 0 (p.region normalize).packExits :=
  blockFree_outward p normalize (fun i => packedExitArg i (.var 0))

end Silmaril.Proofs.SSA.Isotope.LambdaSSA.Rewrite.Paper.WithAdministrativeReturns.StructuralFragment
