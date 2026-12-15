module

public import Silmaril.Calculi.SSABridge.Fragments.Thms
public import Silmaril.Calculi.SSABridge.Values.Defs
import Silmaril.Proofs.Calculi.SSABridge.Values

/-! # Neel Krishnaswami's pure λ_iter terms and λSSA expressions -/

public section

namespace Silmaril.Calculi.SSABridge

open Isotope Isotope.Morphism

variable {S : SSA.Sig} {Γ Δ : SSA.Ctx S} {A : S.Ty}

theorem toExpr_image (t : LambdaSSA.Tm (Op S)) :
    (∃ v : SSA.Tm S .pure Γ A, toExpr v = t) ↔
      t.HasType (context Γ).toList (typeCode A) ∧ t.Pure false :=
  Proofs.toExpr_image t

theorem toExpr_ren (v : SSA.Tm S .pure Γ A) (ρ : SSA.Ren Γ Δ)
    (r : Nat → Nat) (h : ∀ i, (renMap ρ i).val = r i.val) :
    toExpr (v.ren ρ) = (toExpr v).rename r := by
  rw [toExpr, toCase_ren, CaseSSA.erase_rename _ _ h, toExpr]

/-- Values assigned to indices outside the input context are immaterial. -/
theorem toExpr_subst (v : SSA.Tm S .pure Γ A) (σ : SSA.Subst Γ Δ)
    (θ : Nat → LambdaSSA.Tm (Op S))
    (h : ∀ ⦃B : S.Ty⦄ (x : SSA.Var Γ B), toExpr (σ x) = θ (index x).val) :
    toExpr (v.subst σ) = (toExpr v).subst θ :=
  Proofs.toExpr_subst v σ θ h

universe u v

theorem toExpr_eval_iff {α : Type u} {σ : Type v} {s s' : σ} {out : Value α}
    {instr : Op S → Value α → σ → Value α → σ → Prop}
    {env : LambdaSSA.Semantics.Env α} {bound : LetIter.Semantics.BoundEnv α Γ.length}
    (a : SSA.Tm S .pure Γ A) (h : CaseSSA.EnvAgrees env bound) :
    LambdaSSA.Semantics.Tm.Eval instr env (toExpr a) s out s' ↔
      LetIter.Semantics.Eval instr Empty.elim bound (toIter a) s out s' := by
  rw [toExpr, CaseSSA.erase_eval_iff h, embed_toCase]

end Silmaril.Calculi.SSABridge
