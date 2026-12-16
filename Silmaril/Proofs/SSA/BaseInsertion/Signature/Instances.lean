module

public import Silmaril.Proofs.SSA.BaseInsertion.Signature.Interpret

/-! # Values and substitutions are preserved when identifying implementations -/

public section
noncomputable section

namespace SSA.BaseInsertion.Signature.Proofs

open Nom Ref BaseStructure

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A B : sig.Ty}
  {l : sig.LTy} {X : sig.CTy}

private def RenOK (ρ : Ren (S := sig) Γ Δ) (τ : Ren (S := Std.sig) Γ Δ) :=
  ∀ ⦃C⦄ (x : Var Γ C), lowerVar (ρ x) = τ (lowerVar x)

private theorem RenOK.lift {ρ : Ren (S := sig) Γ Δ} {τ : Ren (S := Std.sig) Γ Δ}
    (h : RenOK ρ τ) : RenOK (ρ.lift (A := A)) τ.lift := by
  intro C x
  cases x with
  | z => rfl
  | s x => exact congrArg Var.s (h x)

private theorem renV {ε : Eff} (v : Tm sig ε Γ A) {ρ : Ren (S := sig) Γ Δ}
    {τ : Ren (S := Std.sig) Γ Δ} (h : RenOK ρ τ) : lowerV (v.ren ρ) = (lowerV v).ren τ := by
  induction v generalizing Δ <;> simp only [Tm.ren, lowerV] <;> congr 1 <;>
    first | exact h _ | apply_assumption; first | exact h | exact h.lift | exact h.lift.lift

theorem wkV (v : Tm sig .pure Γ A) : lowerV (v.wk (B := B)) = (lowerV v).wk := renV v (fun _ _ => rfl)

private def SubOK (σ : Subst (S := sig) Γ Δ) (τ : Subst (S := Std.sig) Γ Δ) :=
  ∀ ⦃C⦄ (x : Var Γ C), lowerV (σ x) = τ (lowerVar x)

private theorem SubOK.lift {σ : Subst (S := sig) Γ Δ} {τ : Subst (S := Std.sig) Γ Δ}
    (h : SubOK σ τ) : SubOK (σ.lift (A := A)) τ.lift := by
  intro C x
  cases x with
  | z => rfl
  | s x => exact (wkV _).trans (congrArg Tm.wk (h x))

variable {σ : Subst (S := sig) Γ Δ} {τ : Subst (S := Std.sig) Γ Δ}

private theorem subV (v : Tm sig .pure Γ A) (h : SubOK σ τ) :
    lowerV (v.subst σ) = (lowerV v).subst τ := by
  induction Γ, A, v using Tm.up.induct generalizing Δ <;>
    simp only [Tm.subst, lowerV, Tm.up_pure] <;> first
    | exact h _
    | congr 1 <;> apply_assumption <;> first | exact h | exact h.lift | exact h.lift.lift

private theorem subEnv (h : SubOK σ τ) (γ : (model N).env Δ) :
    (Std.model N).substEnv τ γ = (model N).substEnv σ γ := by
  induction Γ with
  | nil => rfl
  | cons _ _ ih =>
    simp only [Model.substEnv]
    congr 1
    · exact ih (fun _ x => h (.s x))
    · exact (congrArg (fun v => (Std.model N).val v γ) (h .z).symm).trans (val_lower _ _)

private theorem subA (P : Assn (model N) Γ) (h : SubOK σ τ) :
    lowerA (P.substS σ) = (lowerA P).substS τ := by
  refine Assn.ext fun γ => ?_
  exact congrArg P.sat (subEnv h γ).symm

private theorem subT (t : RTm (model N) Γ l X) (h : SubOK σ τ) :
    lower (t.subst σ) = (lower t).subst τ := by
  induction t generalizing Δ <;> simp only [RTm.subst, lower] <;> congr 1 <;>
    first | exact subV _ h | exact subA _ h.lift | apply_assumption; first | exact h | exact h.lift | exact h.lift.lift

theorem wkT (t : RTm (model N) Γ l X) : lower (t.wk (A := A)) = (lower t).wk := by
  rw [wk_eq_subst, wk_eq_subst]
  exact subT t (fun _ _ => rfl)

theorem swapT (t : RTm (model N) (A :: B :: Γ) l X) :
    lower (t.ren Ren.swap) = (lower t).ren Ren.swap := by
  rw [← subst_ofRen, ← subst_ofRen]
  apply subT
  intro C x
  cases x with
  | z => rfl
  | s x => cases x <;> rfl

theorem oneT (t : RTm (model N) (A :: Γ) l X) (v : Tm sig .pure Γ A) :
    lower (t.subst₁ v) = (lower t).subst₁ (lowerV v) := by
  apply subT
  intro C x
  cases x <;> rfl

end SSA.BaseInsertion.Signature.Proofs
