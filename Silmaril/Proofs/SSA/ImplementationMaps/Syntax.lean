module

public import Silmaril.SSA.ImplementationMaps.Syntax.Defs

/-! Binder proofs for the implementation translation of Krishnaswami's refined terms. -/

public section

namespace SSA.Ref.ImplementationMaps.Proofs

open Nom

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ Δ Θ : Ctx S} {l k : S.LTy} {p : S.CTy} {A B : S.Ty}

theorem assn_ext {P Q : Assn I Γ} (h : ∀ γ, P.sat γ = Q.sat γ) : P = Q := by
  cases P; cases Q; cases funext h; rfl

private theorem assn_comp (P : Assn I Γ) (σ : Subst Γ Δ) (τ : Subst Δ Θ) :
    (P.substS σ).substS τ = P.substS (σ.comp τ) := by
  apply assn_ext
  intro γ
  apply congrArg P.sat
  apply I.env_ext
  intro _ x
  rw [I.var_substEnv, I.var_substEnv]
  exact (I.val_subst (σ x) τ γ).symm

private theorem assn_renR (P : Assn I Γ) (σ : Subst Γ Δ) (ρ : Ren Δ Θ) :
    (P.substS σ).ren ρ = P.substS (σ.renR ρ) := by
  apply assn_ext
  intro γ
  apply congrArg P.sat
  apply I.env_ext
  intro _ x
  rw [I.var_substEnv, I.var_substEnv]
  exact (I.val_ren (σ x) ρ γ).symm

theorem subst_comp (t : RTm I Γ l p) (σ : Subst Γ Δ) (τ : Subst Δ Θ) :
    (t.subst σ).subst τ = t.subst (σ.comp τ) := by
  induction t generalizing Δ Θ <;>
    simp only [RTm.subst, Tm.subst_subst, assn_comp, Subst.lift_comp, *]

theorem subst_renR (t : RTm I Γ l p) (σ : Subst Γ Δ) (ρ : Ren Δ Θ) :
    (t.subst σ).ren ρ = t.subst (σ.renR ρ) := by
  induction t generalizing Δ Θ <;>
    simp only [RTm.subst, RTm.ren, Tm.ren_subst, assn_renR, Subst.lift_renR, *]

theorem argument_comp (v : Tm S .pure Γ A) (σ : Subst Γ Δ) :
    (argument v).comp σ = argument (v.subst σ) := by
  funext _ x
  cases x with
  | z => rfl
  | s y => cases y

theorem argument_renR (v : Tm S .pure Γ A) (ρ : Ren Γ Δ) :
    (argument v).renR ρ = argument (v.ren ρ) := by
  funext _ x
  cases x with
  | z => rfl
  | s y => cases y

variable {f : S.EOp} (b : Option (Body I f)) (v : Tm S .pure Γ (S.esrc f))
  (r : RTm I (S.etrg f :: Γ) l .reg)

private theorem call_ren (ρ : Ren Γ Δ) :
    (call b v r).ren ρ = call b (v.ren ρ) (r.ren ρ.lift) := by
  cases b <;> simp only [call, RTm.ren, subst_renR, argument_renR]

private theorem call_subst (σ : Subst Γ Δ) :
    (call b v r).subst σ = call b (v.subst σ) (r.subst σ.lift) := by
  cases b <;> simp only [call, RTm.subst, subst_comp, argument_comp]

private theorem call_ssubst (θ : RTm I Γ k (.lab l)) :
    (call b v r).ssubst θ = call b v (r.ssubst θ.wk) := by
  cases b <;> rfl

variable (F : Syntax I)

theorem sub_lift (σ : Subst Γ Δ) : F.sub (σ.lift (A := A)) = (F.sub σ).lift := by
  funext _ x
  cases x with
  | z => exact F.value_var _
  | s y => exact F.value_ren _ _

theorem term_ren (t : RTm I Γ l p) (ρ : Ren Γ Δ) :
    F.term (t.ren ρ) = (F.term t).ren ρ := by
  induction t generalizing Δ <;>
    simp only [RTm.ren, Syntax.term, F.value_ren, F.assn_ren, call_ren, *]

theorem term_subst (t : RTm I Γ l p) (σ : Subst Γ Δ) :
    F.term (t.subst σ) = (F.term t).subst (F.sub σ) := by
  have hv : ∀ {Γ Δ A} (v : Tm S .pure Γ A) (σ : Subst Γ Δ),
      F.value (v.subst σ) = (F.value v).subst (F.sub σ) := F.value_subst
  have ha : ∀ {Γ Δ} (P : Assn I Γ) (σ : Subst Γ Δ),
      F.assn (P.substS σ) = (F.assn P).substS (F.sub σ) := F.assn_subst
  induction t generalizing Δ <;>
    simp only [RTm.subst, Syntax.term, call_subst, sub_lift, *]

theorem term_ssubst (t : RTm I Γ l p) (θ : RTm I Γ k (.lab l)) :
    F.term (t.ssubst θ) = (F.term t).ssubst (F.term θ) := by
  induction t generalizing k <;>
    simp only [RTm.ssubst, Syntax.term, call_ssubst, RTm.wk, term_ren, *]

end SSA.Ref.ImplementationMaps.Proofs
