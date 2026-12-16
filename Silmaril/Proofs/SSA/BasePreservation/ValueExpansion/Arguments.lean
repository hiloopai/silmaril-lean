module

public import Silmaril.Proofs.SSA.BasePreservation.ValueExpansion.Rewrite

/-! Change an entire environment one argument at a time, so the
primitive rewrite rule always suffices to recover the exact grade. -/

public section

namespace SSA.BasePreservation.ValueExpansion.Proofs
open Ref SSA.Std BaseStructure Escape Conservativity.Sequential

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {l : sig.LTy}
  {L : LTyR (model N) Γ l} {m : Mode} {P : Assn (model N) Γ} {ε : Fx} {A : sig.Ty}
  {σ τ : Subst Δ Γ}

private inductive Path (P : Assn (model N) Γ) : Subst Δ Γ → Subst Δ Γ → Prop
  | same (σ : Subst Δ Γ) : Path P σ σ
  | arg {B : sig.Ty} (θ : Subst Δ (B :: Γ)) (v w : Tm sig .pure Γ B) :
      (∀ γ, (P.sat γ).Nonempty → (model N).val v γ = (model N).val w γ) →
      Path P (θ.comp ((Subst.id Γ).cons v)) (θ.comp ((Subst.id Γ).cons w))
  | trans {σ τ υ : Subst Δ Γ} : Path P σ τ → Path P τ υ → Path P σ υ

private theorem extend (p : Path P σ τ) (v : Tm sig .pure Γ A) : Path P (σ.cons v) (τ.cons v) := by
  induction p with
  | same => exact .same _
  | arg θ x y h =>
    have k := Path.arg (θ.cons v.wk) x y h
    simpa only [Subst.cons_comp, Tm.wk_subst_cons, Tm.subst_id] using k
  | trans _ _ ih ik => exact .trans ih ik

private theorem split (σ : Subst (A :: Δ) Γ) :
    ∃ (ρ : Subst Δ Γ) (v : Tm sig .pure Γ A), σ = ρ.cons v := by
  refine ⟨fun _ x => σ (.s x), σ .z, ?_⟩
  funext X x
  cases x <;> rfl

private theorem path (h : Agree P σ τ) : Path P σ τ := by
  induction Δ with
  | nil =>
    have eq : σ = τ := by funext X x; cases x
    rw [eq]
    exact .same _
  | cons B Δ ih =>
    obtain ⟨s, v, rfl⟩ := split σ
    obtain ⟨t, w, rfl⟩ := split τ
    have e (γ) (hp : (P.sat γ).Nonempty) :
        (model N).substEnv s γ = (model N).substEnv t γ ∧ (model N).val v γ = (model N).val w γ := by
      simpa only [Model.substEnv_cons, Prod.mk.injEq] using h γ hp
    have k := Path.arg t.lift v w (fun γ hp => (e γ hp).2)
    simp only [Subst.lift_comp_cons, Subst.comp_id] at k
    exact .trans (extend (ih (fun γ hp => (e γ hp).1)) v) k

theorem arguments {u : Reg sig Δ l} (h : Agree P σ τ)
    (d : Proven (.reg m L ((embed (model N) u).subst σ) P ε)) :
    Proven (.reg m L ((embed (model N) u).subst τ) P ε) ∧
      Proven (.eqReg L ((embed (model N) u).subst σ) ((embed (model N) u).subst τ) P) := by
  have moves := path h
  clear h
  induction moves with
  | same => exact ⟨d, .reflReg (toMode_reg d (Mode.Below.part _))⟩
  | arg θ v w he =>
    rw [← subst_subst, ← embed_subst] at d
    have h := change_arg (u := u.subst θ) he d
    simpa only [RTm.subst₁, embed_subst, subst_subst] using h
  | trans _ _ ih ik =>
    obtain ⟨a, e⟩ := ih d
    obtain ⟨b, f⟩ := ik a
    exact ⟨b, .transReg e f⟩

end SSA.BasePreservation.ValueExpansion.Proofs
