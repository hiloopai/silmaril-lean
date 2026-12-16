module

public import Silmaril.Proofs.SSA.RestrictiveExits.Terminating.Transform

/-! # Full λ_lab equality on inductive inputs -/

@[expose] public section
noncomputable section

namespace Silmaril.SSA.RestrictiveExits.Terminating.Arguments

open _root_.SSA _root_.SSA.Ref _root_.SSA.SepAlg _root_.SSA.Nom _root_.SSA.Conservativity
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l k m n : S.LTy} {p : S.CTy}

open RestrictiveExits.Proofs (sum_le)
variable {Sg : Specs I} {B : S.Ty}

theorem pure_entry {u : LTm S Γ l p} (h : u.Pure) (γ : I.env Γ) (x : I.lab (shape p)) :
    ∃ e, ∀ Q, twp Sg B (u.emb T) γ Q x = Q e := by
  induction h with
  | stoup => exact ⟨x, fun _ => rfl⟩
  | fst _ ih => exact ih γ (.inl x)
  | snd _ ih => exact ih γ (.inr x)
  | top => exact x.elim
  | pair _ _ ih ik =>
    cases x with
    | inl a => exact ih γ a
    | inr a => exact ik γ a
  | lam _ ih => exact ih (γ, x) ()
  | app v _ ih => exact ih γ (I.val v γ)
  | let_ v _ ih => exact ih (γ, I.val v γ) x
  | letpair v _ ih => exact ih ((γ, (I.val v γ).1), (I.val v γ).2) x
  | case v _ _ ih ik =>
    simp only [LTm.emb, twp]
    cases I.val v γ with
    | inl a => exact ih (γ, a) x
    | inr a => exact ik (γ, a) x
  | abort v => exact (I.val v γ).elim
  | slet _ _ ih ik =>
    obtain ⟨y, hy⟩ := ik γ x
    obtain ⟨e, he⟩ := ih γ y
    exact ⟨e, fun Q => (hy _).trans (he Q)⟩

-- The universal image sends a pre-fixed point across a pure comparison.
private theorem fusion {X Y Z : Type} (f : (X → Set Z) → (X → Set Z))
    (g : (Y → Set Z) → (Y → Set Z)) (H : (Y → Set Z) → (X → Set Z))
    (hf : Monotone f) (hg : Monotone g)
    (pure : ∀ x, ∃ y, ∀ Q, H Q x = Q y)
    (comm : ∀ Q, f (H Q) = H (g Q)) : least f = H (least g) := by
  choose h e using pure
  let M : Y → Set Z := fun y => {z | ∀ x, h x = y → z ∈ least f x}
  have into : H M ≤ least f := fun x z hz => by rw [e] at hz; exact hz x rfl
  have back : g M ≤ M := by
    rintro y z hz x rfl
    rw [← e x (g M), ← comm] at hz
    exact (unroll hf).ge x (hf into x hz)
  apply le_antisymm
  · apply induction_le
    rw [comm, ← unroll hg]
  · intro x z hz
    rw [e] at hz
    exact induction_le back _ hz x rfl

-- Structural cases follow the partial-domain proof in Uniform.Domain.
theorem twp_equal {u v : LTm S Γ l p} (eq : LEqv u v) (γ : I.env Γ)
    (Q : Family T (I.lab l)) : twp Sg B (u.emb T) γ Q = twp Sg B (v.emb T) γ Q := by
  induction eq with
  | @fix_unif Γ l k m n s h t t' hp _ ih =>
    simp only [LTm.emb_ssubst, twp_ssubst, LTm.emb, twp]
    refine fusion _ _ _ (fun _ _ a => mono (t.emb T) γ (sum_le le_rfl a))
      (fun _ _ a => mono (t'.emb T) γ (sum_le le_rfl a)) (pure_entry hp γ) ?_
    intro R
    have a := ih γ (Sum.elim (twp Sg B (s.emb T) γ Q) R)
    simpa only [LTm.emb_ssubst, twp_ssubst, LTm.emb, twp, Sum.elim_inl, Sum.elim_inr] using a
  | refl => rfl
  | symm _ ih => exact (ih γ Q).symm
  | trans _ _ ih ik => exact (ih γ Q).trans (ik γ Q)
  | fst_congr _ ih | snd_congr _ ih | lam_congr _ ih =>
    simp only [LTm.emb, twp, ih]
  | pair_congr _ _ ih ik | fix_congr _ _ ih ik | slet_congr _ _ ih ik =>
    simp only [LTm.emb, twp, ih, ik]
  | app_congr _ hv ih | let_congr hv _ ih | letpair_congr hv _ ih | op_congr _ hv _ ih =>
    simp only [LTm.emb, twp, ih, hv.val_eq I γ]
  | case_congr hv _ _ ih ik => simp only [LTm.emb, twp, ih, ik, hv.val_eq I γ]
  | @abort_congr _ _ v => exact (I.val v γ).elim
  | fst_pair | snd_pair => rfl
  | pair_eta => funext e; cases e <;> rfl
  | top_eta => funext e; cases e
  | arr_eta =>
    funext x
    simp only [LTm.emb, twp, LTm.wk, LTm.emb_ren, twp_ren, Model.renEnv_wk]
    rw [I.val_var]; rfl
  | slet_beta => rw [LTm.emb_ssubst, twp_ssubst]; rfl
  | fix_beta s t =>
    simp only [LTm.emb_ssubst, twp_ssubst, LTm.emb, twp]
    exact unroll (fun _ _ h => mono (t.emb T) γ (sum_le le_rfl h))
  | fix_nat =>
    simp only [LTm.emb_ssubst, twp_ssubst, LTm.emb, twp]
    rfl
  | fix_diag s t =>
    simp only [LTm.emb_ssubst, twp_ssubst, LTm.emb, twp]
    exact diagonal _ (fun _ _ _ _ h k => mono (t.emb T) γ (sum_le (sum_le le_rfl h) k))
  | zero_eta v => exact (I.val v γ).elim
  | let_beta | arr_beta | letpair_beta =>
    simp only [LTm.emb, twp, LTm.subst₁, LTm.subst₂, LTm.emb_subst, twp_subst,
      Model.substEnv_cons, Model.substEnv_id, Model.val]
  | case_beta_l | case_beta_r =>
    simp only [LTm.emb, twp, LTm.subst₁, LTm.emb_subst, twp_subst,
      Model.substEnv_cons, Model.substEnv_id, Model.val]
    rfl
  | letpair_eta =>
    simp only [LTm.emb, twp, LTm.subst₁, LTm.emb_subst, twp_subst, Subst.pair,
      Model.substEnv_cons, Model.substEnv_id, Model.val]
    rw [I.substEnv_wk₂]; rfl
  | case_eta v =>
    simp only [LTm.emb, twp, LTm.subst₁, LTm.substTop, LTm.emb_subst, twp_subst,
      Model.substEnv_cons, Model.substEnv_wk, Model.substEnv_id, Model.val]
    cases I.val v γ <;> rfl


theorem transfer {L : LTyR T.parts Γ l} {M : Refinement T Γ p} {u v : LTm S Γ l p}
    (a : LEqv u v) (h : Admitted Sg B L u M) : Admitted Sg B L v M :=
  fun γ => by rw [← twp_equal a]; exact h γ

end Silmaril.SSA.RestrictiveExits.Terminating.Arguments
