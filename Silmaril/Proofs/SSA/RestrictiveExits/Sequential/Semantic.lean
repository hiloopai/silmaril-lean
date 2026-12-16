module

public import Silmaril.Proofs.SSA.RestrictiveExits.Sequential.Transform

/-! Full unrefined equality preserves sequential preconditions, including pure uniformity. -/

@[expose] public section
noncomputable section
namespace Silmaril.SSA.RestrictiveExits.Sequential.Proofs

open _root_.SSA _root_.SSA.Ref _root_.SSA.SepAlg _root_.SSA.Nom
open _root_.SSA.Conservativity.Sequential (embed)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {l k : S.LTy} {p : S.CTy}

open RestrictiveExits.Proofs (greatest_mono greatest_intro unroll diagonal sum_le)

open _root_.SSA.Conservativity.Sequential (embed_ssubst embed_ren embed_subst)

variable {Sg : Specs I} {B : S.Ty} {E : EffAlg I}

theorem pure_entry {u : LTm S Γ l p} (h : u.Pure) (γ : I.env Γ) (x : I.lab (shape p)) :
    ∃ e, ∀ Q, wp Sg B (embed I u) γ Q x = Q e := by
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
    simp only [embed, wp]
    cases I.val v γ with
    | inl a => exact ih (γ, a) x
    | inr a => exact ik (γ, a) x
  | abort v => exact (I.val v γ).elim
  | slet _ _ ih ik =>
    obtain ⟨y, hy⟩ := ik γ x
    obtain ⟨e, he⟩ := ih γ y
    exact ⟨e, fun Q => (hy _).trans (he Q)⟩

-- A direct image pushes a postfixed point across the pure simulation.
private theorem fusion {X Y Z : Type} (f : Family Z X → Family Z X)
    (g : Family Z Y → Family Z Y) (H : Family Z Y → Family Z X)
    (hf : Monotone f) (hg : Monotone g)
    (pure : ∀ x, ∃ y, ∀ Q, H Q x = Q y)
    (comm : ∀ Q, f (H Q) = H (g Q)) : greatest f = H (greatest g) := by
  choose h e using pure
  let M : Family Z Y := fun y => {z | ∃ x, h x = y ∧ z ∈ greatest f x}
  have into : greatest f ≤ H M := fun x z hz => by rw [e]; exact ⟨x, rfl, hz⟩
  have back : M ≤ g M := by
    rintro y z ⟨x, rfl, hz⟩
    rw [← e x (g M), ← comm]
    exact hf into x ((unroll hf).le x hz)
  apply le_antisymm
  · intro x z hz
    rw [e]
    exact greatest_intro back _ ⟨x, rfl, hz⟩
  · apply greatest_intro
    rw [comm, ← unroll hg]

theorem wp_equal {u v : LTm S Γ l p} (eq : LEqv u v) (γ : I.env Γ)
    (Q : Family W (I.lab l)) : wp Sg B (embed I u) γ Q = wp Sg B (embed I v) γ Q := by
  induction eq with
  | @fix_unif Γ l k m n s h t t' hp _ ih =>
    simp only [embed_ssubst, wp_ssubst, embed, wp]
    refine fusion _ _ _ (fun _ _ a => mono (embed I t) γ (sum_le le_rfl a))
      (fun _ _ a => mono (embed I t') γ (sum_le le_rfl a)) (pure_entry hp γ) ?_
    intro R
    have a := ih γ (Sum.elim (wp Sg B (embed I s) γ Q) R)
    simpa only [embed_ssubst, wp_ssubst, embed, wp, Sum.elim_inl, Sum.elim_inr] using a
  | refl => rfl
  | symm _ ih => exact (ih γ Q).symm
  | trans _ _ ih ik => exact (ih γ Q).trans (ik γ Q)
  | fst_congr _ ih | snd_congr _ ih | lam_congr _ ih =>
    simp only [embed, wp, ih]
  | pair_congr _ _ ih ik | fix_congr _ _ ih ik | slet_congr _ _ ih ik =>
    simp only [embed, wp, ih, ik]
  | app_congr _ hv ih | let_congr hv _ ih | letpair_congr hv _ ih | op_congr _ hv _ ih =>
    simp only [embed, wp, ih, hv.val_eq I γ]
  | case_congr hv _ _ ih ik => simp only [embed, wp, ih, ik, hv.val_eq I γ]
  | @abort_congr _ _ v => exact (I.val v γ).elim
  | fst_pair | snd_pair => rfl
  | pair_eta => funext e; cases e <;> rfl
  | top_eta => funext e; cases e
  | arr_eta =>
    funext x
    simp only [embed, wp, LTm.wk, embed_ren, wp_ren, Model.renEnv_wk]
    rw [I.val_var]; rfl
  | slet_beta => rw [embed_ssubst, wp_ssubst]; rfl
  | fix_beta s t =>
    simp only [embed_ssubst, wp_ssubst, embed, wp]
    exact unroll (fun _ _ h => mono (embed I t) γ (sum_le le_rfl h))
  | fix_nat =>
    simp only [embed_ssubst, wp_ssubst, embed, wp]
    rfl
  | fix_diag s t =>
    simp only [embed_ssubst, wp_ssubst, embed, wp]
    exact diagonal _ (fun _ _ _ _ h k => mono (embed I t) γ (sum_le (sum_le le_rfl h) k))
  | zero_eta v => exact (I.val v γ).elim
  | let_beta | arr_beta | letpair_beta =>
    simp only [embed, wp, LTm.subst₁, LTm.subst₂, embed_subst, wp_subst,
      Model.substEnv_cons, Model.substEnv_id, Model.val]
  | case_beta_l | case_beta_r =>
    simp only [embed, wp, LTm.subst₁, embed_subst, wp_subst,
      Model.substEnv_cons, Model.substEnv_id, Model.val]
    rfl
  | letpair_eta =>
    simp only [embed, wp, LTm.subst₁, embed_subst, wp_subst, Subst.pair,
      Model.substEnv_cons, Model.substEnv_id, Model.val]
    rw [I.substEnv_wk₂]; rfl
  | case_eta v =>
    simp only [embed, wp, LTm.subst₁, LTm.substTop, embed_subst, wp_subst,
      Model.substEnv_cons, Model.substEnv_wk, Model.substEnv_id, Model.val]
    cases I.val v γ <;> rfl

end Silmaril.SSA.RestrictiveExits.Sequential.Proofs
