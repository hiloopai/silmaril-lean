module

public import Silmaril.SSA.Krishnaswami.Complete.EncDec.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Complete/EncDec.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

variable {S : Sig}

open Tm

namespace Syn

theorem proof_dec_enc : (A : S.Ty) → PEqv ((dec A).inst (enc A)) (.var .z)
  | .base _ => by simp only [dec, enc, tmnorm]; exact .refl _
  | .unit => by simp only [dec, enc, tmnorm]; exact .refl _
  | .zero => by simp only [dec, enc, tmnorm]; exact .refl _
  | .prod A B => by
    have hA := PEqv.inst_congr (proof_dec_enc A) (.refl (pr₁ (.var .z) : Tm S .pure [.prod A B] A))
    have hB := PEqv.inst_congr (proof_dec_enc B) (.refl (pr₂ (.var .z) : Tm S .pure [.prod A B] B))
    have hη := PEqv.pair_eta (.var .z : Tm S .pure [.prod A B] (.prod A B))
    simp only [PEqv, dec, enc, tmnorm] at hA hB hη ⊢
    tm_beta
    exact (Eqv.pair_congr hA hB).trans hη
  | .sum A B => by
    have hA := PEqv.inst_congr (proof_dec_enc A) (.refl (.var .z : Tm S .pure [A, .sum A B] A))
    have hB := PEqv.inst_congr (proof_dec_enc B) (.refl (.var .z : Tm S .pure [B, .sum A B] B))
    have h₁ := Eqv.case_case (.var .z : Tm S .imp [.sum A B] (.sum A B))
      (.inl ((enc A).inst (.var .z)).up) (.inr ((enc B).inst (.var .z)).up)
      (.inl ((dec A).inst (.var .z)).up) (.inr ((dec B).inst (.var .z)).up)
    have h₂ := Eqv.case_beta_l_pure (Γ := [A, .sum A B]) (B := ty B) ((enc A).inst (.var .z))
      (.inl (B := B) ((dec A).inst (.var .z)).up) (.inr ((dec B).inst (.var .z)).up)
    have h₃ := Eqv.case_beta_r_pure (Γ := [B, .sum A B]) (A := ty A) ((enc B).inst (.var .z))
      (.inl (B := B) ((dec A).inst (.var .z)).up) (.inr ((dec B).inst (.var .z)).up)
    have h₄ := Eqv.case_eta (.var .z : Tm S .imp [.sum A B] (.sum A B))
    simp only [PEqv, dec, enc, tmnorm] at hA hB h₁ h₂ h₃ ⊢
    exact h₁.trans ((Eqv.case_congr (.refl _) (h₂.trans (.inl_congr hA))
      (h₃.trans (.inr_congr hB))).trans h₄)

theorem proof_enc_dec : (A : S.Ty) → PEqv ((enc A).inst (dec A)) (.var .z)
  | .base _ => by simp only [dec, enc, tmnorm]; exact .refl _
  | .unit => by simp only [dec, enc, tmnorm]; exact .refl _
  | .zero => by simp only [dec, enc, tmnorm]; exact .refl _
  | .prod A B => by
    have hA := PEqv.inst_congr (proof_enc_dec A)
      (.refl (pr₁ (.var .z) : Tm S .pure [.prod (ty A) (ty B)] (ty A)))
    have hB := PEqv.inst_congr (proof_enc_dec B)
      (.refl (pr₂ (.var .z) : Tm S .pure [.prod (ty A) (ty B)] (ty B)))
    have hη := PEqv.pair_eta (.var .z : Tm S .pure [.prod (ty A) (ty B)] (.prod (ty A) (ty B)))
    simp only [PEqv, dec, enc, tmnorm] at hA hB hη ⊢
    tm_beta
    exact (Eqv.pair_congr hA hB).trans hη
  | .sum A B => by
    have hA := PEqv.inst_congr (proof_enc_dec A)
      (.refl (.var .z : Tm S .pure [ty A, .sum (ty A) (ty B)] (ty A)))
    have hB := PEqv.inst_congr (proof_enc_dec B)
      (.refl (.var .z : Tm S .pure [ty B, .sum (ty A) (ty B)] (ty B)))
    have h₁ := Eqv.case_case (.var .z : Tm S .imp [.sum (ty A) (ty B)] (.sum (ty A) (ty B)))
      (.inl ((dec A).inst (.var .z)).up) (.inr ((dec B).inst (.var .z)).up)
      (.inl ((enc A).inst (.var .z)).up) (.inr ((enc B).inst (.var .z)).up)
    have h₂ := Eqv.case_beta_l_pure (Γ := [ty A, .sum (ty A) (ty B)]) (B := B)
      ((dec A).inst (.var .z))
      (.inl (B := ty B) ((enc A).inst (.var .z)).up) (.inr ((enc B).inst (.var .z)).up)
    have h₃ := Eqv.case_beta_r_pure (Γ := [ty B, .sum (ty A) (ty B)]) (A := A)
      ((dec B).inst (.var .z))
      (.inl (B := ty B) ((enc A).inst (.var .z)).up) (.inr ((enc B).inst (.var .z)).up)
    have h₄ := Eqv.case_eta (.var .z : Tm S .imp [.sum (ty A) (ty B)] (.sum (ty A) (ty B)))
    simp only [PEqv, dec, enc, tmnorm] at hA hB h₁ h₂ h₃ ⊢
    exact h₁.trans ((Eqv.case_congr (.refl _) (h₂.trans (.inl_congr hA))
      (h₃.trans (.inr_congr hB))).trans h₄)

theorem proof_dec_enc_inst {Γ : Ctx S} {A : S.Ty} (v : Tm S .pure Γ A) :
    PEqv ((dec A).inst ((enc A).inst v)) v := by
  have h := PEqv.inst_congr (proof_dec_enc A) (.refl v)
  simpa only [tmnorm] using h

@[local tmnorm] theorem proof_proj_z {Γ : Ctx S} {A : S.Ty} :
    proj (Var.z : Var (A :: Γ) A) = pr₂ (.var .z) := rfl

@[local tmnorm] theorem proof_proj_s {Γ : Ctx S} {A B : S.Ty} (x : Var Γ A) :
    proj (Var.s (B := B) x) = (proj x).inst (pr₁ (.var .z)) := rfl

@[local tmnorm] theorem proof_unpackAt_apply {Γ Γ' : Ctx S} {A : S.Ty} (d : Tm S .pure Γ' (ctx Γ))
    (x : Var Γ A) : unpackAt d x = (dec A).inst ((proj x).inst d) := rfl

theorem proof_unpackAt_comp {Γ Γ' Γ'' : Ctx S} (d : Tm S .pure Γ' (ctx Γ)) (σ : Subst Γ' Γ'') :
    (unpackAt d).comp σ = unpackAt (d.subst σ) := by
  funext A x; simp only [tmnorm]

theorem proof_unpackAt_renR {Γ Γ' Γ'' : Ctx S} (d : Tm S .pure Γ' (ctx Γ)) (ρ : Ren Γ' Γ'') :
    Subst.renR (unpackAt d) ρ = unpackAt (d.ren ρ) := by
  funext A x; simp only [tmnorm]

theorem proof_unpackAt_congr {Γ Γ' : Ctx S} {d d' : Tm S .pure Γ' (ctx Γ)} (h : PEqv d d') :
    SubstEqv (unpackAt d) (unpackAt d') :=
  fun _ _ => PEqv.inst_congr_right _ (PEqv.inst_congr_right _ h)

theorem proof_unpackAt_pair {Γ Γ' : Ctx S} {A : S.Ty} (d : Tm S .pure Γ' (ctx Γ))
    (w : Tm S .pure Γ' (ty A)) :
    SubstEqv (unpackAt (Γ := A :: Γ) (.pair d w)) ((unpackAt d).cons ((dec A).inst w)) := by
  intro B x
  cases x with
  | z =>
    simp only [tmnorm]
    exact PEqv.inst_congr_right _ (PEqv.pr₂_pair d w)
  | s x =>
    simp only [tmnorm]
    exact PEqv.inst_congr_right _ (PEqv.inst_congr_right _ (PEqv.pr₁_pair d w))

theorem proof_unpackAt_pair_enc {Γ Γ' : Ctx S} {A : S.Ty} (d : Tm S .pure Γ' (ctx Γ))
    (v : Tm S .pure Γ' A) :
    SubstEqv (unpackAt (Γ := A :: Γ) (.pair d ((enc A).inst v))) ((unpackAt d).cons v) :=
  (proof_unpackAt_pair d _).trans ((SubstEqv.refl _).cons (proof_dec_enc_inst v))

theorem proof_unpackAt_pack : (Γ : Ctx S) → SubstEqv (unpackAt (pack Γ)) (Subst.id Γ)
  | [] => fun _ x => by cases x
  | A :: Γ => by
    have h₁ := proof_unpackAt_pair_enc (pack Γ).wk (.var .z : Tm S .pure (A :: Γ) A)
    have h₂ := (proof_unpackAt_pack Γ).lift (A := A)
    rw [Subst.lift_eq, proof_unpackAt_renR, Subst.lift_id] at h₂
    exact h₁.trans h₂

@[local tmnorm] theorem proof_den_subst {Γ Γ' Γ'' : Ctx S} {A : S.Ty} (a : Tm S .imp Γ A)
    (d : Tm S .pure Γ' (ctx Γ)) (σ : Subst Γ' Γ'') : (den a d).subst σ = den a (d.subst σ) := by
  simp only [den, app_subst, subst_subst, proof_unpackAt_comp]

@[local tmnorm] theorem proof_den_ren {Γ Γ' Γ'' : Ctx S} {A : S.Ty} (a : Tm S .imp Γ A)
    (d : Tm S .pure Γ' (ctx Γ)) (ρ : Ren Γ' Γ'') : (den a d).ren ρ = den a (d.ren ρ) := by
  simp only [den, app_ren, ren_subst, proof_unpackAt_renR]

@[local tmnorm] theorem proof_den_inst {Γ Γ' : Ctx S} {A X : S.Ty} (a : Tm S .imp Γ A)
    (d : Tm S .pure [X] (ctx Γ)) (v : Tm S .pure Γ' X) : (den a d).inst v = den a (d.inst v) :=
  proof_den_subst a d _

theorem proof_den_congr {Γ Γ' : Ctx S} {A : S.Ty} {a a' : Tm S .imp Γ A} (h : Eqv a a')
    {d d' : Tm S .pure Γ' (ctx Γ)} (hd : PEqv d d') : Eqv (den a d) (den a' d') :=
  Eqv.app_congr _ (Eqv.subst_congr h (proof_unpackAt_congr hd))

theorem proof_den_bind {Γ Γ' : Ctx S} {A B : S.Ty} {t : Tm S .imp Γ B} {a : Tm S .imp Γ A}
    {t' : Tm S .imp (A :: Γ) B} (h : Eqv t (let_ a t')) (d : Tm S .pure Γ' (ctx Γ)) :
    Eqv (den t d)
      (let_ (a.subst (unpackAt d))
        ((enc B).app (t'.subst ((unpackAt d.wk).cons (.var .z))))) := by
  have h₁ := proof_den_congr h (PEqv.refl d)
  have h₂ := Eqv.app_let (enc B) (a.subst (unpackAt d)) (t'.subst (unpackAt d).lift)
  simp only [den, Tm.subst] at h₁
  rw [Subst.lift_eq, proof_unpackAt_renR] at h₁ h₂
  exact h₁.trans h₂

end Syn

end SSA
