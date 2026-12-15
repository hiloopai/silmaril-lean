module

public import Silmaril.SSA.Krishnaswami.Complete.Complete.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Complete/Complete.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

variable {S : Sig}

open Tm

namespace Syn

theorem proof_interp_eq : {Γ : Ctx S} → {A : S.Ty} → (a : Tm S .imp Γ A) →
    (interp S).interp a = kmk (den a (.var .z))
  | _, _, .var x => by
    simp only [Interp.interp, interp_var, synmk]
    refine kmk_eq_kmk.2 ?_
    simp only [den, tmnorm]
    exact ((Eqv.app_pure (enc _) ((dec _).inst (proj x))).trans (enc_dec_inst (proj x))).symm
  | Γ, _, .pop p a => by
    simp only [Interp.interp, proof_interp_eq a, synmk]
    refine kmk_eq_kmk.2 ?_
    simp only [bindT, tmnorm]
    refine den_step (Eqv.pop_bind p a) _ ?_
    simp only [tmnorm]
    tm_beta
    have h₁ := PEqv.inst_congr_right (enc (S.ptrg p))
      (PEqv.pop_congr p (dec_enc_inst (.var .z : Tm S .pure [S.psrc p, ctx Γ] (S.psrc p))))
    have h₂ := Eqv.app_pure (enc (S.ptrg p))
      (.pop p (.var .z) : Tm S .pure [S.psrc p, ctx Γ] (S.ptrg p))
    simp only [PEqv, tmnorm] at h₁ h₂
    exact h₁.trans h₂.symm
  | Γ, _, .eop f a => by
    simp only [Interp.interp, proof_interp_eq a, synmk]
    refine kmk_eq_kmk.2 ?_
    simp only [bindT, tmnorm]
    refine den_step (Eqv.eop_bind f a) _ ?_
    simp only [tmnorm]
    tm_beta
    exact Eqv.app_congr _ (.eop_congr f (dec_enc_var .z))
  | _, _, .let_ a b => by
    simp only [Interp.interp, proof_interp_eq a, proof_interp_eq b, synmk]
    refine kmk_eq_kmk.2 ?_
    simp only [bindT, tmnorm]
    refine den_step (.refl _) _ ?_
    simp only [tmnorm]
    exact den_pair_enc b _ _
  | _, _, .unit => by
    simp only [Interp.interp, synmk]
    refine kmk_eq_kmk.2 ?_
    simp only [den, tmnorm]
    exact (Eqv.app_var unit).symm
  | Γ, _, .pair (A := A) (B := B) a b => by
    simp only [Interp.interp, proof_interp_eq a, proof_interp_eq b, synmk]
    refine kmk_eq_kmk.2 ?_
    simp only [bindT, tmnorm]
    refine den_step (Eqv.pair_bind a b) _ ?_
    simp only [tmnorm]
    tm_beta
    rw [wk_subst_cons]
    have h₁ := let_den b (.var (.s .z) : Tm S .pure [A, ctx Γ] (ctx Γ))
      (pair ((enc A).inst (.var (.s .z))).up (var .z))
    have h₂ := Eqv.app_let (enc (.prod A B))
      (b.subst (unpackAt (.var (.s .z) : Tm S .pure [A, ctx Γ] (ctx Γ))))
      (pair (var (.s .z)) (var .z))
    have h₃ := Eqv.app_pure (enc (.prod A B))
      (.pair (.var (.s .z)) (.var .z) : Tm S .pure [B, A, ctx Γ] (.prod A B))
    have h₄ := enc_pair (.var (.s .z) : Tm S .pure [B, A, ctx Γ] A) (.var .z)
    simp only [PEqv, tmnorm] at h₁ h₂ h₃ h₄
    exact h₁.trans (h₂.trans (.let_congr (.refl _) (h₃.trans h₄))).symm
  | Γ, _, .inl (A := A) (B := B) a => by
    simp only [Interp.interp, proof_interp_eq a, synmk]
    refine kmk_eq_kmk.2 ?_
    simp only [bindT, tmnorm]
    refine den_step (Eqv.inl_bind a) _ ?_
    simp only [tmnorm]
    tm_beta
    have h₁ := Eqv.app_pure (enc (.sum A B)) (.inl (.var .z) : Tm S .pure [A, ctx Γ] (.sum A B))
    have h₂ := enc_inl (B := B) (.var .z : Tm S .pure [A, ctx Γ] A)
    simp only [PEqv, tmnorm] at h₁ h₂
    exact (h₁.trans h₂).symm
  | Γ, _, .inr (A := A) (B := B) a => by
    simp only [Interp.interp, proof_interp_eq a, synmk]
    refine kmk_eq_kmk.2 ?_
    simp only [bindT, tmnorm]
    refine den_step (Eqv.inr_bind a) _ ?_
    simp only [tmnorm]
    tm_beta
    have h₁ := Eqv.app_pure (enc (.sum A B)) (.inr (.var .z) : Tm S .pure [B, ctx Γ] (.sum A B))
    have h₂ := enc_inr (A := A) (.var .z : Tm S .pure [B, ctx Γ] B)
    simp only [PEqv, tmnorm] at h₁ h₂
    exact (h₁.trans h₂).symm
  | _, _, .abort a => by
    simp only [Interp.interp, proof_interp_eq a, synmk]
    refine kmk_eq_kmk.2 ?_
    simp only [bindT, abortT, tmnorm]
    refine den_step (Eqv.abort_bind a) _ ?_
    simp only [tmnorm]
    tm_beta
    simp only [enc, tmnorm]
    exact (Eqv.let_abort _ _).symm
  | Γ, X, .letpair (A := A) (B := B) a c => by
    simp only [Interp.interp, proof_interp_eq a, proof_interp_eq c, synmk]
    refine kmk_eq_kmk.2 ?_
    simp only [bindT, tmnorm]
    refine den_step (Eqv.letpair_bind a c) _ ?_
    simp only [enc, tmnorm]
    tm_beta
    have h₁ := den_pair_enc c
      (.pair (.var (.s .z)) ((enc A).inst (pr₁ (.var .z))) :
        Tm S .pure [.prod A B, ctx Γ] (ctx (A :: Γ))) (pr₂ (.var .z))
    have h₂ : SubstEqv
        ((unpackAt (Γ := A :: Γ)
          (.pair (.var (.s .z)) ((enc A).inst (pr₁ (.var .z))) :
            Tm S .pure [.prod A B, ctx Γ] (ctx (A :: Γ)))).cons (pr₂ (.var .z)))
        (((unpackAt (.var (.s .z))).cons (pr₁ (.var .z))).cons (pr₂ (.var .z))) :=
      (unpackAt_pair_enc _ _).cons (.refl _)
    have h₃ := Eqv.letpair_pure (.var .z : Tm S .pure [.prod A B, ctx Γ] (.prod A B))
      ((c.ren Ren.wk.lift.lift).subst
        ((unpackAt (.var (.s .z))).cons (.var .z)).lift.lift)
    have e : Tm.subst₂ ((c.ren Ren.wk.lift.lift).subst
          ((unpackAt (.var (.s .z) : Tm S .pure [.prod A B, ctx Γ] (ctx Γ))).cons
            (.var .z)).lift.lift) (pr₁ (.var .z)) (pr₂ (.var .z))
        = c.subst (((unpackAt (.var (.s .z))).cons (pr₁ (.var .z))).cons (pr₂ (.var .z))) := by
      simp only [Tm.subst₂, subst_subst, subst_ren]
      congr 1
      funext D x
      match x with
      | .z => simp only [tmnorm]
      | .s .z => simp only [tmnorm]
      | .s (.s y) => simp only [tmnorm]
    rw [e] at h₃
    simp only [tmnorm] at h₃
    exact h₁.trans ((Eqv.app_congr _ (Eqv.subst_congr_right c h₂)).trans
      (Eqv.app_congr _ h₃.symm))
  | Γ, X, .case (A := A) (B := B) a b c => by
    simp only [Interp.interp, proof_interp_eq a, proof_interp_eq b, proof_interp_eq c, synmk]
    refine kmk_eq_kmk.2 ?_
    simp only [bindT, caseT, tmnorm]
    refine den_step (Eqv.case_bind a b c) _ ?_
    simp only [tmnorm]
    tm_beta
    rw [wk₁_subst_cons_lift, wk₁_subst_cons_lift, Subst.lift_eq, unpackAt_renR, Subst.lift_eq,
      unpackAt_renR]
    simp only [enc, tmnorm]
    have h₁ := Eqv.case_case (.var .z : Tm S .imp [.sum A B, ctx Γ] (.sum A B))
      (.inl ((enc A).inst (.var .z)).up) (.inr ((enc B).inst (.var .z)).up)
      (den b (.pair (.var (.s (.s .z))) (.var .z)))
      (den c (.pair (.var (.s (.s .z))) (.var .z)))
    have h₂ := Eqv.case_beta_l_pure (Γ := [A, .sum A B, ctx Γ]) (B := ty B)
      ((enc A).inst (.var .z))
      (den b (.pair (.var (.s (.s (.s .z)))) (.var .z)))
      (den c (.pair (.var (.s (.s (.s .z)))) (.var .z)))
    have h₃ := Eqv.case_beta_r_pure (Γ := [B, .sum A B, ctx Γ]) (A := ty A)
      ((enc B).inst (.var .z))
      (den b (.pair (.var (.s (.s (.s .z)))) (.var .z)))
      (den c (.pair (.var (.s (.s (.s .z)))) (.var .z)))
    have h₄ := den_pair_enc b (.var (.s (.s .z)) : Tm S .pure [A, .sum A B, ctx Γ] (ctx Γ))
      (.var .z)
    have h₅ := den_pair_enc c (.var (.s (.s .z)) : Tm S .pure [B, .sum A B, ctx Γ] (ctx Γ))
      (.var .z)
    have h₆ := Eqv.let_case (.var .z : Tm S .imp [.sum A B, ctx Γ] (.sum A B))
      (b.subst ((unpackAt (.var (.s (.s .z)))).cons (.var .z)))
      (c.subst ((unpackAt (.var (.s (.s .z)))).cons (.var .z)))
      ((enc X).inst (.var .z)).up
    simp only [tmnorm] at h₁ h₂ h₃ h₆
    exact h₁.trans ((Eqv.case_congr (.refl _) (h₂.trans h₄) (h₃.trans h₅)).trans h₆.symm)
  | Γ, X, .iter (A := A) a b => by
    simp only [Interp.interp, proof_interp_eq a, proof_interp_eq b, synmk]
    refine kmk_eq_kmk.2 ?_
    simp only [bindT, iterT, tmnorm]
    refine den_step (Eqv.iter_bind a b) _ ?_
    simp only [tmnorm]
    tm_beta
    rw [wk₁_subst_cons_lift, Subst.lift_eq, unpackAt_renR]
    simp only [tmnorm]
    -- the body of the loop, with its context unpacked from `p` and its state a variable
    have hB : Tm.wk₁ (C := A)
          (b.subst ((unpackAt (.var (.s .z) : Tm S .pure [A, ctx Γ] (ctx Γ))).cons (.var .z)))
        = b.subst ((unpackAt (.var (.s (.s .z)))).cons (.var .z)) := by
      simp only [Tm.wk₁, ren_subst, Subst.renR_cons, unpackAt_renR, tmnorm]
    -- the hypothesis of uniformity, for the pure map `enc A` between the two state types
    have hyp : Eqv
        (case
          (case (b.subst ((unpackAt (.var (.s .z) : Tm S .pure [A, ctx Γ] (ctx Γ))).cons
              (.var .z)))
            (inl ((enc X).inst (.var .z)).up) (inr (var .z)))
          (inl (var .z)) (inr ((enc A).inst (.var .z) : Tm S .pure [A, ctx Γ] (ty A)).up.wk₁))
        (Tm.substTop (den b (.pair (.var (.s .z)) (.var .z)))
          ((enc A).inst (.var .z) : Tm S .pure [A, ctx Γ] (ty A))) := by
      have k₁ := Eqv.case_case
        (b.subst ((unpackAt (.var (.s .z) : Tm S .pure [A, ctx Γ] (ctx Γ))).cons (.var .z)))
        (inl ((enc X).inst (.var .z)).up) (inr (var .z))
        (inl (var .z) : Tm S .imp [ty X, A, ctx Γ] (.sum (ty X) (ty A)))
        (inr ((enc A).inst (.var .z)).up)
      have k₂ := Eqv.case_beta_l_pure (Γ := [X, A, ctx Γ]) (B := A) ((enc X).inst (.var .z))
        (inl (var .z) : Tm S .imp [ty X, X, A, ctx Γ] (.sum (ty X) (ty A)))
        (inr ((enc A).inst (.var .z)).up)
      have k₃ := Eqv.case_beta_r_pure (Γ := [A, A, ctx Γ]) (A := ty X) (.var .z)
        (inl (var .z) : Tm S .imp [ty X, A, A, ctx Γ] (.sum (ty X) (ty A)))
        (inr ((enc A).inst (.var .z)).up)
      have k₄ := Eqv.case_bind
        (b.subst ((unpackAt (.var (.s .z) : Tm S .pure [A, ctx Γ] (ctx Γ))).cons (.var .z)))
        (inl ((enc X).inst (.var .z)).up : Tm S .imp [X, A, ctx Γ] (.sum (ty X) (ty A)))
        (inr ((enc A).inst (.var .z)).up)
      have k₅ := den_pair_enc b (.var (.s .z) : Tm S .pure [A, ctx Γ] (ctx Γ)) (.var .z)
      simp only [Tm.app, enc, tmnorm] at k₁ k₂ k₃ k₄ k₅ ⊢
      exact k₁.trans ((Eqv.case_congr (.refl _) k₂ k₃).trans (k₄.trans k₅.symm))
    have h₁ := Eqv.unif_var ((enc A).inst (.var .z) : Tm S .pure [A, ctx Γ] (ty A))
      (case (b.subst ((unpackAt (.var (.s .z))).cons (.var .z)))
        (inl ((enc X).inst (.var .z)).up) (inr (var .z)))
      (den b (.pair (.var (.s .z)) (.var .z))) hyp
    have h₂ := Eqv.let_iter (.var .z : Tm S .imp [A, ctx Γ] A)
      (b.subst ((unpackAt (.var (.s (.s .z)))).cons (.var .z)))
      ((enc X).inst (.var .z)).up
    simp only [Tm.wk₁, Tm.ren, Ren.lift] at h₁
    rw [← Tm.wk₁, hB] at h₁
    simp only [tmnorm] at h₁ h₂
    exact h₁.symm.trans h₂.symm

theorem proof_den_pack {Γ : Ctx S} {A : S.Ty} (a : Tm S .imp Γ A) :
    Eqv (den a (pack Γ)) ((enc A).app a) := by
  have h := Eqv.app_congr (enc A) (Eqv.subst_congr_right a (unpackAt_pack Γ))
  rwa [subst_id] at h

theorem proof_interpP_eq {Γ : Ctx S} {A : S.Ty} (v : Tm S .pure Γ A) :
    (interp S).interpP v = mk ((enc A).inst (v.subst (unpackAt (.var .z)))) := by
  have h₁ := (interp S).interp_up (ε := .imp) v
  have h₂ := proof_interp_eq (v.up : Tm S .imp Γ A)
  rw [h₁] at h₂
  generalize (interp S).interpP v = m at h₂ ⊢
  induction m using Syn.ind with
  | h w =>
    have h₂' : Eqv (w.up : Tm S .imp [Syn.ctx Γ] (Syn.ty A)) (den v.up (.var .z)) :=
      kmk_eq_kmk.1 h₂
    refine mk_eq_mk.2 ?_
    have h₃ := Eqv.app_pure (enc A) (v.subst (unpackAt (.var .z) : Subst Γ [Syn.ctx Γ]))
    simp only [den, Tm.up_subst] at h₂' h₃ ⊢
    exact h₂'.trans h₃

theorem proof_dec_app_enc_app {Γ : Ctx S} {A : S.Ty} (a : Tm S .imp Γ A) :
    Eqv ((dec A).app ((enc A).app a)) a :=
  (Eqv.app_app (dec A) (enc A) a).trans ((Eqv.app_congr_left (dec_enc A) a).trans
    (Eqv.app_var a))

theorem proof_interp_eq_iff {Γ : Ctx S} {A : S.Ty} {a a' : Tm S .imp Γ A} :
    (interp S).interp a = (interp S).interp a' ↔ a ≈ a' := by
  refine ⟨fun h => ?_, fun h => (interp S).sound h⟩
  rw [proof_interp_eq a, proof_interp_eq a'] at h
  have h₁ := Eqv.inst (kmk_eq_kmk.1 h) (pack Γ)
  simp only [tmnorm] at h₁
  have h₂ := (proof_den_pack a).symm.trans (h₁.trans (proof_den_pack a'))
  exact (proof_dec_app_enc_app a).symm.trans ((Eqv.app_congr (dec A) h₂).trans (proof_dec_app_enc_app a'))

end Syn

theorem Syn.proof_interpL_eq_iff {Γ : Ctx S} {L : S.LTy} {P : S.CTy} {u u' : LTm S Γ L P} :
    (Syn.interp S).interpL u = (Syn.interp S).interpL u' ↔ LEqv u u' := by
  refine ⟨fun h => ?_, fun h => (Syn.interp S).sound_lab h⟩
  have hc : IterComplete (S := S) (ι := Unit) (fun _ => Syn.K S) (fun _ => Syn.interp S) :=
    fun _ _ h => Syn.proof_interp_eq_iff.1 (h ())
  exact (complete_iff _ _).1 hc u u' fun _ => h

end SSA
