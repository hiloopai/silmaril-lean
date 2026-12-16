module

public import Silmaril.Proofs.SSA.BasePreservation.AddressTest.Domain

/-! Simultaneous reindexing and input restriction. Adapt the public base
S3 and S5 inductions. Replacement is the only rule left to the caller. -/

public section

namespace SSA.BasePreservation.AddressTest.Proofs

open Ref Nom SSA.Std SepAlg BaseStructure Escape

variable {N : Type} [DecidableEq N] [Infinite N] {k : ℕ} {j : Site.J N}

private theorem thread {Γ : Ctx sig} {A B : sig.Ty} (P : Assn (model N) (B :: Γ))
    (U : Assn (model N) Γ) :
    (P.star U.wk).ren (Ren.wk (A := A)).lift = (P.ren Ren.wk.lift).star U.wk.wk := by
  apply Assn.ext
  rintro ⟨⟨γ, x⟩, y⟩
  simp only [Assn.star, Assn.ren, Assn.wk, Assn.map]
  rw [Model.renEnv_lift, Model.renEnv_wk]

local macro "domain " d:ident s:ident u:ident h:ident : tactic =>
  `(tactic| (simp only [Works, ctx]; intro $d $s $u $h))

set_option maxHeartbeats 4000000 in
theorem rules (hr : Comparisons N k) (d : Proven j) : Works k j := by
  induction d with
  | stoup => domain Δ σ U hg; exact .stoup
  | top => domain Δ σ U hg; exact .top
  | lam _ ih =>
    domain Δ σ U hg
    have h := ih σ.lift U.wk (lift hg)
    simp only [restrict, csubst] at h ⊢
    rw [← LTyR.wk_star] at h
    exact .lam h
  | fixTotal ρ hρ hwf _ _ ih ih' =>
    domain Δ σ U hg
    have h := ih' σ.lift U.wk (lift hg)
    simp only [restrict, csubst, subst_wk] at h ⊢
    simp only [LTyR.star_prod, ← LTyR.wk_star, LTyR.lower_star_wk] at h
    rw [LTyR.ex_star]
    exact .fixTotal ρ hρ hwf (ih σ U hg) h
  | subLab _ hM ih => domain Δ σ U hg; exact .subLab (ih σ U hg) ((hM.substS σ).star U)
  | narrowLab _ hL ih => domain Δ σ U hg; exact .narrowLab (ih σ U hg) ((hL.substS σ).star U)
  | meet _ _ ih ih' =>
    domain Δ σ U hg
    simp only [restrict, csubst]
    rw [LTyR.meet_star]
    exact .meet (ih σ U hg) (ih' σ U hg)
  | frameLab _ F ih =>
    domain Δ σ U hg
    simp only [restrict, csubst]
    rw [swap _ _ U, swap _ _ U]
    exact .frameLab (ih σ U hg) (F.substS σ)
  | exLab _ ih =>
    domain Δ σ U hg
    have h := ih σ.lift U.wk (lift hg)
    simp only [restrict, csubst, subst_wk] at h ⊢
    rw [← LTyR.wk_star] at h
    rw [LTyR.ex_star]
    exact .exLab h
  | app _ v hφ ih =>
    domain Δ σ U hg
    have h := ih σ U hg
    simp only [restrict, csubst] at h ⊢
    exact .app h (v.subst σ) (hφ)
  | let_ _ ih =>
    domain Δ σ U hg
    have h := ih σ.lift U.wk (lift hg)
    simp only [restrict, csubst] at h ⊢
    rw [← LTyR.wk_star, ← Assn.pure_wk_eq (Assn.isPure_eqTop _)] at h
    exact .let_ h
  | letpair _ ih =>
    domain Δ σ U hg
    have h := ih σ.lift.lift U.wk.wk (lift (lift hg))
    simp only [restrict, csubst] at h ⊢
    rw [← LTyR.wk_star, ← LTyR.wk_star, ← Assn.pure_wk₂_eq (Assn.isPure_pairTop _)] at h
    exact .letpair h
  | case _ _ ih ih' =>
    domain Δ σ U hg
    have h := ih σ.lift U.wk (lift hg)
    have h' := ih' σ.lift U.wk (lift hg)
    simp only [restrict, csubst] at h h' ⊢
    rw [← LTyR.wk_star, ← Assn.pure_wk_eq (Assn.isPure_inlTop _)] at h
    rw [← LTyR.wk_star, ← Assn.pure_wk_eq (Assn.isPure_inrTop _)] at h'
    exact .case h h'
  | abort v =>
    domain Δ σ U hg
    simp only [restrict, csubst]
    exact .abort (v.subst σ)
  | conseq _ hP ih => domain Δ σ U hg; exact .conseq (ih σ U hg) (Assn.star_mono_left (hP.substS σ) U)
  | narrowReg _ hL ih => domain Δ σ U hg; exact .narrowReg (ih σ U hg) ((hL.substS σ).star U)
  | or _ _ ih ih' =>
    domain Δ σ U hg
    simp only [restrict, csubst, Assn.or_star_eq]
    exact .or (ih σ U hg) (ih' σ U hg)
  | bot =>
    domain Δ σ U hg
    simp only [restrict, csubst]
    rw [Assn.bot_star_eq]
    exact .bot
  | frameReg _ F ih =>
    domain Δ σ U hg
    simp only [restrict, csubst]
    rw [swap _ _ U, star_right_comm _ _ U]
    exact .frameReg (ih σ U hg) (F.substS σ)
  | exReg _ ih =>
    domain Δ σ U hg
    have h := ih σ.lift U.wk (lift hg)
    simp only [restrict, csubst, subst_wk] at h ⊢
    rw [← LTyR.wk_star] at h
    rw [ex_star]
    exact .exReg h
  | op v e _ ih =>
    domain Δ σ U hg
    have h := ih σ.lift U.wk (lift hg)
    simp only [restrict, csubst] at h ⊢
    rw [← LTyR.wk_star, ← Assn.star_assoc_wk_eq] at h
    rw [star_assoc]
    exact .op (v.subst σ) (e.subst σ) h
  | opFresh v e hf _ ih =>
    domain Δ σ U hg
    have h := ih σ.lift U.wk (lift hg)
    simp only [restrict, csubst] at h ⊢
    rw [← LTyR.wk_star, push (lift hg).1, ← Assn.star_assoc_wk_eq] at h
    rw [star_assoc]
    exact .opFresh (v.subst σ) (e.subst σ) hf (.conseq h (fun δ w a => ⟨a.1, Assn.fresh_substS σ δ a.2⟩))
  | inhale _ ih =>
    domain Δ σ U hg
    have h := ih σ.lift U.wk (lift hg)
    simp only [restrict, csubst] at h ⊢
    rw [← LTyR.wk_star, ← Assn.star_assoc_wk_eq] at h
    exact .inhale h
  | inhaleTotal hav _ ih =>
    domain Δ σ U hg
    have h := ih σ.lift U.wk (lift hg)
    simp only [restrict, csubst] at h ⊢
    rw [← LTyR.wk_star, ← Assn.star_assoc_wk_eq] at h
    exact .inhaleTotal (hav.substS σ) h
  | exhale e hd _ ih =>
    domain Δ σ U hg
    have h := ih σ.lift U.wk (lift hg)
    simp only [restrict, csubst] at h ⊢
    rw [← LTyR.wk_star, ← Assn.pure_wk_eq (Assn.isPure_eqTop _)] at h
    rw [star_assoc]
    exact .exhale (e.subst σ) (fun δ => by rw [RTm.fam_substS]; exact hd _) h
  | observe e hf _ ih =>
    domain Δ σ U hg
    have h := ih σ.lift U.wk (lift hg)
    simp only [restrict, csubst] at h ⊢
    rw [← LTyR.wk_star, ← Assn.pure_assoc_wk'_eq (Assn.isPure_eqTop _)] at h
    rw [star_assoc]
    exact .observe (e.subst σ) (fun δ => by rw [RTm.fam_substS]; exact hf _) h
  | new _ ih =>
    domain Δ σ U hg
    have h := ih σ.lift U.wk (lift hg)
    simp only [restrict, csubst] at h ⊢
    rw [← LTyR.wk_star, push (lift hg).1] at h
    exact .new (.conseq h (fun δ w a => ⟨a.1, Assn.fresh_substS σ δ a.2⟩))
  | subEffectReg _ hle ih => domain Δ σ U hg; exact .subEffectReg (ih σ U hg) hle
  | thenReg _ δ ih =>
    domain Δ σ U hg
    have h := Der.thenReg (ih σ U hg) δ
    simp only [restrict, csubst] at h ⊢
    rw [LTyR.seq_star]
    exact h
  | thenLab _ δ ih =>
    domain Δ σ U hg
    have h := Der.thenLab (ih σ U hg) δ
    simp only [restrict, csubst] at h ⊢
    rw [LTyR.seq_star, LTyR.seq_star]
    exact h
  | roInv _ hro F' F δ ih =>
    domain Δ σ U hg
    have h := Der.roInv (ih σ U hg) hro (F'.substS σ) (F.substS σ)
      δ
    simp only [restrict, csubst] at h ⊢
    rw [LTyR.seq_star, swap _ _ U, star_right_comm _ _ U, pushLabel hg.1, push hg.1]
    exact h
  | eqEffectReg _ _ _ ih ihe ih' =>
    domain Δ σ U hg; exact .eqEffectReg (ih σ U hg) (ihe σ U hg) (ih' σ U hg)
  | eqEffectLab _ hM _ _ ih ihe ih' =>
    domain Δ σ U hg
    exact .eqEffectLab (ih σ U hg) (LTyR.star_set_eq (subst_set_eq hM σ) U) (ihe σ U hg) (ih' σ U hg)
  | conseqEq _ hP ih => domain Δ σ U hg; exact .conseqEq (ih σ U hg) (Assn.star_mono_left (hP.substS σ) U)
  | narrowEq _ hL ih => domain Δ σ U hg; exact .narrowEq (ih σ U hg) ((hL.substS σ).star U)
  | orEq _ _ ih ih' =>
    domain Δ σ U hg
    simp only [restrict, csubst, Assn.or_star_eq]
    exact .orEq (ih σ U hg) (ih' σ U hg)
  | exEq _ ih =>
    domain Δ σ U hg
    have h := ih σ.lift U.wk (lift hg)
    simp only [restrict, csubst, subst_wk] at h ⊢
    rw [← LTyR.wk_star] at h
    rw [ex_star]
    exact .exEq h
  | botEq r s =>
    domain Δ σ U hg
    simp only [restrict, csubst]
    rw [Assn.bot_star_eq]
    exact .botEq (r.subst σ) (s.subst σ)
  | frameEq _ F ih =>
    domain Δ σ U hg
    simp only [restrict, csubst]
    rw [swap _ _ U, star_right_comm _ _ U]
    exact .frameEq (ih σ U hg) (F.substS σ)
  | effEq _ hL ih => domain Δ σ U hg; exact .effEq (ih σ U hg) (LTyR.star_set_eq (subst_set_eq hL σ) U)
  | subEq _ hM ih => domain Δ σ U hg; exact .subEq (ih σ U hg) ((hM.substS σ).star U)
  | narrowEqLab _ hL ih => domain Δ σ U hg; exact .narrowEqLab (ih σ U hg) ((hL.substS σ).star U)
  | frameEqLab _ F ih =>
    domain Δ σ U hg
    simp only [restrict, csubst]
    rw [swap _ _ U, swap _ _ U]
    exact .frameEqLab (ih σ U hg) (F.substS σ)
  | effEqLab _ hL hM ih =>
    domain Δ σ U hg
    exact .effEqLab (ih σ U hg) (LTyR.star_set_eq (subst_set_eq hL σ) U) (LTyR.star_set_eq (subst_set_eq hM σ) U)
  | congLam _ ih =>
    domain Δ σ U hg
    have h := ih σ.lift U.wk (lift hg)
    simp only [restrict, csubst] at h ⊢
    rw [← LTyR.wk_star] at h
    exact .congLam h
  | congApp _ v ih =>
    domain Δ σ U hg
    have h := ih σ U hg
    simp only [restrict, csubst] at h ⊢
    exact .congApp h (subst_valEq v σ)
  | congLet hv _ ih =>
    domain Δ σ U hg
    have h := ih σ.lift U.wk (lift hg)
    simp only [restrict, csubst] at h ⊢
    rw [← LTyR.wk_star, ← Assn.pure_wk_eq (Assn.isPure_eqTop _)] at h
    exact .congLet (subst_valEq hv σ) h
  | congLetpair hv _ ih =>
    domain Δ σ U hg
    have h := ih σ.lift.lift U.wk.wk (lift (lift hg))
    simp only [restrict, csubst] at h ⊢
    rw [← LTyR.wk_star, ← LTyR.wk_star, ← Assn.pure_wk₂_eq (Assn.isPure_pairTop _)] at h
    exact .congLetpair (subst_valEq hv σ) h
  | congOp e hv _ ih =>
    domain Δ σ U hg
    have h := ih σ.lift U.wk (lift hg)
    simp only [restrict, csubst] at h ⊢
    rw [← LTyR.wk_star, ← Assn.star_assoc_wk_eq] at h
    rw [star_assoc]
    exact .congOp (e.subst σ) (subst_valEq hv σ) h
  | congCase hv _ _ ih ih' =>
    domain Δ σ U hg
    have h := ih σ.lift U.wk (lift hg)
    have h' := ih' σ.lift U.wk (lift hg)
    simp only [restrict, csubst] at h h' ⊢
    rw [← LTyR.wk_star, ← Assn.pure_wk_eq (Assn.isPure_inlTop _)] at h
    rw [← LTyR.wk_star, ← Assn.pure_wk_eq (Assn.isPure_inrTop _)] at h'
    exact .congCase (subst_valEq hv σ) h h'
  | arrEta _ _ ih ih' =>
    domain Δ σ U hg
    have h := ih σ U hg
    simp only [restrict, RTm.subst, subst_wk, Tm.subst_lift_z] at h ⊢
    exact .arrEta h (ih' σ U hg)
  | stoupBetaLab _ _ ih ih' =>
    domain Δ σ U hg
    have h' := ih' σ U hg
    simp only [restrict, ssubst_subst] at h' ⊢
    exact .stoupBetaLab (ih σ U hg) h'
  | arrBeta _ _ ih ih' =>
    domain Δ σ U hg
    have h' := ih' σ U hg
    simp only [restrict, subst_subst₁] at h' ⊢
    exact .arrBeta (ih σ U hg) h'
  | letBeta _ _ ih ih' =>
    domain Δ σ U hg
    have h' := ih' σ U hg
    simp only [restrict, subst_subst₁] at h' ⊢
    exact .letBeta (ih σ U hg) h'
  | prodBeta _ _ ih ih' =>
    domain Δ σ U hg
    have h' := ih' σ U hg
    simp only [restrict, subst_subst₂] at h' ⊢
    exact .prodBeta (ih σ U hg) h'
  | prodEta _ _ ih ih' =>
    domain Δ σ U hg
    have h := ih σ U hg
    have h' := ih' σ U hg
    simp only [restrict, RTm.subst, subst_pair, subst_subst₁] at h h' ⊢
    exact .prodEta h h'
  | sumBetaL _ _ ih ih' =>
    domain Δ σ U hg
    have h' := ih' σ U hg
    simp only [restrict, subst_subst₁] at h' ⊢
    exact .sumBetaL (ih σ U hg) h'
  | sumBetaR _ _ ih ih' =>
    domain Δ σ U hg
    have h' := ih' σ U hg
    simp only [restrict, subst_subst₁] at h' ⊢
    exact .sumBetaR (ih σ U hg) h'
  | sumEta _ _ ih ih' =>
    domain Δ σ U hg
    have h := ih σ U hg
    have h' := ih' σ U hg
    have el : ∀ {A B : sig.Ty}, Tm.subst σ.lift
        (Tm.inl (.var .z) : Tm sig .pure (A :: _) (.sum A B)) = .inl (.var .z) :=
      fun {_ _} => congrArg Tm.inl (Tm.subst_lift_z σ)
    have er : ∀ {A B : sig.Ty}, Tm.subst σ.lift
        (Tm.inr (.var .z) : Tm sig .pure (B :: _) (.sum A B)) = .inr (.var .z) :=
      fun {_ _} => congrArg Tm.inr (Tm.subst_lift_z σ)
    simp only [restrict, RTm.subst, subst_substTop, subst_subst₁, el, er] at h h' ⊢
    exact .sumEta h h'
  | stoupBetaReg _ _ ih ih' =>
    domain Δ σ U hg
    have h' := ih' σ U hg
    simp only [restrict, ssubst_subst] at h' ⊢
    exact .stoupBetaReg (ih σ U hg) h'
  | zeroEta u _ _ ih ih' => domain Δ σ U hg; exact .zeroEta (u.subst σ) (ih σ U hg) (ih' σ U hg)
  | rewrite r hvw _ _ ih ih' =>
    domain Δ σ U hg
    have h := ih σ U hg
    have h' := ih' σ U hg
    simp only [restrict, subst_subst₁] at h h' ⊢
    exact .rewrite (r.subst σ.lift)
      (fun δ hne => by
        rw [Model.val_subst, Model.val_subst]
        have hd := Assn.nonempty_of_star hne
        exact hvw _ hd) h h'
  | fixBeta _ _ ih ih' =>
    domain Δ σ U hg
    have h' := ih' σ U hg
    simp only [restrict, ssubst_subst] at h' ⊢
    exact .fixBeta (ih σ U hg) h'
  | fixNat _ _ ih ih' =>
    domain Δ σ U hg
    have h := ih σ U hg
    have h' := ih' σ U hg
    simp only [restrict, RTm.subst, ssubst_subst] at h h' ⊢
    exact .fixNat h h'
  | fixDiag _ _ ih ih' =>
    domain Δ σ U hg
    have h' := ih' σ U hg
    simp only [restrict, RTm.subst, ssubst_subst] at h' ⊢
    exact .fixDiag (ih σ U hg) h'
  | fixUnique ρ hρ hwf _ _ _ iht ihs ih =>
    domain Δ σ U hg
    have ht := iht σ.lift U.wk (lift hg)
    have h := ih σ U hg
    have hs := ihs σ U hg
    simp only [restrict, csubst, subst_wk, ssubst_subst] at ht hs h ⊢
    simp only [LTyR.star_prod, ← LTyR.wk_star, LTyR.lower_star_wk] at ht
    rw [LTyR.ex_star] at h hs ⊢
    exact .fixUnique ρ hρ hwf ht hs h
  | congInhale _ ih =>
    domain Δ σ U hg
    have h := ih σ.lift U.wk (lift hg)
    simp only [restrict, csubst] at h ⊢
    rw [← LTyR.wk_star, ← Assn.star_assoc_wk_eq] at h
    exact .congInhale h
  | congExhale e hd _ ih =>
    domain Δ σ U hg
    have h := ih σ.lift U.wk (lift hg)
    simp only [restrict, csubst] at h ⊢
    rw [← LTyR.wk_star, ← Assn.pure_wk_eq (Assn.isPure_eqTop _)] at h
    rw [star_assoc]
    exact .congExhale (e.subst σ) (fun δ => by rw [RTm.fam_substS]; exact hd _) h
  | congObserve e hf _ ih =>
    domain Δ σ U hg
    have h := ih σ.lift U.wk (lift hg)
    simp only [restrict, csubst] at h ⊢
    rw [← LTyR.wk_star, ← Assn.pure_assoc_wk'_eq (Assn.isPure_eqTop _)] at h
    rw [star_assoc]
    exact .congObserve (e.subst σ) (fun δ => by rw [RTm.fam_substS]; exact hf _) h
  | congNew _ ih =>
    domain Δ σ U hg
    have h := ih σ.lift U.wk (lift hg)
    simp only [restrict, csubst] at h ⊢
    rw [← LTyR.wk_star, push (lift hg).1] at h
    exact .congNew (.conseqEq h (fun δ w a => ⟨a.1, Assn.fresh_substS σ δ a.2⟩))
  | ghostAssnInhale r hPP' _ ih =>
    domain Δ σ U hg; exact .ghostAssnInhale (ε' := Fx.one) (r.subst σ.lift) (fun δ => hPP' _) (ih σ U hg)
  | ghostAssnExhale r hPP' _ ih =>
    domain Δ σ U hg; exact .ghostAssnExhale (ε' := Fx.one) (r.subst σ.lift) (fun δ => hPP' _) (ih σ U hg)
  | ghostAssnObserve r hPP' _ ih =>
    domain Δ σ U hg; exact .ghostAssnObserve (ε' := Fx.one) (r.subst σ.lift) (fun δ => hPP' _) (ih σ U hg)
  | par _ _ ht hu _ ih₁ ih₂ ih =>
    domain Δ σ U hg
    have h := ih σ.lift.lift U.wk.wk (lift (lift hg))
    have h₁ := ih₁ σ U hg
    have h₂ := ih₂ σ U hg
    simp only [restrict, csubst, Assn.substS_ren_wk_lift] at h h₁ h₂ ⊢
    rw [star_right_comm _ _ U, both hg.1]
    rw [← LTyR.wk_star, ← LTyR.wk_star, star_right_comm _ _ U.wk.wk, both (lift (lift hg)).1] at h
    rw [← thread] at h
    exact .par h₁ h₂ (subst_thr ht σ) (subst_thr hu σ) h
  | refillTotal e hd ha _ ih =>
    domain Δ σ U hg
    have h := ih σ.lift.lift U.wk.wk (lift (lift hg))
    simp only [restrict, csubst] at h ⊢
    rw [← LTyR.wk_star, ← LTyR.wk_star, push (lift (lift hg)).1, star_assoc] at h
    rw [star_assoc]
    exact .refillTotal (e.subst σ) (fun δ => by rw [RTm.fam_substS]; exact hd _)
      (subst_room ha σ.lift) h
  | newInhaleTotal ha _ ih =>
    domain Δ σ U hg
    have h := ih σ.lift.lift U.wk.wk (lift (lift hg))
    simp only [restrict, csubst] at h ⊢
    rw [← LTyR.wk_star, ← LTyR.wk_star, push (lift (lift hg)).1, star_assoc] at h
    exact .newInhaleTotal (ha.substS σ)
      (.conseq h (fun δ _ hw => ⟨hw.1, Assn.fresh_substS σ δ.1 hw.2⟩))
  | ax _ _ h => exact h.elim
  | @replace Γ l L A P F Q c ε₀ ε₁ ε₂ r _ hn he hq _ _ _ ic il ir =>
    exact hr ⟨Γ, A, l, L, P, F, Q, c, r, ε₀, ε₁, ε₂, hn, he, hq⟩ ic il ir
  | fixSim hf _ _ _ _ _ _ ih₁ ih₂ ih₃ ih₄ ih₅ ih₆ =>
    domain Δ σ U hg
    have h₁ := ih₁ σ U hg
    have h₂ := ih₂ σ U hg
    have h₃ := ih₃ σ U hg
    have h₅ := ih₅ σ U hg
    have h₆ := ih₆ σ U hg
    simp only [restrict, csubst, subst_set, ssubst_subst, RTm.subst] at h₁ h₂ h₃ h₅ h₆ ⊢
    simp only [← LTyR.set_star, LTyR.star_prod] at h₁ h₂ h₃
    exact .fixSim hf h₁ h₂ h₃ (ih₄ σ U hg) h₅ h₆
  | observeLaw e r hf he _ _ ih ih' =>
    domain Δ σ U hg
    have h := he.substS σ
    have h' := ih' σ U hg
    simp only [restrict, csubst, subst_subst₁] at h h' ⊢
    exact .observeLaw (e.subst σ) (r.subst σ.lift)
      (fun δ => by rw [RTm.fam_substS]; exact hf _) (fun δ w hw => h δ ((mem hg.1 _ δ w).mp hw).1) (ih σ U hg) h'
  | exhaleWeaken e r he hd _ _ ih ih' =>
    domain Δ σ U hg
    have h := ih σ U hg
    have h' := ih' σ U hg
    simp only [restrict, csubst] at h h' ⊢
    rw [star_assoc] at h h' ⊢
    exact .exhaleWeaken (e.subst σ) (r.subst σ.lift) (he.substS σ.lift)
      (fun δ => by rw [RTm.fam_substS]; exact hd _) h h'
  | exhaleInhale r hs _ _ ih ih' =>
    domain Δ σ U hg
    have h := ih σ U hg
    have h' := ih' σ U hg
    simp only [restrict, csubst, subst_havoc] at h h' ⊢
    rw [star_assoc] at h h' ⊢
    exact .exhaleInhale (r.subst σ) (fun δ => hs _) h h'
  | det _ hn _ hd _ ih₁ ih₂ ih =>
    domain Δ σ U hg
    have h := ih σ U hg
    simp only [restrict, RTm.subst, subst_wk, Tm.subst_lift_z] at h
    exact .det (ih₁ σ U hg) hn
      (ih₂ σ U hg) hd h
  | discard r _ hr _ _ ihc ih ih' =>
    domain Δ σ U hg
    have h := ih σ U hg
    have h' := ih' σ U hg
    have h₁ := ihc σ U hg
    simp only [restrict, csubst, RTm.subst, subst_wk] at h h' h₁ ⊢
    exact .discard (r.subst σ) h₁ hr h h'
  | duplicate r _ hr _ _ ihc ih ih' =>
    domain Δ σ U hg
    have h := ih σ U hg
    have h' := ih' σ U hg
    have h₁ := ihc σ U hg
    simp only [restrict, csubst, RTm.subst, subst_wk, subst_subst₁] at h h' h₁ ⊢
    exact .duplicate (r.subst σ.lift.lift) h₁ hr h h'
  | commuteRo r _ hr _ hs _ _ ihc ihd ih ih' =>
    domain Δ σ U hg
    have h := ih σ U hg
    have h' := ih' σ U hg
    have h₁ := ihc σ U hg
    have h₂ := ihd σ U hg
    simp only [restrict, csubst, RTm.subst, subst_wk, subst_ren_swap] at h h' h₁ h₂ ⊢
    exact .commuteRo (r.subst σ.lift.lift) h₁ hr
      h₂ hs h h'
  | newDiscard r _ _ ih ih' =>
    domain Δ σ U hg
    have h := ih σ U hg
    have h' := ih' σ U hg
    simp only [restrict, RTm.subst, subst_wk] at h h' ⊢
    exact .newDiscard (r.subst σ) h h'
  | exhaleExhale hd he _ _ ih ih' =>
    domain Δ σ U hg
    have h := ih σ U hg
    have h' := ih' σ U hg
    simp only [restrict, RTm.subst, Assn.substS_ren_wk_lift, subst_ren_swap] at h h' ⊢
    exact .exhaleExhale (fun δ => by rw [RTm.fam_substS]; exact hd _)
      (fun δ => by rw [RTm.fam_substS]; exact he _) h h'
  | inhaleExhale r ha hd _ _ ih ih' =>
    domain Δ σ U hg
    have h := ih σ U hg
    have h' := ih' σ U hg
    simp only [restrict, RTm.subst, subst_wk, csubst] at h h' ⊢
    exact .inhaleExhale (r.subst σ) (ha.substS σ) (fun δ => by rw [← Assn.substS_wk, RTm.fam_substS]; exact hd _) h h'
  | newInhaleExhale r ha hd _ _ ih ih' =>
    domain Δ σ U hg
    have h := ih σ U hg
    have h' := ih' σ U hg
    simp only [restrict, RTm.subst, subst_wk, csubst] at h h' ⊢
    exact .newInhaleExhale (r.subst σ) (ha.substS σ) (fun δ => by rw [← Assn.substS_wk, RTm.fam_substS]; exact hd _) h h'
  | newInhale r hs _ _ ih ih' =>
    domain Δ σ U hg
    have h := ih σ U hg
    have h' := ih' σ U hg
    simp only [restrict, RTm.subst] at h h' ⊢
    exact .newInhale (r.subst σ.lift) hs h h'
  | havocIdem hd _ _ ih ih' =>
    domain Δ σ U hg
    have h := ih σ U hg
    have h' := ih' σ U hg
    simp only [restrict, subst_havoc] at h h' ⊢
    exact .havocIdem (fun δ => by rw [← Assn.substS_wk, RTm.fam_substS]; exact hd _) h h'
  | havocAbsorb he hd _ _ ih ih' =>
    domain Δ σ U hg
    have h := ih σ U hg
    have h' := ih' σ U hg
    simp only [restrict, subst_havoc] at h h' ⊢
    exact .havocAbsorb (he.substS σ) (fun δ => by rw [← Assn.substS_wk, RTm.fam_substS]; exact hd _) h h'
  | inhaleInhale _ _ ih ih' =>
    domain Δ σ U hg
    have h := ih σ U hg
    have h' := ih' σ U hg
    simp only [restrict, RTm.subst, subst_ren_swap, Assn.substS_ren_wk_lift] at h h' ⊢
    exact .inhaleInhale h h'
  | newCommOp _ _ ih ih' =>
    domain Δ σ U hg
    have h := ih σ U hg
    have h' := ih' σ U hg
    simp only [restrict, RTm.subst, subst_ren_swap, Tm.subst_wk] at h h' ⊢
    exact .newCommOp h h'
  | newCommInhale _ _ ih ih' =>
    domain Δ σ U hg
    have h := ih σ U hg
    have h' := ih' σ U hg
    simp only [restrict, RTm.subst, subst_ren_swap, Assn.substS_ren_wk_lift] at h h' ⊢
    exact .newCommInhale h h'
  | newCommExhale _ _ ih ih' =>
    domain Δ σ U hg
    have h := ih σ U hg
    have h' := ih' σ U hg
    simp only [restrict, RTm.subst, subst_ren_swap, Assn.substS_ren_wk_lift] at h h' ⊢
    exact .newCommExhale h h'
  | newCommObserve _ _ ih ih' =>
    domain Δ σ U hg
    have h := ih σ U hg
    have h' := ih' σ U hg
    simp only [restrict, RTm.subst, subst_ren_swap, Assn.substS_ren_wk_lift] at h h' ⊢
    exact .newCommObserve h h'
  | newCommNew _ _ ih ih' =>
    domain Δ σ U hg
    have h := ih σ U hg
    have h' := ih' σ U hg
    simp only [restrict, RTm.subst, subst_ren_swap] at h h' ⊢
    exact .newCommNew h h'
  | fst _ ih
  | snd _ ih
  | forgetLab _ ih
  | forgetReg _ ih
  | reflReg _ ih
  | symmReg _ ih
  | reflLab _ ih
  | symmLab _ ih
  | congFst _ ih
  | congSnd _ ih =>
    domain Δ σ U hg
    specialize ih σ U hg
    simp only [restrict, RTm.subst] at *
    rule_by_tag SSA.Ref.Der <;> assumption
  | pair _ _ ih ih'
  | fix _ _ ih ih'
  | sletLab _ _ ih ih'
  | sletReg _ _ ih ih'
  | transReg _ _ ih ih'
  | transLab _ _ ih ih'
  | congPair _ _ ih ih'
  | congFix _ _ ih ih'
  | congSletLab _ _ ih ih'
  | congSletReg _ _ ih ih'
  | andBeta1 _ _ ih ih'
  | andBeta2 _ _ ih ih'
  | andEta _ _ ih ih'
  | topEta _ _ ih ih' =>
    domain Δ σ U hg
    specialize ih σ U hg
    specialize ih' σ U hg
    simp only [restrict, RTm.subst] at *
    rule_by_tag SSA.Ref.Der <;> assumption

end SSA.BasePreservation.AddressTest.Proofs
