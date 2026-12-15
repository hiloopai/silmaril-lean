module

public import Silmaril.SSA.Krishnaswami.EEC.Dual.Thms
public import Silmaril.SSA.Krishnaswami.EEC.Derived.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/EEC/DualSubst.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section


namespace SSA

namespace EEC

variable {S : Sig}

/-- Unfold a renaming and the translation on a term former, and push the renaming through the
substitutions for the stoup that the clauses of the translation introduce. -/
local macro "dual_ren_simp" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [Val.ren, Cmp.ren, Val.dv_var, Val.dv_unit, Val.dv_pair, Val.dv_pop,
    Val.dv_inl, Val.dv_inr, Val.dv_llam, Val.dv_let, Val.dv_letpair, Val.dv_case, Val.dv_abort,
    Cmp.dc_let, Cmp.dc_letpair, Cmp.dc_case, Cmp.dc_abort, Cmp.dc_stoup, Cmp.dc_lapp,
    Cmp.dc_slet, Cmp.dc_star, Cmp.dc_letstar, Cmp.dc_tens, Cmp.dc_lettens, Cmp.dc_lam,
    Cmp.dc_app, Cmp.dc_pair, Cmp.dc_fst, Cmp.dc_snd, Cmp.dc_top, Cmp.dc_inl, Cmp.dc_inr,
    Cmp.dc_match, Cmp.dc_absurd, Cmp.dc_opd, Cmp.dc_opl, Cmp.dc_iter, Cmp.dc_fix,
    Ren.dv_lift, Ren.dv_apply, Cmp.ssubst_ren, Val.popAt_ren, Cmp.opdAt_ren, Cmp.oplAt_ren,
    Cmp.iterAt_ren, Cmp.fixAt_ren, $ts,*])

mutual
theorem Val.proof_dv_ren : ∀ {Γ Γ' : Ctx S} {A : VTy S.Base} (ρ : Ren Γ Γ') (v : Val S Γ A),
    (v.ren ρ).dv = v.dv.ren ρ.dv
  | _, _, _, ρ, .var x => by
    dual_ren_simp [Ren.dv_apply]
  | _, _, _, ρ, .unit => by
    dual_ren_simp [Ren.dv_apply]
  | _, _, _, ρ, .pair v w => by
    dual_ren_simp [Val.proof_dv_ren ρ v, Val.proof_dv_ren ρ w]
  | _, _, _, ρ, .pop p v => by
    dual_ren_simp [Val.proof_dv_ren ρ v]
  | _, _, _, ρ, .inl v => by
    dual_ren_simp [Val.proof_dv_ren ρ v]
  | _, _, _, ρ, .inr v => by
    dual_ren_simp [Val.proof_dv_ren ρ v]
  | _, _, _, ρ, .llam t => by
    dual_ren_simp [Cmp.proof_dc_ren ρ t]
  | _, _, _, ρ, .let_ v w => by
    dual_ren_simp [Val.proof_dv_ren ρ v, Val.proof_dv_ren ρ.lift w]
  | _, _, _, ρ, .letpair v w => by
    dual_ren_simp [Val.proof_dv_ren ρ v, Val.proof_dv_ren ρ.lift.lift w]
  | _, _, _, ρ, .case v w₁ w₂ => by
    dual_ren_simp [Val.proof_dv_ren ρ v, Val.proof_dv_ren ρ.lift w₁, Val.proof_dv_ren ρ.lift w₂]
  | _, _, _, ρ, .abort v => by
    dual_ren_simp [Val.proof_dv_ren ρ v]
theorem Cmp.proof_dc_ren : ∀ {Γ Γ' : Ctx S} {Δ : Stoup S} {P : CTy S.Base} (ρ : Ren Γ Γ')
    (t : Cmp S Γ Δ P), (t.ren ρ).dc = t.dc.ren ρ.dv
  | _, _, _, _, ρ, .let_ v t => by
    dual_ren_simp [Val.proof_dv_ren ρ v, Cmp.proof_dc_ren ρ.lift t]
  | _, _, _, _, ρ, .letpair v t => by
    dual_ren_simp [Val.proof_dv_ren ρ v, Cmp.proof_dc_ren ρ.lift.lift t]
  | _, _, _, _, ρ, .case v t₁ t₂ => by
    dual_ren_simp [Val.proof_dv_ren ρ v, Cmp.proof_dc_ren ρ.lift t₁, Cmp.proof_dc_ren ρ.lift t₂]
  | _, _, _, _, ρ, .abort v => by
    dual_ren_simp [Val.proof_dv_ren ρ v]
  | _, _, _, _, ρ, .stoup => by
    dual_ren_simp [Ren.dv_apply]
  | _, _, _, _, ρ, .lapp v t => by
    dual_ren_simp [Val.proof_dv_ren ρ v, Cmp.proof_dc_ren ρ t]
  | _, _, _, _, ρ, .slet t u => by
    dual_ren_simp [Cmp.proof_dc_ren ρ t, Cmp.proof_dc_ren ρ u]
  | _, _, _, _, ρ, .star => by
    dual_ren_simp [Ren.dv_apply]
  | _, _, _, _, ρ, .letstar t u => by
    dual_ren_simp [Cmp.proof_dc_ren ρ t, Cmp.proof_dc_ren ρ u]
  | _, _, _, _, ρ, .tens v t => by
    dual_ren_simp [Val.proof_dv_ren ρ v, Cmp.proof_dc_ren ρ t]
  | _, _, _, _, ρ, .lettens t u => by
    dual_ren_simp [Cmp.proof_dc_ren ρ t, Cmp.proof_dc_ren ρ.lift u]
  | _, _, _, _, ρ, .lam t => by
    dual_ren_simp [Cmp.proof_dc_ren ρ.lift t]
  | _, _, _, _, ρ, .app t v => by
    dual_ren_simp [Cmp.proof_dc_ren ρ t, Val.proof_dv_ren ρ v]
  | _, _, _, _, ρ, .pair t u => by
    dual_ren_simp [Cmp.proof_dc_ren ρ t, Cmp.proof_dc_ren ρ u]
  | _, _, _, _, ρ, .fst t => by
    dual_ren_simp [Cmp.proof_dc_ren ρ t]
  | _, _, _, _, ρ, .snd t => by
    dual_ren_simp [Cmp.proof_dc_ren ρ t]
  | _, _, _, _, ρ, .top => by
    dual_ren_simp [Ren.dv_apply]
  | _, _, _, _, ρ, .inl t => by
    dual_ren_simp [Cmp.proof_dc_ren ρ t]
  | _, _, _, _, ρ, .inr t => by
    dual_ren_simp [Cmp.proof_dc_ren ρ t]
  | _, _, _, _, ρ, .match_ t u₁ u₂ => by
    dual_ren_simp [Cmp.proof_dc_ren ρ t, Cmp.proof_dc_ren ρ u₁, Cmp.proof_dc_ren ρ u₂]
  | _, _, _, _, ρ, .absurd t => by
    dual_ren_simp [Cmp.proof_dc_ren ρ t]
  | _, _, _, _, ρ, .opd f v => by
    dual_ren_simp [Val.proof_dv_ren ρ v]
  | _, _, _, _, ρ, .opl f v t => by
    dual_ren_simp [Val.proof_dv_ren ρ v, Cmp.proof_dc_ren ρ t]
  | _, _, _, _, ρ, .iter s t => by
    dual_ren_simp [Cmp.proof_dc_ren ρ s, Cmp.proof_dc_ren ρ t]
  | _, _, _, _, ρ, .fix s t => by
    dual_ren_simp [Cmp.proof_dc_ren ρ s, Cmp.proof_dc_ren ρ t]
end

theorem Cmp.proof_dc_wk {Γ : Ctx S} {Δ : Stoup S} {P : CTy S.Base} {B : VTy S.Base}
    (t : Cmp S Γ Δ P) : (t.wk (B := B)).dc = t.dc.wk := by
  rw [Cmp.proof_dc_ren, Ren.dv_wk]

theorem Cmp.proof_dc_wk₂ {Γ : Ctx S} {Δ : Stoup S} {P : CTy S.Base} {B C : VTy S.Base}
    (t : Cmp S Γ Δ P) :
    (t.ren ((Ren.wk (A := B)).comp (Ren.wk (A := C)))).dc = t.dc.ren (Ren.wk.comp Ren.wk) := by
  rw [Cmp.proof_dc_ren, Ren.dv_comp, Ren.dv_wk, Ren.dv_wk]

@[local simp] theorem Subst.proof_dv_lift {Γ Γ' : Ctx S} {A : VTy S.Base} (σ : Subst Γ Γ') :
    (σ.lift (A := A)).dv = σ.dv.lift :=
  Subst.ext_dv (Γ := A :: Γ) fun _ x => by
    rw [Subst.dv_apply]
    cases x with
    | z => rfl
    | s x =>
      show ((σ x).ren Ren.wk).dv = (σ.dv x.dv).ren Ren.wk
      rw [Val.proof_dv_ren, Ren.dv_wk, Subst.dv_apply]

/-- Unfold a substitution and the translation on a term former, and push the substitution
through the substitutions for the stoup that the clauses of the translation introduce. -/
local macro "dual_subst_simp" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [Val.subst, Cmp.subst, Val.dv_var, Val.dv_unit, Val.dv_pair, Val.dv_pop,
    Val.dv_inl, Val.dv_inr, Val.dv_llam, Val.dv_let, Val.dv_letpair, Val.dv_case, Val.dv_abort,
    Cmp.dc_let, Cmp.dc_letpair, Cmp.dc_case, Cmp.dc_abort, Cmp.dc_stoup, Cmp.dc_lapp,
    Cmp.dc_slet, Cmp.dc_star, Cmp.dc_letstar, Cmp.dc_tens, Cmp.dc_lettens, Cmp.dc_lam,
    Cmp.dc_app, Cmp.dc_pair, Cmp.dc_fst, Cmp.dc_snd, Cmp.dc_top, Cmp.dc_inl, Cmp.dc_inr,
    Cmp.dc_match, Cmp.dc_absurd, Cmp.dc_opd, Cmp.dc_opl, Cmp.dc_iter, Cmp.dc_fix,
    Subst.proof_dv_lift, Subst.dv_apply, Cmp.ssubst_subst, Val.popAt_subst, Cmp.opdAt_subst,
    Cmp.oplAt_subst, Cmp.iterAt_subst, Cmp.fixAt_subst, $ts,*])

mutual
theorem Val.proof_dv_subst : ∀ {Γ Γ' : Ctx S} {A : VTy S.Base} (σ : Subst Γ Γ') (v : Val S Γ A),
    (v.subst σ).dv = v.dv.subst σ.dv
  | _, _, _, σ, .var x => by
    dual_subst_simp [Subst.dv_apply]
  | _, _, _, σ, .unit => by
    dual_subst_simp [Subst.dv_apply]
  | _, _, _, σ, .pair v w => by
    dual_subst_simp [Val.proof_dv_subst σ v, Val.proof_dv_subst σ w]
  | _, _, _, σ, .pop p v => by
    dual_subst_simp [Val.proof_dv_subst σ v]
  | _, _, _, σ, .inl v => by
    dual_subst_simp [Val.proof_dv_subst σ v]
  | _, _, _, σ, .inr v => by
    dual_subst_simp [Val.proof_dv_subst σ v]
  | _, _, _, σ, .llam t => by
    dual_subst_simp [Cmp.proof_dc_subst σ t]
  | _, _, _, σ, .let_ v w => by
    dual_subst_simp [Val.proof_dv_subst σ v, Val.proof_dv_subst σ.lift w]
  | _, _, _, σ, .letpair v w => by
    dual_subst_simp [Val.proof_dv_subst σ v, Val.proof_dv_subst σ.lift.lift w]
  | _, _, _, σ, .case v w₁ w₂ => by
    dual_subst_simp [Val.proof_dv_subst σ v, Val.proof_dv_subst σ.lift w₁, Val.proof_dv_subst σ.lift w₂]
  | _, _, _, σ, .abort v => by
    dual_subst_simp [Val.proof_dv_subst σ v]
theorem Cmp.proof_dc_subst : ∀ {Γ Γ' : Ctx S} {Δ : Stoup S} {P : CTy S.Base} (σ : Subst Γ Γ')
    (t : Cmp S Γ Δ P), (t.subst σ).dc = t.dc.subst σ.dv
  | _, _, _, _, σ, .let_ v t => by
    dual_subst_simp [Val.proof_dv_subst σ v, Cmp.proof_dc_subst σ.lift t]
  | _, _, _, _, σ, .letpair v t => by
    dual_subst_simp [Val.proof_dv_subst σ v, Cmp.proof_dc_subst σ.lift.lift t]
  | _, _, _, _, σ, .case v t₁ t₂ => by
    dual_subst_simp [Val.proof_dv_subst σ v, Cmp.proof_dc_subst σ.lift t₁, Cmp.proof_dc_subst σ.lift t₂]
  | _, _, _, _, σ, .abort v => by
    dual_subst_simp [Val.proof_dv_subst σ v]
  | _, _, _, _, σ, .stoup => by
    dual_subst_simp [Subst.dv_apply]
  | _, _, _, _, σ, .lapp v t => by
    dual_subst_simp [Val.proof_dv_subst σ v, Cmp.proof_dc_subst σ t]
  | _, _, _, _, σ, .slet t u => by
    dual_subst_simp [Cmp.proof_dc_subst σ t, Cmp.proof_dc_subst σ u]
  | _, _, _, _, σ, .star => by
    dual_subst_simp [Subst.dv_apply]
  | _, _, _, _, σ, .letstar t u => by
    dual_subst_simp [Cmp.proof_dc_subst σ t, Cmp.proof_dc_subst σ u]
  | _, _, _, _, σ, .tens v t => by
    dual_subst_simp [Val.proof_dv_subst σ v, Cmp.proof_dc_subst σ t]
  | _, _, _, _, σ, .lettens t u => by
    dual_subst_simp [Cmp.proof_dc_subst σ t, Cmp.proof_dc_subst σ.lift u]
  | _, _, _, _, σ, .lam t => by
    dual_subst_simp [Cmp.proof_dc_subst σ.lift t]
  | _, _, _, _, σ, .app t v => by
    dual_subst_simp [Cmp.proof_dc_subst σ t, Val.proof_dv_subst σ v]
  | _, _, _, _, σ, .pair t u => by
    dual_subst_simp [Cmp.proof_dc_subst σ t, Cmp.proof_dc_subst σ u]
  | _, _, _, _, σ, .fst t => by
    dual_subst_simp [Cmp.proof_dc_subst σ t]
  | _, _, _, _, σ, .snd t => by
    dual_subst_simp [Cmp.proof_dc_subst σ t]
  | _, _, _, _, σ, .top => by
    dual_subst_simp [Subst.dv_apply]
  | _, _, _, _, σ, .inl t => by
    dual_subst_simp [Cmp.proof_dc_subst σ t]
  | _, _, _, _, σ, .inr t => by
    dual_subst_simp [Cmp.proof_dc_subst σ t]
  | _, _, _, _, σ, .match_ t u₁ u₂ => by
    dual_subst_simp [Cmp.proof_dc_subst σ t, Cmp.proof_dc_subst σ u₁, Cmp.proof_dc_subst σ u₂]
  | _, _, _, _, σ, .absurd t => by
    dual_subst_simp [Cmp.proof_dc_subst σ t]
  | _, _, _, _, σ, .opd f v => by
    dual_subst_simp [Val.proof_dv_subst σ v]
  | _, _, _, _, σ, .opl f v t => by
    dual_subst_simp [Val.proof_dv_subst σ v, Cmp.proof_dc_subst σ t]
  | _, _, _, _, σ, .iter s t => by
    dual_subst_simp [Cmp.proof_dc_subst σ s, Cmp.proof_dc_subst σ t]
  | _, _, _, _, σ, .fix s t => by
    dual_subst_simp [Cmp.proof_dc_subst σ s, Cmp.proof_dc_subst σ t]
end

@[local simp] theorem Subst.proof_dv_ofRen {Γ Γ' : Ctx S} (ρ : Ren Γ Γ') :
    (Subst.ofRen ρ).dv = Subst.ofRen ρ.dv :=
  Subst.ext_dv fun _ x => by
    rw [Subst.dv_apply]
    show Val.var (ρ x).dv = .var (ρ.dv x.dv)
    rw [Ren.dv_apply]

@[local simp] theorem Subst.proof_dv_comp {Γ Γ' Γ'' : Ctx S} (σ : Subst Γ Γ') (τ : Subst Γ' Γ'') :
    (σ.comp τ).dv = σ.dv.comp τ.dv :=
  Subst.ext_dv fun _ x => by
    rw [Subst.dv_apply]
    show ((σ x).subst τ).dv = (σ.dv x.dv).subst τ.dv
    rw [Val.proof_dv_subst, Subst.dv_apply]

@[local simp] theorem Ren.proof_dv_thenSubst {Γ Γ' Γ'' : Ctx S} (ρ : Ren Γ Γ') (σ : Subst Γ' Γ'') :
    (ρ.thenSubst σ).dv = ρ.dv.thenSubst σ.dv :=
  Subst.ext_dv fun _ x => by
    rw [Subst.dv_apply]
    show (σ (ρ x)).dv = σ.dv (ρ.dv x.dv)
    rw [Ren.dv_apply, Subst.dv_apply]

@[local simp] theorem Subst.proof_dv_thenRen {Γ Γ' Γ'' : Ctx S} (σ : Subst Γ Γ') (ρ : Ren Γ' Γ'') :
    (σ.thenRen ρ).dv = σ.dv.thenRen ρ.dv :=
  Subst.ext_dv fun _ x => by
    rw [Subst.dv_apply]
    show ((σ x).ren ρ).dv = (σ.dv x.dv).ren ρ.dv
    rw [Val.proof_dv_ren, Subst.dv_apply]

theorem CEq.proof_dc_ssubst (U : Side S) : ∀ {Γ : Ctx S} {Δ : Stoup S} {P Q : CTy S.Base}
    (u : Cmp S Γ (some P) Q) (t : Cmp S Γ Δ P), CEq U (u.ssubst t).dc (t.dc.ssubst u.dc)
  -- value eliminations: 7.2(b)
  | _, _, _, _, .let_ v u, t => by
    simp only [Cmp.ssubst, Cmp.dc_let]
    exact (CEq.let_congr (.refl _)
      ((CEq.proof_dc_ssubst U u t.wk).trans (.of_eq (by rw [Cmp.proof_dc_wk])))).trans
      (CEq.ssubst_let _ _ _).symm
  | _, _, _, _, .letpair v u, t => by
    simp only [Cmp.ssubst, Cmp.dc_letpair]
    exact (CEq.letpair_congr (.refl _)
      ((CEq.proof_dc_ssubst U u (t.ren (Ren.wk.comp Ren.wk))).trans
        (.of_eq (by rw [Cmp.proof_dc_wk₂])))).trans
      (CEq.ssubst_letpair _ _ _).symm
  | _, _, _, _, .case v u u', t => by
    simp only [Cmp.ssubst, Cmp.dc_case]
    exact (CEq.case_congr (.refl _)
      ((CEq.proof_dc_ssubst U u t.wk).trans (.of_eq (by rw [Cmp.proof_dc_wk])))
      ((CEq.proof_dc_ssubst U u' t.wk).trans (.of_eq (by rw [Cmp.proof_dc_wk])))).trans
      (CEq.ssubst_case _ _ _ _).symm
  | _, _, _, _, .abort v, t => by
    simp only [Cmp.ssubst, Cmp.dc_abort]
    exact (CEq.ssubst_abort _ _).symm
  -- the stoup variable
  | _, _, _, _, .stoup, t => by
    simp only [Cmp.ssubst, Cmp.dc_stoup, Cmp.ssubst_stoup]
    exact .refl _
  -- head position
  | _, _, _, _, .lapp v u, t => by
    simp only [Cmp.ssubst, Cmp.dc_lapp]
    exact (CEq.ssubst_left (CEq.proof_dc_ssubst U u t) _).trans (.of_eq (Cmp.ssubst_ssubst _ _ _))
  -- the stoup let: by its β-rule
  | _, _, _, _, .slet u u', t => by
    simp only [Cmp.ssubst, Cmp.dc_slet]
    exact (CEq.slet_congr (.refl _) (CEq.proof_dc_ssubst U u t)).trans
      ((CEq.slet_beta _ _).trans ((CEq.of_eq (Cmp.ssubst_ssubst _ _ _)).trans
        (CEq.ssubst_right _ (CEq.slet_beta _ _).symm)))
  -- head position
  | _, _, _, _, .letstar u u', t => by
    simp only [Cmp.ssubst, Cmp.dc_letstar]
    exact (CEq.ssubst_left (CEq.proof_dc_ssubst U u t) _).trans (.of_eq (Cmp.ssubst_ssubst _ _ _))
  | _, _, _, _, .tens v u, t => by
    simp only [Cmp.ssubst, Cmp.dc_tens]
    exact (CEq.ssubst_left (CEq.proof_dc_ssubst U u t) _).trans (.of_eq (Cmp.ssubst_ssubst _ _ _))
  | _, _, _, _, .lettens u u', t => by
    simp only [Cmp.ssubst, Cmp.dc_lettens]
    exact (CEq.ssubst_left (CEq.proof_dc_ssubst U u t) _).trans (.of_eq (Cmp.ssubst_ssubst _ _ _))
  -- introduction: 7.2(b)
  | _, _, _, _, .lam u, t => by
    simp only [Cmp.ssubst, Cmp.dc_lam]
    exact (CEq.lettens_congr (.refl _)
      ((CEq.proof_dc_ssubst U u t.wk).trans (.of_eq (by rw [Cmp.proof_dc_wk])))).trans
      (CEq.ssubst_lettens _ _ _).symm
  -- head position
  | _, _, _, _, .app u v, t => by
    simp only [Cmp.ssubst, Cmp.dc_app]
    exact (CEq.ssubst_left (CEq.proof_dc_ssubst U u t) _).trans (.of_eq (Cmp.ssubst_ssubst _ _ _))
  -- introduction: 7.2(b)
  | _, _, _, _, .pair u u', t => by
    simp only [Cmp.ssubst, Cmp.dc_pair]
    exact (CEq.match_congr (.refl _) (CEq.proof_dc_ssubst U u t) (CEq.proof_dc_ssubst U u' t)).trans
      (CEq.ssubst_match _ _ _ _).symm
  -- head position
  | _, _, _, _, .fst u, t => by
    simp only [Cmp.ssubst, Cmp.dc_fst]
    exact (CEq.ssubst_left (CEq.proof_dc_ssubst U u t) _).trans (.of_eq (Cmp.ssubst_ssubst _ _ _))
  | _, _, _, _, .snd u, t => by
    simp only [Cmp.ssubst, Cmp.dc_snd]
    exact (CEq.ssubst_left (CEq.proof_dc_ssubst U u t) _).trans (.of_eq (Cmp.ssubst_ssubst _ _ _))
  -- introduction: 7.2(b)
  | _, _, _, _, .top, t => by
    simp only [Cmp.ssubst, Cmp.dc_top]
    exact (CEq.ssubst_absurd _ _).symm
  -- head position
  | _, _, _, _, .inl u, t => by
    simp only [Cmp.ssubst, Cmp.dc_inl]
    exact (CEq.ssubst_left (CEq.proof_dc_ssubst U u t) _).trans (.of_eq (Cmp.ssubst_ssubst _ _ _))
  | _, _, _, _, .inr u, t => by
    simp only [Cmp.ssubst, Cmp.dc_inr]
    exact (CEq.ssubst_left (CEq.proof_dc_ssubst U u t) _).trans (.of_eq (Cmp.ssubst_ssubst _ _ _))
  | _, _, _, _, .match_ u u₁ u₂, t => by
    simp only [Cmp.ssubst, Cmp.dc_match]
    exact (CEq.ssubst_left (CEq.proof_dc_ssubst U u t) _).trans (.of_eq (Cmp.ssubst_ssubst _ _ _))
  | _, _, _, _, .absurd u, t => by
    simp only [Cmp.ssubst, Cmp.dc_absurd]
    exact (CEq.ssubst_left (CEq.proof_dc_ssubst U u t) _).trans (.of_eq (Cmp.ssubst_ssubst _ _ _))
  | _, _, _, _, .opl f v u, t => by
    simp only [Cmp.ssubst, Cmp.dc_opl]
    exact (CEq.ssubst_left (CEq.proof_dc_ssubst U u t) _).trans (.of_eq (Cmp.ssubst_ssubst _ _ _))
  | _, _, _, _, .iter r b, t => by
    simp only [Cmp.ssubst, Cmp.dc_iter]
    exact (CEq.ssubst_left (CEq.proof_dc_ssubst U r t) _).trans (.of_eq (Cmp.ssubst_ssubst _ _ _))
  | _, _, _, _, .fix r b, t => by
    simp only [Cmp.ssubst, Cmp.dc_fix]
    exact (CEq.ssubst_left (CEq.proof_dc_ssubst U r t) _).trans (.of_eq (Cmp.ssubst_ssubst _ _ _))

end EEC

end SSA
