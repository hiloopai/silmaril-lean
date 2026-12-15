module

public import Silmaril.SSA.Krishnaswami.Lab.Eqv.Thms
public import Silmaril.SSA.Krishnaswami.Trans.EmbedSubst.Thms
public import Silmaril.SSA.Krishnaswami.EEC.Derived.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Trans/LabTheory.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

variable {S : Sig}

open EEC (ofTy ofCtx ofLTy ofCTy VEq CEq Side)

theorem Subst.proof_emb_wk₂ {Γ : Ctx S} {A B : S.Ty} :
    (Subst.wk₂ : Subst Γ (B :: A :: Γ)).emb = fun _ x => .var (.s (.s x)) := by
  funext C y
  refine (Subst.emb_succ (C := B) (Subst.wk (A := A)) y).trans ?_
  rw [Subst.emb_wk]
  rfl

@[local simp]
theorem Subst.proof_emb_pair {Γ : Ctx S} {A B : S.Ty} :
    (Subst.pair : Subst (.prod A B :: Γ) (B :: A :: Γ)).emb = EEC.Subst.pair := by
  show (Subst.wk₂.cons _).emb = _
  rw [Subst.emb_cons, Subst.proof_emb_wk₂]
  rfl

namespace Tm

theorem proof_isPure_toValAux {ε : Eff} {Γ : Ctx S} {A : S.Ty} (v : Tm S ε Γ A) (h : ε = .pure) :
    (v.toValAux h).isPure = true := by
  induction v with
  | var x => rfl
  | pop p v ih => simpa [toValAux, EEC.Val.isPure] using ih h
  | eop f a => cases h
  | let_ v w ihv ihw => simp [toValAux, EEC.Val.isPure, ihv h, ihw h]
  | unit => rfl
  | pair v w ihv ihw => simp [toValAux, EEC.Val.isPure, ihv h, ihw h]
  | letpair v w ihv ihw => simp [toValAux, EEC.Val.isPure, ihv h, ihw h]
  | inl v ih => simpa [toValAux, EEC.Val.isPure] using ih h
  | inr v ih => simpa [toValAux, EEC.Val.isPure] using ih h
  | case v w₁ w₂ ihv ih₁ ih₂ => simp [toValAux, EEC.Val.isPure, ihv h, ih₁ h, ih₂ h]
  | abort v ih => simpa [toValAux, EEC.Val.isPure] using ih h
  | iter a b => cases h

@[local simp]
theorem proof_isPure_toVal {Γ : Ctx S} {A : S.Ty} (v : Tm S .pure Γ A) : v.toVal.isPure = true :=
  proof_isPure_toValAux v rfl

end Tm

attribute [local simp] Tm.proof_isPure_toVal

theorem LTm.Pure.proof_isPure_toCmp {Γ : Ctx S} {L : S.LTy} {P : S.CTy} {u : LTm S Γ L P}
    (h : u.Pure) : u.toCmp.isPure = true := by
  induction h with
  | stoup => rfl
  | fst _ ih => simpa [EEC.Cmp.isPure] using ih
  | snd _ ih => simpa [EEC.Cmp.isPure] using ih
  | pair _ _ ih₁ ih₂ => simp [EEC.Cmp.isPure, ih₁, ih₂]
  | top => rfl
  | lam _ ih => simpa [EEC.Cmp.isPure] using ih
  | app v _ ih => simp [EEC.Cmp.isPure, ih]
  | let_ v _ ih => simp [EEC.Cmp.isPure, ih]
  | letpair v _ ih => simp [EEC.Cmp.isPure, ih]
  | case v _ _ ih₁ ih₂ => simp [EEC.Cmp.isPure, ih₁, ih₂]
  | abort v => simp [EEC.Cmp.isPure]
  | slet _ _ ih₁ ih₂ => simp [EEC.Cmp.isPure, ih₁, ih₂]

theorem VEqv.proof_toVEq (U : Side S) {Γ : Ctx S} {A : S.Ty} {v v' : Tm S .pure Γ A}
    (h : VEqv v v') : VEq U v.toVal v'.toVal := by
  induction h with
  | refl v => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | pop_congr p _ ih => exact .pop_congr p ih
  | let_congr _ _ ihv ihw => exact .let_congr ihv ihw
  | pair_congr _ _ ihv ihw => exact .pair_congr ihv ihw
  | letpair_congr _ _ ihv ihw => exact .letpair_congr ihv ihw
  | inl_congr _ ih => exact .inl_congr ih
  | inr_congr _ ih => exact .inr_congr ih
  | case_congr _ _ _ ihv ih₁ ih₂ => exact .case_congr ihv ih₁ ih₂
  | abort_congr _ ih => exact .abort_congr ih
  | let_beta v e =>
    simpa only [Tm.toVal_let, Tm.toVal_subst, Subst.emb_cons, Subst.emb_id] using
      VEq.let_beta (U := U) v.toVal e.toVal
  | pair_beta v w e =>
    simpa only [Tm.toVal_letpair, Tm.toVal_pair, Tm.toVal_subst, Subst.emb_cons, Subst.emb_id]
      using VEq.pair_beta (U := U) v.toVal w.toVal e.toVal
  | pair_eta v e =>
    simpa only [Tm.toVal_letpair, Tm.toVal_subst, Subst.emb_cons, Subst.emb_id, Subst.proof_emb_pair]
      using VEq.pair_eta (U := U) v.toVal e.toVal
  | case_beta_l v e e' =>
    simpa only [Tm.toVal_case, Tm.toVal_inl, Tm.toVal_subst, Subst.emb_cons, Subst.emb_id] using
      VEq.case_beta_l (U := U) v.toVal e.toVal e'.toVal
  | case_beta_r v e e' =>
    simpa only [Tm.toVal_case, Tm.toVal_inr, Tm.toVal_subst, Subst.emb_cons, Subst.emb_id] using
      VEq.case_beta_r (U := U) v.toVal e.toVal e'.toVal
  | case_eta v e =>
    simpa only [Tm.toVal_case, Tm.toVal_inl, Tm.toVal_inr, Tm.toVal_var, Var.emb_z,
      Tm.toVal_subst, Subst.emb_cons, Subst.emb_id, Subst.emb_wk] using
      VEq.case_eta (U := U) v.toVal e.toVal
  | zero_eta v e =>
    simpa only [Tm.toVal_abort, Tm.toVal_subst, Subst.emb_cons, Subst.emb_id] using
      VEq.zero_eta (U := U) v.toVal e.toVal
  | unit_eta v => exact .unit_eta _

theorem LEqv.proof_toCEq {U : Side S}
    (hU : ∀ {Γ : Ctx S} {M' M : S.LTy} (h : Lbl S Γ M' M), h.Pure →
      U.lab (M' := ofLTy M') (M := ofLTy M) h.toCmp)
    {Γ : Ctx S} {L : S.LTy} {P : S.CTy} {u u' : LTm S Γ L P} (h : LEqv u u') :
    CEq U u.toCmp u'.toCmp := by
  induction h with
  | refl u => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | fst_congr _ ih => exact .fst_congr ih
  | snd_congr _ ih => exact .snd_congr ih
  | pair_congr _ _ ih₁ ih₂ => exact .pair_congr ih₁ ih₂
  | lam_congr _ ih => exact .lam_congr ih
  | fix_congr _ _ ih₁ ih₂ => exact .fix_congr ih₁ ih₂
  | app_congr _ hv ih => exact .app_congr ih (hv.proof_toVEq U)
  | let_congr hv _ ih => exact .let_congr (hv.proof_toVEq U) ih
  | op_congr f hv _ ih => exact .opl_congr f (hv.proof_toVEq U) (.lam_congr ih)
  | letpair_congr hv _ ih => exact .letpair_congr (hv.proof_toVEq U) ih
  | case_congr hv _ _ ih₁ ih₂ => exact .case_congr (hv.proof_toVEq U) ih₁ ih₂
  | abort_congr hv => exact .abort_congr (hv.proof_toVEq U)
  | slet_congr _ _ ih₁ ih₂ => exact .slet_congr ih₁ ih₂
  | arr_beta r v =>
    simpa only [LTm.toCmp_app, LTm.toCmp_lam, LTm.toCmp_subst, Subst.emb_cons, Subst.emb_id]
      using CEq.arr_beta (U := U) r.toCmp v.toVal
  | arr_eta t =>
    simpa only [LTm.toCmp_app, LTm.toCmp_lam, LTm.toCmp_ren, Ren.emb_wk, Tm.toVal_var,
      Var.emb_z] using CEq.arr_eta (U := U) t.toCmp
  | fst_pair t s => exact .fst_pair _ _
  | snd_pair t s => exact .snd_pair _ _
  | pair_eta t => exact .with_eta _
  | top_eta t => exact .top_eta _
  | letpair_beta v w r =>
    simpa only [LTm.toCmp_letpair, Tm.toVal_pair, LTm.toCmp_subst, Subst.emb_cons,
      Subst.emb_id] using CEq.pair_beta (U := U) v.toVal w.toVal r.toCmp
  | letpair_eta v r =>
    simpa only [LTm.toCmp_letpair, LTm.toCmp_subst, Subst.emb_cons, Subst.emb_id,
      Subst.proof_emb_pair] using CEq.pair_eta (U := U) v.toVal r.toCmp
  | case_beta_l v r₁ r₂ =>
    simpa only [LTm.toCmp_case, Tm.toVal_inl, LTm.toCmp_subst, Subst.emb_cons, Subst.emb_id]
      using CEq.case_beta_l (U := U) v.toVal r₁.toCmp r₂.toCmp
  | case_beta_r v r₁ r₂ =>
    simpa only [LTm.toCmp_case, Tm.toVal_inr, LTm.toCmp_subst, Subst.emb_cons, Subst.emb_id]
      using CEq.case_beta_r (U := U) v.toVal r₁.toCmp r₂.toCmp
  | case_eta v r =>
    simpa only [LTm.toCmp_case, Tm.toVal_inl, Tm.toVal_inr, Tm.toVal_var, Var.emb_z,
      LTm.toCmp_subst, Subst.emb_cons, Subst.emb_id, Subst.emb_wk] using
      CEq.case_eta (U := U) v.toVal r.toCmp
  | zero_eta v r =>
    simpa only [LTm.toCmp_abort, LTm.toCmp_subst, Subst.emb_cons, Subst.emb_id] using
      CEq.zero_eta (U := U) v.toVal r.toCmp
  | let_beta v r =>
    simpa only [LTm.toCmp_let, LTm.toCmp_subst, Subst.emb_cons, Subst.emb_id] using
      CEq.let_beta (U := U) v.toVal r.toCmp
  | slet_beta t u =>
    simpa only [LTm.toCmp_slet, LTm.toCmp_ssubst] using CEq.slet_beta (U := U) t.toCmp u.toCmp
  | fix_beta s t =>
    simpa only [LTm.toCmp_fix, LTm.toCmp_pair, LTm.toCmp_ssubst] using
      CEq.fix_beta (U := U) (L := ofLTy _) (M := ofLTy _) s.toCmp t.toCmp
  | fix_nat s u t =>
    simpa only [LTm.toCmp_fix, LTm.toCmp_pair, LTm.toCmp_fst, LTm.toCmp_snd, LTm.toCmp_stoup,
      LTm.toCmp_ssubst] using
      CEq.fix_nat (U := U) (L := ofLTy _) (L' := ofLTy _) (M := ofLTy _) s.toCmp u.toCmp t.toCmp
  | fix_diag s t =>
    simpa only [LTm.toCmp_fix, LTm.toCmp_pair, LTm.toCmp_snd, LTm.toCmp_stoup,
      LTm.toCmp_ssubst] using
      CEq.fix_diag (U := U) (L := ofLTy _) (M := ofLTy _) s.toCmp t.toCmp
  | fix_unif s h t t' hp _ ih =>
    simp only [LTm.toCmp_pair, LTm.toCmp_fst, LTm.toCmp_snd, LTm.toCmp_stoup,
      LTm.toCmp_ssubst] at ih
    simpa only [LTm.toCmp_fix, LTm.toCmp_ssubst] using
      CEq.fix_unif (U := U) (L := ofLTy _) (M := ofLTy _) (M' := ofLTy _) s.toCmp h.toCmp
        t.toCmp t'.toCmp (hU h hp) ih

end SSA
