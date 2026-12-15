module

public import Silmaril.SSA.Krishnaswami.Trans.DSubst.Thms
public import Silmaril.SSA.Krishnaswami.Trans.CSubst.Thms
public import Silmaril.SSA.Krishnaswami.Trans.Dispatch.Thms
public import Silmaril.SSA.Krishnaswami.Iter.Derived.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Trans/DEqv.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

variable {S : Sig}

open Tm

namespace Eqv

theorem proof_D_ssubst {Γ : Ctx S} {L M : S.LTy} {P : S.CTy} (u : LTm S Γ M P) (t : Lbl S Γ L M) :
    Eqv (LTm.D (u.ssubst t)) (LTm.sletD P (LTm.D u) (LTm.D t)) := by
  induction u generalizing L with
  | stoup =>
    simp only [LTm.ssubst, LTm.D, LTm.sletD]
    exact (let_var_z _).symm
  | fst s ih =>
    have h := (ih t).substTop (.inl (.var .z))
    simp only [LTm.sletD, substTop_let_wk₁] at h
    simpa only [LTm.ssubst, LTm.D, LTm.sletD] using h
  | snd s ih =>
    have h := (ih t).substTop (.inr (.var .z))
    simp only [LTm.sletD, substTop_let_wk₁] at h
    simpa only [LTm.ssubst, LTm.D, LTm.sletD] using h
  | @pair _ _ M₁ M₂ s₁ s₂ ih₁ ih₂ =>
    have h₁ := (ih₁ t).wk₁ (C := .sum M₁.erase M₂.erase)
    have h₂ := (ih₂ t).wk₁ (C := .sum M₁.erase M₂.erase)
    simp only [LTm.sletD, wk₁_let_wk₁] at h₁ h₂
    have h := Eqv.let_case (var .z) (LTm.D s₁).wk₁ (LTm.D s₂).wk₁ (LTm.D t).wk₁
    simp only [wk₁_wk₁] at h
    simp only [LTm.ssubst, LTm.D, LTm.sletD]
    exact (Eqv.case_congr (.refl _) h₁ h₂).trans h.symm
  | top =>
    simp only [LTm.ssubst, LTm.D, LTm.sletD]
    exact (let_abort _ _).symm
  | lam r ih =>
    have h := ih t.wk
    simp only [LTm.sletD, LTm.D_wk_lbl] at h
    simpa only [LTm.ssubst, LTm.D, LTm.sletD] using h
  | @fix _ _ _ M' s₁ u ih₁ _ =>
    have h₁ := (ih₁ t).wk₁ (C := M'.erase)
    simp only [LTm.sletD, wk₁_let_wk₁] at h₁
    have h := Eqv.let_assoc (iter (var .z) (LTm.D u).wk₁) (LTm.D s₁).wk₁ (LTm.D t).wk₁
    simp only [wk₁_wk₁] at h
    simp only [LTm.ssubst, LTm.D, LTm.sletD]
    exact (Eqv.let_congr (.refl _) h₁).trans h.symm
  | app s v ih =>
    have h := (ih t).subst₁ v
    simp only [LTm.sletD, subst₁_let_wk₁] at h
    simpa only [LTm.ssubst, LTm.D, LTm.sletD] using h
  | let_ v r ih =>
    have h := ih t.wk
    simp only [LTm.sletD, LTm.D_wk_lbl] at h
    simp only [LTm.ssubst, LTm.D, LTm.sletD]
    exact (Eqv.let_congr (.refl _) h).trans (Eqv.let_assoc _ _ _).symm
  | op f v r ih =>
    have h := ih t.wk
    simp only [LTm.sletD, LTm.D_wk_lbl] at h
    simp only [LTm.ssubst, LTm.D, LTm.sletD]
    exact (Eqv.let_congr (.refl _) h).trans (Eqv.let_assoc _ _ _).symm
  | letpair v r ih =>
    have h := ih t.wk.wk
    simp only [LTm.sletD, LTm.D_wk_wk_lbl] at h
    simp only [LTm.ssubst, LTm.D, LTm.sletD]
    exact (Eqv.letpair_congr (.refl _) h).trans (Eqv.let_pair_assoc _ _ _).symm
  | case v r₁ r₂ ih₁ ih₂ =>
    have h₁ := ih₁ t.wk
    have h₂ := ih₂ t.wk
    simp only [LTm.sletD, LTm.D_wk_lbl] at h₁ h₂
    simp only [LTm.ssubst, LTm.D, LTm.sletD]
    exact (Eqv.case_congr (.refl _) h₁ h₂).trans (Eqv.let_case _ _ _ _).symm
  | abort v =>
    simp only [LTm.ssubst, LTm.D, LTm.sletD]
    exact (let_abort _ _).symm
  | @slet _ _ _ P s₁ u ih₁ _ =>
    cases P with
    | lab M' =>
      have h₁ := (ih₁ t).wk₁ (C := M'.erase)
      simp only [LTm.sletD, wk₁_let_wk₁] at h₁
      have h := Eqv.let_assoc (LTm.D u) (LTm.D s₁).wk₁ (LTm.D t).wk₁
      simp only [wk₁_wk₁] at h
      simp only [LTm.ssubst, LTm.D, LTm.sletD]
      exact (Eqv.let_congr (.refl _) h₁).trans h.symm
    | reg =>
      have h₁ := ih₁ t
      simp only [LTm.sletD] at h₁
      simp only [LTm.ssubst, LTm.D, LTm.sletD]
      exact (Eqv.let_congr (.refl _) h₁).trans (Eqv.let_assoc _ _ _).symm

theorem proof_D_ssubst_lbl {Γ : Ctx S} {L M M' : S.LTy} (s : Lbl S Γ M M') (t : Lbl S Γ L M) :
    Eqv (LTm.D (s.ssubst t)) (let_ (LTm.D s) (LTm.D t).wk₁) :=
  proof_D_ssubst s t

theorem proof_let_case_var_wk₁ {Γ : Ctx S} {A B C E : S.Ty} (a : Tm S .imp (E :: Γ) (.sum A B))
    (b : Tm S .imp (A :: Γ) C) (c : Tm S .imp (B :: Γ) C) :
    Eqv (let_ a (case (var .z) b.wk₁ c.wk₁).wk₁) (case a b.wk₁ c.wk₁) := by
  have h := Eqv.case_bind a (b.wk₁ (C := E)) (c.wk₁ (C := E))
  have e : (case (var .z) (b.wk₁ (C := .sum A B)) (c.wk₁ (C := .sum A B))).wk₁ (C := E)
      = case (var .z) (b.wk₁ (C := E)).wk₁ (c.wk₁ (C := E)).wk₁ := by
    simp only [Tm.ren, Ren.lift, wk₁_wk₁, wk₁_ren_wk_lift_lift]
  rw [e]
  exact h.symm

theorem proof_wk₁_let_iter_var {Γ : Ctx S} {A B C E : S.Ty} (b : Tm S .imp (A :: Γ) (.sum B A))
    (c : Tm S .imp (B :: Γ) C) :
    (let_ (iter (var .z) b.wk₁) c.wk₁).wk₁ (C := E)
      = let_ (iter (var .z) b.wk₁₂) c.wk₁₂ := by
  simp only [Tm.ren, Ren.lift, wk₁_ren_wk_lift_lift]

theorem proof_let_iter_var_beta {Γ : Ctx S} {A B C : S.Ty} (b : Tm S .imp (A :: Γ) (.sum B A))
    (c : Tm S .imp (B :: Γ) C) :
    Eqv (let_ (iter (var .z) b.wk₁) c.wk₁)
      (case b c.wk₁ (let_ (iter (var .z) b.wk₁) c.wk₁).wk₁) := by
  have h1 : Eqv (let_ (iter (var .z) b.wk₁) (c.wk₁ (C := A)))
      (let_ (case b (var .z) (iter (var .z) b.wk₁₂)) c.wk₁) :=
    .let_congr (iter_beta_var b) (.refl _)
  have h2 := Eqv.let_case b (var .z) (iter (var .z) (b.wk₁₂ (C := A) (D := A))) (c.wk₁ (C := A))
  have h3 : Eqv (let_ (var .z) (c.wk₁ (C := A)).wk₁) (c.wk₁ (C := A)) := let_var_z _
  rw [proof_wk₁_let_iter_var]
  refine h1.trans (h2.trans (.case_congr (.refl _) h3 ?_))
  rw [wk₁_wk₁]

theorem proof_subst₁_let_iter_var {Γ : Ctx S} {A B C : S.Ty} (b : Tm S .imp (A :: Γ) (.sum B A))
    (c : Tm S .imp (B :: Γ) C) (v : Tm S .pure Γ A) :
    (let_ (iter (var .z) b.wk₁) c.wk₁).subst₁ v = let_ (iter v.up b) c := by
  simp only [Tm.subst₁, Tm.subst, Subst.cons, wk₁_subst_cons_lift, Subst.lift_id, subst_id]

theorem proof_D_stoup {Γ : Ctx S} {L : S.LTy} : LTm.D (.stoup : Lbl S Γ L L) = var .z := Eq.refl _

theorem proof_D_fst_stoup {Γ : Ctx S} {M₁ M₂ : S.LTy} :
    LTm.D (.fst .stoup : Lbl S Γ (.prod M₁ M₂) M₁) = inl (var .z) := by
  simp only [LTm.D, Tm.subst, Subst.cons, Tm.up]

theorem proof_D_snd_stoup {Γ : Ctx S} {M₁ M₂ : S.LTy} :
    LTm.D (.snd .stoup : Lbl S Γ (.prod M₁ M₂) M₂) = inr (var .z) := by
  simp only [LTm.D, Tm.subst, Subst.cons, Tm.up]

theorem proof_D_ssubst_pair {Γ : Ctx S} {L M M₁ M₂ : S.LTy} (t : Lbl S Γ (.prod M₁ M₂) M)
    (p : Lbl S Γ L M₁) (q : Lbl S Γ L M₂) :
    Eqv (LTm.D (t.ssubst (.pair p q))) (case (LTm.D t) (LTm.D p).wk₁ (LTm.D q).wk₁) := by
  have h := proof_D_ssubst_lbl t (.pair p q)
  simp only [LTm.D] at h
  exact h.trans (proof_let_case_var_wk₁ _ _ _)

theorem proof_D_ssubst_fst_stoup {Γ : Ctx S} {L M M₂ : S.LTy} (u : Lbl S Γ L M) :
    Eqv (LTm.D (u.ssubst (.fst .stoup : Lbl S Γ (.prod L M₂) L))) (inl (LTm.D u)) := by
  have h := proof_D_ssubst_lbl u (.fst .stoup : Lbl S Γ (.prod L M₂) L)
  rw [proof_D_fst_stoup] at h
  simp only [Tm.ren, Ren.lift] at h
  exact h.trans (Eqv.inl_bind _).symm

theorem proof_D_ssubst_snd_stoup {Γ : Ctx S} {L M M₁ : S.LTy} (u : Lbl S Γ L M) :
    Eqv (LTm.D (u.ssubst (.snd .stoup : Lbl S Γ (.prod M₁ L) L))) (inr (LTm.D u)) := by
  have h := proof_D_ssubst_lbl u (.snd .stoup : Lbl S Γ (.prod M₁ L) L)
  rw [proof_D_snd_stoup] at h
  simp only [Tm.ren, Ren.lift] at h
  exact h.trans (Eqv.inr_bind _).symm

theorem proof_of_LEqv {Γ : Ctx S} {L : S.LTy} {P : S.CTy} {u u' : LTm S Γ L P} (h : LEqv u u') :
    Eqv (LTm.D u) (LTm.D u') := by
  induction h with
  | refl u => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | fst_congr _ ih => simp only [LTm.D]; exact ih.substTop _
  | snd_congr _ ih => simp only [LTm.D]; exact ih.substTop _
  | pair_congr _ _ ih₁ ih₂ =>
    simp only [LTm.D]; exact .case_congr (.refl _) ih₁.wk₁ ih₂.wk₁
  | lam_congr _ ih => simp only [LTm.D]; exact ih
  | fix_congr _ _ ih₁ ih₂ =>
    simp only [LTm.D]; exact .let_congr (.iter_congr (.refl _) ih₂.wk₁) ih₁.wk₁
  | app_congr _ hv ih => simp only [LTm.D]; exact subst₁_congr (of_VEqv hv) ih
  | let_congr hv _ ih => simp only [LTm.D]; exact .let_congr (of_VEqv hv) ih
  | op_congr f hv _ ih => simp only [LTm.D]; exact .let_congr (.eop_congr f (of_VEqv hv)) ih
  | letpair_congr hv _ ih => simp only [LTm.D]; exact .letpair_congr (of_VEqv hv) ih
  | case_congr hv _ _ ih₁ ih₂ => simp only [LTm.D]; exact .case_congr (of_VEqv hv) ih₁ ih₂
  | abort_congr hv => simp only [LTm.D]; exact .abort_congr (of_VEqv hv)
  | @slet_congr _ _ _ P _ _ _ _ _ _ ih₁ ih₂ =>
    cases P with
    | lab _ => simp only [LTm.D, LTm.sletD]; exact .let_congr ih₂ ih₁.wk₁
    | reg => simp only [LTm.D, LTm.sletD]; exact .let_congr ih₂ ih₁
  | arr_beta r v => simp only [LTm.D, LTm.D_subst₁]; exact .refl _
  | arr_eta t => simp only [LTm.D, LTm.D_wk_lbl, wk₁_subst₁_var]; exact .refl _
  | fst_pair t s =>
    simp only [LTm.D, Tm.substTop, Tm.subst, Subst.cons, Tm.up, wk₁_subst_wk_cons_lift]
    exact case_inl_var _ _
  | snd_pair t s =>
    simp only [LTm.D, Tm.substTop, Tm.subst, Subst.cons, Tm.up, wk₁_subst_wk_cons_lift]
    exact case_inr_var _ _
  | pair_eta t => simp only [LTm.D]; exact case_eta_var _
  | top_eta t => simp only [LTm.D]; exact zero_eta_var _
  | letpair_beta v w r =>
    simp only [LTm.D, Tm.up, LTm.D_subst₂]; exact pair_beta_pure v w _
  | letpair_eta v r =>
    simp only [LTm.D, LTm.D_subst_pair, LTm.D_subst₁]; exact letpair_eta_pure v _
  | case_beta_l v r₁ r₂ =>
    simp only [LTm.D, Tm.up, LTm.D_subst₁]; exact case_beta_l_pure v _ _
  | case_beta_r v r₁ r₂ =>
    simp only [LTm.D, Tm.up, LTm.D_subst₁]; exact case_beta_r_pure v _ _
  | case_eta v r =>
    simp only [LTm.D, LTm.D_substTop, LTm.D_subst₁]; exact case_eta_pure v _
  | zero_eta v r => simp only [LTm.D, LTm.D_subst₁]; exact zero_eta_pure v _
  | let_beta v r => simp only [LTm.D, LTm.D_subst₁]; exact .let_beta v _
  | slet_beta t u => simp only [LTm.D]; exact (proof_D_ssubst u t).symm
  | fix_beta s t =>
    refine .trans ?_ (proof_D_ssubst_pair t s (.fix s t)).symm
    simp only [LTm.D]
    exact proof_let_iter_var_beta _ _
  | @fix_nat Γ L₀ L L' M s u t =>
    -- the left side: 6.4, let-assoc and let-iter
    have l1 : Eqv ((LTm.D (u.ssubst s)).wk₁ (C := M.erase)) (let_ (LTm.D u).wk₁ (LTm.D s).wk₁₂) := by
      have h := (proof_D_ssubst_lbl u s).wk₁ (C := M.erase)
      rwa [wk₁_let_wk₁] at h
    have l2 := Eqv.let_assoc (iter (var .z) ((LTm.D t).wk₁ (C := M.erase)))
      ((LTm.D u).wk₁ (C := M.erase)) ((LTm.D s).wk₁ (C := M.erase))
    rw [wk₁_wk₁] at l2
    have l3 := Eqv.let_iter (var .z) ((LTm.D t).wk₁ (C := M.erase)) ((LTm.D u).wk₁ (C := M.erase))
    rw [wk₁_wk₁] at l3
    -- the right side: 6.4 twice and the binding rules
    have r1 := ((proof_D_ssubst_pair t (u.ssubst (.fst .stoup)) (.snd .stoup)).trans
      (Eqv.case_congr (.refl _) ((proof_D_ssubst_fst_stoup u).wk₁ (C := M.erase)) (.refl _))).wk₁
        (C := M.erase)
    simp only [proof_D_snd_stoup, Tm.ren, Ren.lift, wk₁_ren_wk_lift_lift] at r1
    simp only [LTm.D]
    exact (Eqv.let_congr (.refl _) l1).trans (l2.symm.trans ((Eqv.let_congr l3 (.refl _)).trans
      (Eqv.let_congr (.iter_congr (.refl _) r1.symm) (.refl _))))
  | @fix_diag Γ L₀ L M s t =>
    -- the left side: let-η and codiag
    have d1 : Eqv (LTm.D (.fix .stoup t)) (iter (var .z) (LTm.D t).wk₁) := by
      simp only [LTm.D, Tm.ren, Ren.lift]
      exact .let_eta _
    have d2 := d1.wk₁ (C := M.erase)
    simp only [Tm.ren, Ren.lift, wk₁_ren_wk_lift_lift] at d2
    have c := Eqv.codiag (var .z) ((LTm.D t).wk₁ (C := M.erase))
    rw [wk₁_wk₁] at c
    -- the right side: 6.4 and the binding rule for `case`
    have r1 := (proof_D_ssubst_pair t .stoup (.snd .stoup)).wk₁ (C := M.erase)
    simp only [proof_D_stoup, proof_D_snd_stoup, Tm.ren, Ren.lift] at r1
    have goal : Eqv
        (let_ (iter (var .z) (LTm.D (.fix .stoup t)).wk₁) ((LTm.D s).wk₁ (C := M.erase)))
        (let_ (iter (var .z) (LTm.D (t.ssubst (.pair .stoup (.snd .stoup)))).wk₁) (LTm.D s).wk₁) :=
      .let_congr ((Eqv.iter_congr (.refl _) d2).trans (c.trans (.iter_congr (.refl _) r1.symm)))
        (.refl _)
    simpa only [LTm.D] using goal
  | @fix_unif Γ L₀ L M M' s h t t' hpure _ ih =>
    obtain ⟨hp, hhp⟩ := hpure.D
    -- the premise of the uniformity rule of λ_iter
    have e1 := (proof_D_ssubst_pair t (.fst .stoup) (h.ssubst (.snd .stoup))).trans
      (Eqv.case_congr (.refl _) (.refl _) ((proof_D_ssubst_snd_stoup (M₁ := L) h).wk₁ (C := M.erase)))
    simp only [proof_D_fst_stoup, hhp, Tm.ren, Ren.lift] at e1
    have e2 := proof_D_ssubst_lbl h t'
    rw [hhp] at e2
    have prem : Eqv (case (LTm.D t) (inl (var .z)) (inr hp.up.wk₁)) ((LTm.D t').substTop hp) :=
      e1.symm.trans (ih.trans (e2.trans (let_pure_wk₁ hp _)))
    have u := unif_var hp (LTm.D t) (LTm.D t') prem
    -- the right side of fix-unif: 6.4, the binding rule for `iter` and let-assoc
    have e3 := proof_D_ssubst_lbl h (.fix s t')
    rw [hhp] at e3
    simp only [LTm.D] at e3
    rw [proof_wk₁_let_iter_var] at e3
    have e4 := let_iter_bind hp.up ((LTm.D t').wk₁ (C := M.erase)) ((LTm.D s).wk₁ (C := M.erase))
    simp only [wk₁_wk₁] at e4
    simp only [LTm.D]
    exact (Eqv.let_congr u (.refl _)).trans (e4.trans e3.symm)

end Eqv

namespace Eqv

theorem proof_D_Cren : {Γ Δ : Ctx S} → {A : S.Ty} → {L : S.LTy} → (a : Tm S .imp Γ A) →
    (ρ : Ren Γ Δ) → (r : Reg S (A :: Δ) L) →
    Eqv (LTm.D (a.Cren ρ r)) (let_ (a.ren ρ) (LTm.D r))
  | _, _, _, _, .var x, ρ, r => by
      simp only [Tm.Cren, Tm.ren, LTm.D_subst₁]
      exact (let_var _ _).symm
  | _, _, _, _, .pop p a, ρ, r => by
      have h := proof_D_Cren a ρ (.let_ (.pop p (.var .z)) r.wk₁)
      simp only [LTm.D, Tm.up, LTm.D_wk₁] at h
      simp only [Tm.Cren, Tm.ren]
      exact h.trans (let_pop_bind p _ _).symm
  | _, _, _, _, .eop f a, ρ, r => by
      have h := proof_D_Cren a ρ (.op f (.var .z) r.wk₁)
      simp only [LTm.D, Tm.up, LTm.D_wk₁] at h
      simp only [Tm.Cren, Tm.ren]
      exact h.trans (let_eop_bind f _ _).symm
  | _, _, _, _, .let_ a b, ρ, r => by
      have h1 := proof_D_Cren a ρ (Tm.Cren b ρ.lift r.wk₁)
      have h2 := proof_D_Cren b ρ.lift r.wk₁
      rw [LTm.D_wk₁] at h2
      simp only [Tm.Cren, Tm.ren]
      exact (h1.trans (.let_congr (.refl _) h2)).trans (Eqv.let_assoc _ _ _).symm
  | _, _, _, _, .unit, ρ, r => by
      simp only [Tm.Cren, Tm.ren, LTm.D_subst₁]
      exact (let_unit _).symm
  | _, _, _, _, .pair a b, ρ, r => by
      have h1 := proof_D_Cren a ρ (Tm.Cren b (ρ.comp Ren.wk)
        (.let_ (.pair (.var (.s .z)) (.var .z)) (r.ren (Ren.wk.comp Ren.wk).lift)))
      have h2 := proof_D_Cren b (ρ.comp Ren.wk)
        (.let_ (.pair (.var (.s .z)) (.var .z)) (r.ren (Ren.wk.comp Ren.wk).lift))
      rw [← Tm.ren_ren] at h2
      simp only [LTm.D, Tm.up, LTm.D_ren_reg] at h2
      simp only [Tm.Cren, Tm.ren]
      exact (h1.trans (.let_congr (.refl _) h2)).trans (let_pair_bind _ _ _).symm
  | _, Δ, _, _, .letpair (A := A) (B := B) a b, ρ, r => by
      have h1 := proof_D_Cren a ρ (.letpair (.var .z) (Tm.Cren b (ρ.comp Ren.wk).lift.lift
        (r.ren ((Ren.wk.comp Ren.wk).comp Ren.wk).lift)))
      have h2 := proof_D_Cren (Δ := B :: A :: .prod A B :: Δ) b (ρ.comp Ren.wk).lift.lift
        (r.ren ((Ren.wk.comp Ren.wk).comp Ren.wk).lift)
      have e : b.ren (ρ.comp (Ren.wk (A := .prod A B))).lift.lift
          = (b.ren ρ.lift.lift).ren Ren.wk.lift.lift := by
        simp only [Tm.ren_ren, ← Ren.lift_comp]
      rw [e, LTm.D_ren_reg] at h2
      simp only [LTm.D, Tm.up] at h1
      simp only [Tm.Cren, Tm.ren]
      exact (h1.trans (.let_congr (.refl _) (.letpair_congr (.refl _) h2))).trans
        (let_letpair_bind' _ _ _).symm
  | _, _, _, _, .inl a, ρ, r => by
      have h := proof_D_Cren a ρ (.let_ (.inl (.var .z)) r.wk₁)
      simp only [LTm.D, Tm.up, LTm.D_wk₁] at h
      simp only [Tm.Cren, Tm.ren]
      exact h.trans (let_inl_bind _ _).symm
  | _, _, _, _, .inr a, ρ, r => by
      have h := proof_D_Cren a ρ (.let_ (.inr (.var .z)) r.wk₁)
      simp only [LTm.D, Tm.up, LTm.D_wk₁] at h
      simp only [Tm.Cren, Tm.ren]
      exact h.trans (let_inr_bind _ _).symm
  | _, _, _, _, .case (A := A) (B := B) a b c, ρ, r => by
      let w : Ren _ (.sum A B :: _) := ρ.comp Ren.wk
      have h1 := proof_D_Cren a ρ (.slet (.lam r.wk₁)
        (.case (.var .z) (Tm.Cren b (ρ.comp Ren.wk).lift (.app .stoup (.var .z)))
          (Tm.Cren c (ρ.comp Ren.wk).lift (.app .stoup (.var .z)))))
      have h2 := proof_D_Cren b w.lift (.app .stoup (.var .z))
      have h3 := proof_D_Cren c w.lift (.app .stoup (.var .z))
      have eb : b.ren w.lift = (b.ren ρ.lift).wk₁ := by
        simp only [w, Tm.wk₁, Tm.ren_ren, ← Ren.lift_comp]
      have ec : c.ren w.lift = (c.ren ρ.lift).wk₁ := by
        simp only [w, Tm.wk₁, Tm.ren_ren, ← Ren.lift_comp]
      rw [eb] at h2
      rw [ec] at h3
      simp only [LTm.D, Tm.subst, Subst.cons, Tm.up] at h2 h3
      simp only [LTm.D, LTm.sletD, Tm.up, LTm.D_wk₁] at h1
      simp only [Tm.Cren, Tm.ren]
      exact (h1.trans (.let_congr (.refl _) (.let_congr
        (.case_congr (.refl _) (h2.trans (.let_eta _)) (h3.trans (.let_eta _))) (.refl _)))).trans
        (let_case_bind _ _ _ _).symm
  | _, _, _, L, .abort a, ρ, r => by
      have h := proof_D_Cren (L := L) a ρ (.abort (.var .z))
      simp only [LTm.D, Tm.up] at h
      simp only [Tm.Cren, Tm.ren]
      exact h.trans ((Eqv.abort_bind _).symm.trans (let_abort _ _).symm)
  | _, _, _, _, .iter (A := A) a b, ρ, r => by
      let w : Ren _ (A :: _) := ρ.comp Ren.wk
      have h1 := proof_D_Cren a ρ (.app (.fix (.lam r.wk₁)
        (.lam (Tm.Cren b (ρ.comp Ren.wk).lift
          (.case (.var .z) (.app (.fst .stoup) (.var .z)) (.app (.snd .stoup) (.var .z))))))
        (.var .z))
      have h2 := proof_D_Cren b w.lift
        (.case (.var .z) (.app (.fst .stoup) (.var .z)) (.app (.snd .stoup) (.var .z)))
      have eb : b.ren w.lift = (b.ren ρ.lift).wk₁ := by
        simp only [w, Tm.wk₁, Tm.ren_ren, ← Ren.lift_comp]
      rw [eb] at h2
      simp only [LTm.D, Tm.subst, Subst.cons, Tm.up] at h2
      simp only [LTm.D, LTm.D_wk₁, proof_subst₁_let_iter_var, Tm.up] at h1
      simp only [Tm.Cren, Tm.ren]
      exact (h1.trans (.let_congr (.refl _) (.let_congr
        (.iter_congr (.refl _) (h2.trans (let_case_eta _))) (.refl _)))).trans
        (let_iter_bind _ _ _).symm

theorem proof_D_C {Γ : Ctx S} {A : S.Ty} {L : S.LTy} (a : Tm S .imp Γ A) (r : Reg S (A :: Γ) L) :
    Eqv (LTm.D (a.C r)) (let_ a (LTm.D r)) := by
  have h := proof_D_Cren a (Ren.id Γ) r
  rwa [Tm.ren_id] at h

theorem proof_D_fst_wk_subst₁_var {Γ : Ctx S} {K L M : S.LTy} (t : Lbl S Γ K (.prod L M)) :
    (LTm.D (.fst (t.wk (B := L.erase)))).subst₁ (.var .z)
      = (LTm.D t).substTop (inl (var .z)) := by
  simp only [LTm.D, LTm.D_wk_lbl]
  rw [substTop_subst₁]
  simp only [Tm.subst, Subst.cons, Tm.up]
  exact (substTop_eq _ _).symm

theorem proof_D_snd_wk_subst₁_var {Γ : Ctx S} {K L M : S.LTy} (t : Lbl S Γ K (.prod L M)) :
    (LTm.D (.snd (t.wk (B := M.erase)))).subst₁ (.var .z)
      = (LTm.D t).substTop (inr (var .z)) := by
  simp only [LTm.D, LTm.D_wk_lbl]
  rw [substTop_subst₁]
  simp only [Tm.subst, Subst.cons, Tm.up]
  exact (substTop_eq _ _).symm

theorem proof_D_dispatch : {Γ : Ctx S} → {K : S.LTy} → (L : S.LTy) → (v : Tm S .pure Γ L.erase) →
    (t : Lbl S Γ K L) → Eqv (LTm.D (LTm.dispatch L v t)) ((LTm.D t).subst₁ v)
  | _, _, .arr _, v, t => by
      simp only [LTm.dispatch, LTm.D]
      exact .refl _
  | _, _, .prod L M, v, t => by
      have h₁ := proof_D_dispatch L (.var .z) (.fst t.wk)
      have h₂ := proof_D_dispatch M (.var .z) (.snd t.wk)
      rw [proof_D_fst_wk_subst₁_var] at h₁
      rw [proof_D_snd_wk_subst₁_var] at h₂
      simp only [LTm.dispatch, LTm.D]
      exact (Eqv.case_congr (.refl _) h₁ h₂).trans (case_eta_pure v _)
  | _, _, .top, v, t => by
      simp only [LTm.dispatch, LTm.D]
      exact zero_eta_pure v _

theorem proof_D_C_dispatch {Γ : Ctx S} (L : S.LTy) (a : Tm S .imp Γ L.erase) :
    Eqv (LTm.D (a.C (LTm.dispatch L (.var .z) (.stoup : Lbl S (L.erase :: Γ) L L)))) a := by
  have h := (proof_D_C a (LTm.dispatch L (.var .z) (.stoup : Lbl S (L.erase :: Γ) L L))).trans
    (.let_congr (.refl a) (proof_D_dispatch L (.var .z) .stoup))
  simp only [proof_D_stoup, Tm.subst, Subst.cons, Tm.up] at h
  exact h.trans (.let_eta a)

end Eqv

end SSA
