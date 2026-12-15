module

public import Silmaril.SSA.Krishnaswami.Trans.RoundTripLab.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Trans/RoundTripLab.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

variable {S : Sig}

namespace RoundTrip

open LTm Tm

variable {Γ : Ctx S} {K K₀ L M : S.LTy}

theorem proof_dispatch_inl {M₁ M₂ : S.LTy} (t : Lbl S Γ K (.prod M₁ M₂)) :
    LEqv ((dispatch (.prod M₁ M₂) (.var .z) t.wk).substTop (.inl (.var .z)))
      (dispatch M₁ (.var .z) (LTm.fst t).wk) := by
  have e : (dispatch (.prod M₁ M₂) (.var .z) t.wk).substTop (.inl (.var .z))
      = dispatch (.prod M₁ M₂) (.inl (.var .z)) (t.wk (B := M₁.erase)) := by
    rw [LTm.substTop, dispatch_subst, ← LTm.substTop, substTop_wk]
    simp only [Tm.subst, Subst.cons, Tm.up_pure]
  rw [e]
  exact (LEqv.case_beta_l _ _ _).trans (.of_eq (dispatch_var_subst₁ M₁ (.fst t.wk) (.var .z)))

theorem proof_dispatch_inr {M₁ M₂ : S.LTy} (t : Lbl S Γ K (.prod M₁ M₂)) :
    LEqv ((dispatch (.prod M₁ M₂) (.var .z) t.wk).substTop (.inr (.var .z)))
      (dispatch M₂ (.var .z) (LTm.snd t).wk) := by
  have e : (dispatch (.prod M₁ M₂) (.var .z) t.wk).substTop (.inr (.var .z))
      = dispatch (.prod M₁ M₂) (.inr (.var .z)) (t.wk (B := M₂.erase)) := by
    rw [LTm.substTop, dispatch_subst, ← LTm.substTop, substTop_wk]
    simp only [Tm.subst, Subst.cons, Tm.up_pure]
  rw [e]
  exact (LEqv.case_beta_r _ _ _).trans (.of_eq (dispatch_var_subst₁ M₂ (.snd t.wk) (.var .z)))

theorem proof_fix_pack {L' : S.LTy} (s : Lbl S Γ K L') (u : Lbl S Γ (.prod L' M) M) :
    LEqv (.fix (pack L' s)
        (pack M (u.ssubst (.pair (unpack L' (.fst .stoup)) (unpack M (.snd .stoup))))))
      (pack M (.fix s u)) := by
  -- Step 1: fix-nat with the map `pack(k₀)`
  have h₁ := LEqv.fix_nat s (pack L' .stoup)
    (pack M (u.ssubst (.pair (unpack L' (.fst .stoup)) (unpack M (.snd .stoup)))))
  simp only [pack_ssubst, LTm.ssubst_ssubst, LTm.ssubst, unpack_ssubst] at h₁
  refine h₁.trans ?_
  have h₂ : LEqv (.fix s (pack M (u.ssubst (.pair
        (unpack L' (.fst (.pair (pack L' (.fst .stoup)) (.snd .stoup))))
        (unpack M (.snd (.pair (pack L' (.fst .stoup)) (.snd .stoup))))))))
      (.fix s (pack M (u.ssubst (.pair (.fst .stoup) (unpack M (.snd .stoup)))))) := by
    refine .fix_congr (.refl _) (LEqv.pack_congr M (LEqv.ssubst_right u (.pair_congr ?_ ?_)))
    · exact (LEqv.unpack_congr L' (LEqv.fst_pair _ _)).trans (LEqv.unpack_pack L' _)
    · exact LEqv.unpack_congr M (LEqv.snd_pair _ _)
  refine h₂.trans ?_
  -- Step 2: fix-unif with the pure map `pack(k)`
  have h₃ := LEqv.fix_unif s (pack M .stoup)
    (pack M (u.ssubst (.pair (.fst .stoup) (unpack M (.snd .stoup))))) u
    (Pure.pack M .stoup)
  simp only [pack_ssubst, LTm.ssubst_ssubst, LTm.ssubst, unpack_ssubst] at h₃
  refine h₃ ?_
  refine LEqv.pack_congr M ?_
  have h₄ : LEqv (LTm.pair (.fst (.pair (.fst .stoup) (pack M (.snd .stoup))))
        (unpack M (.snd (.pair (.fst .stoup) (pack M (.snd .stoup))))))
      (.stoup : Lbl S Γ (.prod L' M) (.prod L' M)) := by
    refine (LEqv.pair_congr (LEqv.fst_pair _ _) ?_).trans (LEqv.pair_eta _)
    exact (LEqv.unpack_congr M (LEqv.snd_pair _ _)).trans (LEqv.unpack_pack M _)
  exact (LEqv.ssubst_right u h₄).trans (.of_eq (LTm.ssubst_stoup u))

theorem proof_C_D : {Γ : Ctx S} → {L : S.LTy} → {P : S.CTy} → (u : LTm S Γ L P) → {K₀ : S.LTy} →
    (ρ : Reg S (L.erase :: Γ) K₀) →
    LEqv ((D u).C (kont P ρ)) (target P (u.ssubst (tab L ρ)))
  | _, L, _, .stoup, _, ρ => by
      show LEqv ((Tm.var .z : Tm S .imp _ _).C ρ.wk₁) (dispatch L (.var .z) (tab L ρ).wk)
      rw [tab_wk]
      exact ((LEqv.dispatch_tab L _ _).trans (.of_eq (by cren_eq))).symm
  | _, _, _, .fst t, _, ρ => by
      have ih := proof_C_D t ρ
      exact (C_wk₁_substTop (D t) (.inl (.var .z)) ρ).symm.trans
        ((ih.subst _).trans (proof_dispatch_inl _))
  | _, _, _, .snd t, _, ρ => by
      have ih := proof_C_D t ρ
      exact (C_wk₁_substTop (D t) (.inr (.var .z)) ρ).symm.trans
        ((ih.subst _).trans (proof_dispatch_inr _))
  | Γ, L, _, .pair (M₁ := M₁) (M₂ := M₂) t s, _, ρ => by
      have iht := (proof_C_D t ρ).wk₁ (B := (LTy.prod M₁ M₂).erase)
      have ihs := (proof_C_D s ρ).wk₁ (B := (LTy.prod M₁ M₂).erase)
      rw [dispatch_var_wk₁] at iht ihs
      have e : (D (.pair t s)).C (kont (.lab (.prod M₁ M₂)) ρ)
          = (Tm.case (.var .z) (D t).wk₁ (D s).wk₁).C ρ.wk₁ := rfl
      rw [e]
      refine (Cren_case' _ _ _ _ _).trans ?_
      have e₁ : (Tm.var .z : Tm S .imp ((LTy.prod M₁ M₂).erase :: Γ) _).Cren (Ren.id _)
          (.case (.var .z)
            (((D t).wk₁ (C := (LTy.prod M₁ M₂).erase)).Cren (Ren.id _).lift ρ.wk₁.wk₁).wk₁
            (((D s).wk₁ (C := (LTy.prod M₁ M₂).erase)).Cren (Ren.id _).lift ρ.wk₁.wk₁).wk₁)
          = .case (.var .z) (((D t).C ρ.wk₁).wk₁) (((D s).C ρ.wk₁).wk₁) := by
        cren_eq
      rw [e₁]
      refine (LEqv.case_congr (.refl _) iht ihs).trans ?_
      exact .case_congr (.refl _)
        (LEqv.dispatch_congr M₁ _ (LEqv.fst_pair _ _).symm)
        (LEqv.dispatch_congr M₂ _ (LEqv.snd_pair _ _).symm)
  | _, _, _, .top, _, ρ => by
      refine .of_eq ?_
      show (Tm.abort (.var .z) : Tm S .imp _ _).C ρ.wk₁ = .abort (.var .z)
      cren_eq
  | _, L, _, .lam r, _, ρ => by
      have ih := proof_C_D r ρ.wk₁
      rw [← tab_wk] at ih
      exact ih.trans (LEqv.app_lam_wk _).symm
  | Γ, L, _, .fix (L' := L') (M := M) s t, K₀, ρ => by
      have ihs : LEqv ((D s).C ρ.wk₁) (dispatch L' (.var .z) (s.ssubst (tab L ρ)).wk) := proof_C_D s ρ
      have iht : LEqv ((D t).C (jump (A := M.erase) (B := L'.erase)).wk₁)
          (dispatch M (.var .z) (t.ssubst (tab (.prod L' M) jump)).wk) := proof_C_D t jump
      rw [LTm.wk₁, jump_ren_lift] at iht
      have e : (D (.fix s t)).C (kont (.lab M) ρ)
          = .app (Loop (D t) (Ren.id Γ) ((D s).C ρ.wk₁)).wk (.var .z) := by
        show (Tm.let_ (.iter (.var .z) (D t).wk₁) (D s).wk₁).C ρ.wk₁ = _
        cren_eq
      rw [e]
      -- the tabulated jump unpacks the two components of the stoup
      have hθ : LEqv (tab (.prod L' M) (jump : Reg S ((LTy.prod L' M).erase :: Γ) _))
          (.pair (unpack L' (.fst .stoup)) (unpack M (.snd .stoup))) :=
        LEqv.tab_dispatch_arr L' M .stoup
      have h₁ : LEqv (LTm.lam ((D s).C ρ.wk₁)) (pack L' (s.ssubst (tab L ρ))) := .lam_congr ihs
      have h₂ : LEqv (LoopBody (D t) (Ren.id Γ))
          (pack M (t.ssubst (.pair (unpack L' (.fst .stoup)) (unpack M (.snd .stoup))))) := by
        refine LEqv.lam_congr ?_
        rw [Ren.lift_id]
        exact iht.trans (LEqv.dispatch_congr M _ (LEqv.wk (LEqv.ssubst_right t hθ)))
      have hX : LEqv (Loop (D t) (Ren.id Γ) ((D s).C ρ.wk₁))
          (pack M (.fix (s.ssubst (tab L ρ)) t)) :=
        (LEqv.fix_congr h₁ h₂).trans (proof_fix_pack _ _)
      exact (LEqv.app_congr hX.wk (.refl _)).trans (LEqv.app_lam_wk _)
  | _, _, _, .app t v, _, ρ => by
      have ih := proof_C_D t ρ
      refine (C_wk₁_subst₁ (D t) v ρ).symm.trans ((ih.subst _).trans (.of_eq ?_))
      show (LTm.app (t.ssubst (tab _ ρ)).wk (.var .z)).subst₁ v = _
      simp only [LTm.subst₁, LTm.subst, Tm.subst, Subst.cons, Tm.up_pure]
      exact congrArg (fun x => LTm.app x v) (LTm.subst₁_wk _ v)
  | Γ, L, _, .let_ v r, _, ρ => by
      have ih := proof_C_D r ρ.wk₁
      rw [← tab_wk] at ih
      have e : (D (.let_ v r)).C (kont .reg ρ) = (v.up (ε := .imp)).C ((D r).C ρ.wk₁) := by
        show (Tm.let_ v.up (D r)).C ρ = _
        simp only [Tm.Cren, Ren.lift_id]
      rw [e]
      refine (Cren_congr _ _ ih).trans ((Cren_up_pure v _ _).trans ?_)
      rw [Tm.ren_id]
      exact (LEqv.let_beta _ _).symm
  | Γ, L, _, .op f v r, _, ρ => by
      have ih := proof_C_D r ρ.wk₁
      rw [← tab_wk] at ih
      have e : (D (.op f v r)).C (kont .reg ρ)
          = (v.up (ε := .imp)).C (.op f (.var .z) ((D r).C ρ.wk₁).wk₁) := by
        show (Tm.let_ (.eop f v.up) (D r)).C ρ = _
        simp only [Tm.Cren, Ren.lift_id]
      rw [e]
      refine (Cren_congr _ _ (.op_congr f (.refl _) ih.wk₁)).trans
        ((Cren_up_pure v _ _).trans (.of_eq ?_))
      rw [Tm.ren_id, op_wk₁_subst₁]
      rfl
  | Γ, L, _, .letpair (A := A) (B := B) v r, _, ρ => by
      have ih := proof_C_D r (ρ.ren (Ren.wk.comp Ren.wk).lift)
      have eθ : tab L (ρ.ren ((Ren.wk (A := A)).comp (Ren.wk (A := B))).lift) = (tab L ρ).wk.wk := by
        rw [wk_wk, tab_ren]
      rw [eθ] at ih
      have e : (D (.letpair v r)).C (kont .reg ρ)
          = (v.up (ε := .imp)).C (.letpair (.var .z)
              (((D r).C (ρ.ren (Ren.wk.comp Ren.wk).lift)).ren Ren.wk.lift.lift)) := by
        show (Tm.letpair v.up (D r)).C ρ = _
        cren_eq
      rw [e]
      refine (Cren_congr _ _ (.letpair_congr (.refl _) (ih.ren _))).trans
        ((Cren_up_pure v _ _).trans (.of_eq ?_))
      rw [Tm.ren_id, letpair_wk_subst₁]
      rfl
  | Γ, L, _, .case v r₁ r₂, _, ρ => by
      have ih₁ := proof_C_D r₁ ρ.wk₁
      have ih₂ := proof_C_D r₂ ρ.wk₁
      rw [← tab_wk] at ih₁ ih₂
      have e : (D (.case v r₁ r₂)).C (kont .reg ρ)
          = (Tm.case (v.up (ε := .imp)) (D r₁) (D r₂)).C ρ := rfl
      rw [e]
      refine (Cren_case' _ _ _ _ _).trans ?_
      simp only [Ren.lift_id]
      refine (Cren_congr _ _ (.case_congr (.refl _) ih₁.wk₁ ih₂.wk₁)).trans
        ((Cren_up_pure v _ _).trans (.of_eq ?_))
      rw [Tm.ren_id, case_wk₁_subst₁]
      rfl
  | _, _, _, .abort v, _, ρ => by
      have e : (D (.abort v)).C (kont .reg ρ) = (v.up (ε := .imp)).C (.abort (.var .z)) := rfl
      rw [e]
      refine (Cren_up_pure v _ _).trans (.of_eq ?_)
      rw [Tm.ren_id, abort_var_subst₁]
      rfl
  | Γ, L, .lab M', .slet (M := M) t u, _, ρ => by
      have iht := (proof_C_D t ρ).wk₁ (B := M'.erase)
      rw [dispatch_var_wk₁] at iht
      have ihu := proof_C_D u (dispatch M (.var .z) (t.ssubst (tab L ρ)).wk)
      have e : (D (.slet t u)).C (kont (.lab M') ρ) = (D u).C (((D t).C ρ.wk₁).wk₁) := by
        show (Tm.let_ (D u) (D t).wk₁).C ρ.wk₁ = _
        cren_eq
      rw [e]
      refine (Cren_congr _ _ iht).trans ?_
      rw [← dispatch_var_wk₁]
      refine ihu.trans ?_
      refine LEqv.dispatch_congr M' _ (LEqv.wk ?_)
      exact (LEqv.ssubst_right u (LEqv.tab_dispatch M _)).trans (LEqv.slet_beta _ _).symm
  | Γ, L, .reg, .slet (M := M) t u, _, ρ => by
      have iht := proof_C_D t ρ
      have ihu := proof_C_D u (dispatch M (.var .z) (t.ssubst (tab L ρ)).wk)
      have e : (D (.slet t u)).C (kont .reg ρ) = (D u).C ((D t).C ρ.wk₁) := by
        show (Tm.let_ (D u) (D t)).C ρ = _
        simp only [Tm.Cren, Ren.lift_id]
      rw [e]
      refine (Cren_congr _ _ iht).trans (ihu.trans ?_)
      exact (LEqv.ssubst_right u (LEqv.tab_dispatch M _)).trans (LEqv.slet_beta _ _).symm

end RoundTrip

end SSA
