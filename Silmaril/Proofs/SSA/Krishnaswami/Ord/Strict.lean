module

public import Silmaril.SSA.Krishnaswami.Ord.Strict.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ord/Strict.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

variable {S : Sig}

open LTm Tm

namespace Rgn

variable {Γ Δ : Ctx S} {L : Ctx S}

theorem proof_let_var_wk {A : S.Ty} (q : Rgn S (A :: Γ) L) :
    Eqv (let_ (.var (ε := .pure) .z) (q.ren Ren.wk.lift)) q :=
  LEqv.of_eq (by simp only [tr, Tm.C, tr_ren]; cren_eq)

end Rgn

theorem Var.proof_appCases_map {L : Ctx S} {A : S.Ty} {α β : Type} (f : α → β) : (N : Ctx S) →
    (l : Var N A → α) → (r : Var L A → α) → (x : Var (N ++ L) A) →
    f (Var.appCases N (motive := fun _ => α) l r x)
      = Var.appCases N (motive := fun _ => β) (fun y => f (l y)) (fun z => f (r z)) x
  | [], _, _, _ => rfl
  | _ :: _, _, _, .z => rfl
  | _ :: N, l, r, .s x => Var.proof_appCases_map f N (fun y => l (.s y)) r x

namespace Ord

theorem Tmr.proof_rgn_ren {J K : Ctx S} (κ : Ren J K) : {Γ Δ : Ctx S} → (ρ : Ren Γ Δ) →
    (τ : Tmr S Γ J) → (τ.ren κ ρ).rgn = (τ.rgn.lren κ).ren ρ
  | _, _, ρ, .br ℓ v => by simp only [Tmr.ren, Tmr.rgn, Rgn.lren, Rgn.ren, Val.tm_ren]
  | _, _, ρ, .case v τ₁ τ₂ => by
      simp only [Tmr.ren, Tmr.rgn, Rgn.lren, Rgn.ren, Val.tm_ren, Tmr.proof_rgn_ren κ _ τ₁,
        Tmr.proof_rgn_ren κ _ τ₂]
  | _, _, ρ, .abort v => by
      simp only [Tmr.ren, Tmr.rgn, Rgn.abort, Rgn.lren, Rgn.ren, Val.tm_ren, Ren.appLift_appL,
        Tm.ren, Ren.lift_z]
      rfl

namespace ARgn

variable {Γ Δ : Ctx S} {K L : Ctx S}

theorem proof_rgn_ren (r : ARgn S Γ L) (ρ : Ren Γ Δ) : (r.ren ρ).rgn = r.rgn.ren ρ := by
  induction r generalizing Δ with
  | br ℓ v => simp only [ren, rgn, Rgn.ren, Val.tm_ren]
  | let_ v r ih => simp only [ren, rgn, Rgn.ren, Val.tm_ren, ih]
  | pop p v r ih => simp only [ren, rgn, Rgn.ren, Val.tm_ren, Tm.ren, ih]
  | eop f v r ih => simp only [ren, rgn, Rgn.ren, Val.tm_ren, Tm.ren, Tm.up_ren, ih]
  | abort v r ih => simp only [ren, rgn, Rgn.ren, Val.tm_ren, Tm.ren, ih]
  | letpair v r ih => simp only [ren, rgn, Rgn.ren, Val.tm_ren, ih]
  | case v r s ihr ihs => simp only [ren, rgn, Rgn.ren, Val.tm_ren, ihr, ihs]
  | wh N r W ihr ihW => simp only [ren, rgn, Rgn.ren, ihr, ihW]

theorem proof_rgn_lren {K' : Ctx S} (r : ARgn S Γ K) (κ : Ren K K') :
    (r.lren κ).rgn = r.rgn.lren κ := by
  induction r generalizing K' with
  | br ℓ v => simp only [lren, rgn, Rgn.lren]
  | let_ v r ih => simp only [lren, rgn, Rgn.lren, ih]
  | pop p v r ih => simp only [lren, rgn, Rgn.lren, ih]
  | eop f v r ih => simp only [lren, rgn, Rgn.lren, ih]
  | abort v r ih => simp only [lren, rgn, Rgn.lren, ih]
  | letpair v r ih => simp only [lren, rgn, Rgn.lren, ih]
  | case v r s ihr ihs => simp only [lren, rgn, Rgn.lren, ihr, ihs]
  | wh N r W ihr ihW => simp only [lren, rgn, Rgn.lren, ihr, ihW]

end ARgn

namespace SRgn

variable {Γ Δ : Ctx S} {K L N N₁ N₂ : Ctx S}

theorem proof_rgn_ren (β : SRgn S Γ L) (ρ : Ren Γ Δ) : (β.ren ρ).rgn = β.rgn.ren ρ := by
  induction β generalizing Δ with
  | tmr N τ W ih => simp only [ren, rgn, Rgn.ren, Tmr.proof_rgn_ren, Rgn.lren_id, ih]
  | let_ v β ih => simp only [ren, rgn, Rgn.ren, Val.tm_ren, ih]
  | pop p v β ih => simp only [ren, rgn, Rgn.ren, Val.tm_ren, Tm.ren, ih]
  | eop f v β ih => simp only [ren, rgn, Rgn.ren, Val.tm_ren, Tm.ren, Tm.up_ren, ih]
  | letpair v β ih => simp only [ren, rgn, Rgn.ren, Val.tm_ren, ih]

theorem proof_rgn_lren {K' : Ctx S} (β : SRgn S Γ K) (κ : Ren K K') :
    (β.lren κ).rgn = β.rgn.lren κ := by
  induction β generalizing K' with
  | tmr N τ W ih => simp only [lren, rgn, Rgn.lren, Tmr.proof_rgn_ren, Rgn.ren_id, ih]
  | let_ v β ih => simp only [lren, rgn, Rgn.lren, ih]
  | pop p v β ih => simp only [lren, rgn, Rgn.lren, ih]
  | eop f v β ih => simp only [lren, rgn, Rgn.lren, ih]
  | letpair v β ih => simp only [lren, rgn, Rgn.lren, ih]

theorem proof_rgn_catBlocks (W₁ : ∀ ⦃A : S.Ty⦄, Var N₁ A → SRgn S (A :: Γ) (N₂ ++ (N₁ ++ L)))
    (W₂ : ∀ ⦃A : S.Ty⦄, Var N₂ A → SRgn S (A :: Γ) (N₂ ++ (N₁ ++ L))) {A : S.Ty}
    (z : Var (N₂ ++ N₁) A) :
    (catBlocks W₁ W₂ z).rgn
      = Rgn.catBlocks (fun _ x => (W₁ x).rgn) (fun _ y => (W₂ y).rgn) z := by
  simp only [catBlocks, Rgn.catBlocks, Var.proof_appCases_map rgn, proof_rgn_lren]

theorem proof_whS_eqv : {Γ L : Ctx S} → (N : Ctx S) → (β : SRgn S Γ (N ++ L)) →
    (W : ∀ ⦃A : S.Ty⦄, Var N A → SRgn S (A :: Γ) (N ++ L)) →
    Rgn.Eqv (β.whS N W).rgn (.wh N β.rgn fun _ x => (W x).rgn)
  | _, _, N, .tmr N' τ W', W => by
      simp only [whS, rgn, Tmr.proof_rgn_ren, Rgn.ren_id, proof_rgn_catBlocks, proof_rgn_lren]
      exact (Rgn.wh_fuse_a τ.rgn (fun _ x => (W x).rgn) (fun _ y => (W' y).rgn)).symm
  | _, _, N, .let_ v β, W => by
      simp only [whS, rgn]
      refine Rgn.Eqv.trans (Rgn.Eqv.let_congr _ (proof_whS_eqv N β _)) ?_
      simp only [proof_rgn_ren]
      exact (Rgn.wh_let _ _ _).symm
  | _, _, N, .pop p v β, W => by
      simp only [whS, rgn]
      refine Rgn.Eqv.trans (Rgn.Eqv.let_congr _ (proof_whS_eqv N β _)) ?_
      simp only [proof_rgn_ren]
      exact (Rgn.wh_let _ _ _).symm
  | _, _, N, .eop f v β, W => by
      simp only [whS, rgn]
      refine Rgn.Eqv.trans (Rgn.Eqv.let_congr _ (proof_whS_eqv N β _)) ?_
      simp only [proof_rgn_ren]
      exact (Rgn.wh_let _ _ _).symm
  | _, _, N, .letpair v β, W => by
      simp only [whS, rgn]
      refine Rgn.Eqv.trans (Rgn.Eqv.letpair_congr _ (proof_whS_eqv N β _)) ?_
      simp only [proof_rgn_ren]
      exact (Rgn.wh_letpair _ _ _).symm

end SRgn

theorem proof_ANFren_ren : {ε : Eff} → {Γ Γ' Δ : Ctx S} → {L : Ctx S} → {A : S.Ty} →
    (a : Tm S ε Γ A) → (ρ' : Ren Γ Γ') → (ρ : Ren Γ' Δ) → (r : ARgn S (A :: Δ) L) →
    ANFren (a.ren ρ') ρ r = ANFren a (ρ'.comp ρ) r
  | _, _, _, _, _, _, .var x, ρ', ρ, r => rfl
  | _, _, _, _, _, _, .pop p a, ρ', ρ, r => by simp only [Tm.ren, ANFren, proof_ANFren_ren a]
  | _, _, _, _, _, _, .eop f a, ρ', ρ, r => by simp only [Tm.ren, ANFren, proof_ANFren_ren a]
  | _, _, _, _, _, _, .let_ a b, ρ', ρ, r => by
      simp only [Tm.ren, ANFren, proof_ANFren_ren a, proof_ANFren_ren b, Ren.lift_comp]
  | _, _, _, _, _, _, .unit, ρ', ρ, r => rfl
  | _, _, _, _, _, _, .pair a b, ρ', ρ, r => by
      simp only [Tm.ren, ANFren, proof_ANFren_ren a, proof_ANFren_ren b, Ren.comp_assoc]
  | _, _, _, _, _, _, .letpair a b, ρ', ρ, r => by
      simp only [Tm.ren, ANFren, proof_ANFren_ren a, proof_ANFren_ren b, Ren.lift_comp, Ren.comp_assoc]
  | _, _, _, _, _, _, .inl a, ρ', ρ, r => by simp only [Tm.ren, ANFren, proof_ANFren_ren a]
  | _, _, _, _, _, _, .inr a, ρ', ρ, r => by simp only [Tm.ren, ANFren, proof_ANFren_ren a]
  | _, _, _, _, _, _, .case a b c, ρ', ρ, r => by
      simp only [Tm.ren, ANFren, proof_ANFren_ren a, proof_ANFren_ren b, proof_ANFren_ren c, Ren.lift_comp,
        Ren.comp_assoc]
  | _, _, _, _, _, _, .abort a, ρ', ρ, r => by simp only [Tm.ren, ANFren, proof_ANFren_ren a]
  | _, _, _, _, _, _, .iter a b, ρ', ρ, r => by
      simp only [Tm.ren, ANFren, proof_ANFren_ren a, proof_ANFren_ren b, Ren.lift_comp, Ren.comp_assoc]

/-- Prove an identity between translations of ANF regions that holds up to identities between
renamings. -/
local macro "anf_eq" : tactic =>
  `(tactic| ((try simp only [ARgn.rgn, Val.tm, Rgn.tr, Tm.C, Tm.up, ARgn.proof_rgn_ren, ARgn.proof_rgn_lren,
      Rgn.tr_ren]); (try cren_simp); ren_congr))

theorem proof_wh_loop {Γ Δ : Ctx S} {L : Ctx S} {A B : S.Ty} (b : Tm S .imp (A :: Γ) (.sum B A))
    (ρ : Ren Γ Δ) (q : Reg S (B :: Δ) (lty L)) (v : Tm S .pure Δ A) (W : Blocks S Δ L [A])
    (hW : LEqv (W .z).tr (b.Cren ρ.lift (.case (.var .z)
      ((q.ren (Ren.wk.comp Ren.wk).lift).ssubst (rstr (Ren.appR [A]) .stoup))
      (.app (proj .z .stoup) (.var .z))))) :
    LEqv (Rgn.wh [A] (.br .z v) W).tr (.app (Loop b ρ q) v) := by
  let w : ∀ ⦃A' : S.Ty⦄, Var [A] A' → Reg S (A' :: Δ) (lty ([A] ++ L)) := fun _ x => (W x).tr
  -- the body of the loop, with the continuation `q` in the place of the exit
  let T : Lbl S Δ (.prod (lty L) (.arr A)) (.arr A) :=
    (LoopBody b ρ).ssubst (.pair ((LTm.lam q).ssubst (.fst .stoup)) (.snd .stoup))
  have h1 : LEqv (Loop b ρ q) (.fix .stoup T) := by
    have h := LEqv.fix_nat (.stoup : Lbl S Δ (lty L) (lty L)) (LTm.lam q) (LoopBody b ρ)
    rwa [LTm.ssubst_stoup] at h
  have cond : LEqv (T.ssubst (.pair (.fst .stoup) ((LTm.snd .stoup).ssubst (.snd .stoup))))
      ((LTm.snd .stoup).ssubst (whBody [A] w)) := by
    rw [LTm.ssubst_ssubst]
    refine LEqv.trans (LoopBody_ssubst_eqv b ρ (s := (LTm.lam q).ssubst (.fst .stoup))
      (t := .snd (.snd .stoup)) ?_ ?_) ?_
    · refine (LEqv.fst_pair _ _).trans ?_
      rw [LTm.ssubst_ssubst]
      exact LEqv.ssubst_right _ (LEqv.fst_pair _ _)
    · exact (LEqv.snd_pair _ _).trans (LEqv.snd_pair _ _)
    · refine LEqv.trans ?_ (LEqv.proj_whBody w .z).symm
      refine .lam_congr (LEqv.trans ?_ (hW.ssubst_left _).symm)
      rw [Cren_ssubst]
      refine Cren_congr b _ ?_
      simp only [LTm.ssubst, LTm.ssubst_ssubst, rstr_ssubst, proj_ssubst, LTm.wk, cat_ren,
        LTm.ren]
      refine .case_congr (.refl _) ?_ ?_
      · refine (LEqv.arr_beta _ _).trans
          (LEqv.trans (.of_eq ?_) (LEqv.ssubst_right _ (LEqv.rstr_appR_cat _ _)).symm)
        simp only [LTm.subst₁_var, LTm.ren_ren, LTm.ren_ssubst, LTm.ren]
        ren_congr
      · exact .app_congr (LEqv.proj_cat_appL (.z : Var [A] A) _ _).symm (.refl _)
  have h2 := LEqv.fix_unif (.stoup : Lbl S Δ (lty L) (lty L)) (LTm.snd .stoup) T (whBody [A] w)
    (.snd .stoup) cond
  refine (Rgn.tr_wh _ _ _).trans ?_
  simp only [Rgn.tr, LTm.ssubst, proj_ssubst]
  refine .app_congr ?_ (.refl _)
  exact (LEqv.proj_cat_appL (.z : Var [A] A) _ _).trans (h1.trans h2).symm

theorem proof_tr_ANFren : {ε : Eff} → {Γ Δ : Ctx S} → {L : Ctx S} → {A : S.Ty} → (a : Tm S ε Γ A) →
    (ρ : Ren Γ Δ) → (r : ARgn S (A :: Δ) L) → LEqv (ANFren a ρ r).rgn.tr (a.Cren ρ r.rgn.tr)
  | _, _, _, _, _, .var x, ρ, r => .of_eq (by simp only [ANFren]; anf_eq)
  | _, _, _, _, _, .pop p a, ρ, r => by
      simp only [ANFren, Tm.Cren]
      exact (proof_tr_ANFren a ρ _).trans (Cren_congr a ρ (.of_eq (by anf_eq)))
  | _, _, _, _, _, .eop f a, ρ, r => by
      simp only [ANFren, Tm.Cren]
      exact (proof_tr_ANFren a ρ _).trans (Cren_congr a ρ (.of_eq (by anf_eq)))
  | _, _, _, _, _, .let_ a b, ρ, r => by
      simp only [ANFren, Tm.Cren]
      exact (proof_tr_ANFren a ρ _).trans
        (Cren_congr a ρ ((proof_tr_ANFren b _ _).trans (.of_eq (by anf_eq))))
  | _, _, _, _, _, .unit, ρ, r => .of_eq (by simp only [ANFren]; anf_eq)
  | _, _, _, _, _, .pair a b, ρ, r => by
      simp only [ANFren, Tm.Cren]
      exact (proof_tr_ANFren a ρ _).trans
        (Cren_congr a ρ ((proof_tr_ANFren b _ _).trans (Cren_congr b _ (.of_eq (by anf_eq)))))
  | _, _, _, _, _, .letpair a b, ρ, r => by
      simp only [ANFren, Tm.Cren]
      refine (proof_tr_ANFren a ρ _).trans (Cren_congr a ρ ?_)
      refine LEqv.trans (.of_eq (?_ : _ = LTm.letpair (.var .z)
          (ANFren b (ρ.comp Ren.wk).lift.lift
            (r.ren ((Ren.wk.comp Ren.wk).comp Ren.wk).lift)).rgn.tr))
        (.letpair_congr (.refl _) ((proof_tr_ANFren b _ _).trans (.of_eq ?_)))
      · anf_eq
      · anf_eq
  | _, _, _, _, _, .inl a, ρ, r => by
      simp only [ANFren, Tm.Cren]
      exact (proof_tr_ANFren a ρ _).trans (Cren_congr a ρ (.of_eq (by anf_eq)))
  | _, _, _, _, _, .inr a, ρ, r => by
      simp only [ANFren, Tm.Cren]
      exact (proof_tr_ANFren a ρ _).trans (Cren_congr a ρ (.of_eq (by anf_eq)))
  | _, _, _, _, _, .case a b c, ρ, r => by
      simp only [ANFren]
      refine LEqv.trans ?_ (Cren_case a b c ρ _).symm
      refine (proof_tr_ANFren a ρ _).trans (Cren_congr a ρ ?_)
      refine LEqv.trans (.of_eq (?_ : _ = LTm.case (.var .z)
          (ANFren b (ρ.comp Ren.wk).lift (r.ren (Ren.wk.comp Ren.wk).lift)).rgn.tr
          (ANFren c (ρ.comp Ren.wk).lift (r.ren (Ren.wk.comp Ren.wk).lift)).rgn.tr))
        (.case_congr (.refl _) ((proof_tr_ANFren b _ _).trans (.of_eq ?_))
          ((proof_tr_ANFren c _ _).trans (.of_eq ?_)))
      · anf_eq
      · anf_eq
      · anf_eq
  | _, _, _, _, _, .abort a, ρ, r => by
      simp only [ANFren, Tm.Cren]
      exact (proof_tr_ANFren a ρ _).trans (Cren_congr a ρ (.of_eq (by anf_eq)))
  | _, _, _, _, L, .iter (A := A) a b, ρ, r => by
      simp only [ANFren]
      rw [Cren_iter]
      refine (proof_tr_ANFren a ρ _).trans (Cren_congr a ρ ?_)
      rw [LTm.wk, Loop_ren]
      simp only [ARgn.rgn, Val.tm]
      refine proof_wh_loop b _ _ _ _ ((proof_tr_ANFren b _ _).trans (Cren_congr b _ ?_))
      refine LEqv.trans (.of_eq (?_ : _ = LTm.case (.var .z)
          ((r.rgn.ren ((Ren.wk.comp Ren.wk).comp Ren.wk).lift).lren (Ren.appR [A])).tr
          (.app (proj .z .stoup) (.var .z))))
        (.case_congr (.refl _) ((Rgn.tr_lren _ _).trans (.of_eq ?_)) (.refl _))
      · anf_eq
      · simp only [Rgn.tr_ren, LTm.ren_ren]
        ren_congr

theorem proof_ANFlet_eqv {ε : Eff} {Γ : Ctx S} {L : Ctx S} {A : S.Ty} (a : Tm S ε Γ A)
    (r : ARgn S (A :: Γ) L) : Rgn.Eqv (ANFlet a r).rgn (.let_ a r.rgn) :=
  proof_tr_ANFren a _ r

theorem _root_.SSA.Rgn.proof_ANF_eqv : {Γ L : Ctx S} → (r : Rgn S Γ L) → Rgn.Eqv r.ANF.rgn r
  | _, _, .br ℓ a => by
      refine (proof_ANFlet_eqv a _).trans ((Rgn.let_beta a _).trans (.of_eq ?_))
      simp [ARgn.rgn, Val.tm, Rgn.subst, Tm.subst, Subst.cons]
  | _, _, .let_ a r => (proof_ANFlet_eqv a _).trans (Rgn.Eqv.let_congr a (Rgn.proof_ANF_eqv r))
  | _, _, .letpair e r => by
      refine (proof_ANFlet_eqv e _).trans (Rgn.Eqv.trans ?_ (Rgn.letpair_bind e r).symm)
      refine Rgn.Eqv.let_congr e ?_
      simp only [ARgn.rgn, Val.tm, ARgn.proof_rgn_ren]
      exact Rgn.Eqv.trans (Rgn.Eqv.letpair_congr _ ((Rgn.proof_ANF_eqv r).ren _)) (LEqv.refl _)
  | _, _, .case e r s => by
      refine (proof_ANFlet_eqv e _).trans (Rgn.Eqv.trans ?_ (Rgn.case_bind e r s).symm)
      refine Rgn.Eqv.let_congr e ?_
      simp only [ARgn.rgn, Val.tm, ARgn.proof_rgn_ren]
      exact Rgn.Eqv.trans
        (Rgn.Eqv.case_congr _ ((Rgn.proof_ANF_eqv r).ren _) ((Rgn.proof_ANF_eqv s).ren _)) (LEqv.refl _)
  | _, _, .wh N r W => Rgn.Eqv.wh_congr (Rgn.proof_ANF_eqv r) fun _ x => Rgn.proof_ANF_eqv (W x)

namespace ARgn

variable {Γ : Ctx S} {L : Ctx S}

theorem proof_ssa_eqv : {Γ L : Ctx S} → (r : ARgn S Γ L) → Rgn.Eqv r.ssa.rgn r.rgn
  | _, _, .br ℓ v => Rgn.wh_nil _ _
  | _, _, .let_ v r => Rgn.Eqv.let_congr _ (proof_ssa_eqv r)
  | _, _, .pop p v r => Rgn.Eqv.let_congr _ (proof_ssa_eqv r)
  | _, _, .eop f v r => Rgn.Eqv.let_congr _ (proof_ssa_eqv r)
  | _, _, .abort v r => by
      cases v with
      | var x => exact Rgn.initial x _ _
  | _, _, .letpair v r => Rgn.Eqv.letpair_congr _ (proof_ssa_eqv r)
  | _, _, .case (A := A) (B := B) v r s => by
      simp only [ssa, SRgn.rgn, Tmr.rgn, rgn, Val.tm]
      refine (Rgn.wh_case _ _ _ _).trans (Rgn.Eqv.case_congr _ ?_ ?_)
      · refine (Rgn.cfg_beta₁ (.z : Var [A, B] A) (.var .z) _).trans ?_
        have h : Rgn.Eqv
            (Rgn.let_ (.var (ε := .pure) .z)
              ((r.ssa.lren (Ren.appR [A, B])).rgn.ren Ren.wk.lift))
            (r.rgn.lren (Ren.appR [A, B])) :=
          (Rgn.proof_let_var_wk _).trans (by rw [SRgn.proof_rgn_lren]; exact (proof_ssa_eqv r).lren _)
        exact (Rgn.Eqv.wh_congr h fun _ _ => .refl _).trans (Rgn.wh_dead _ _)
      · refine (Rgn.cfg_beta₁ (.s .z : Var [A, B] B) (.var .z) _).trans ?_
        have h : Rgn.Eqv
            (Rgn.let_ (.var (ε := .pure) .z)
              ((s.ssa.lren (Ren.appR [A, B])).rgn.ren Ren.wk.lift))
            (s.rgn.lren (Ren.appR [A, B])) :=
          (Rgn.proof_let_var_wk _).trans (by rw [SRgn.proof_rgn_lren]; exact (proof_ssa_eqv s).lren _)
        exact (Rgn.Eqv.wh_congr h fun _ _ => .refl _).trans (Rgn.wh_dead _ _)
  | _, _, .wh N r W =>
      (SRgn.proof_whS_eqv N _ _).trans (Rgn.Eqv.wh_congr (proof_ssa_eqv r) fun _ x => proof_ssa_eqv (W x))

end ARgn

theorem Blk.proof_rgn_splug {L : Ctx S} : {Γ Δ J : Ctx S} → (β : Blk S Γ Δ J) →
    (q : SRgn S (ext Γ Δ) L) → (β.splug q).rgn = β.lets.plug q.rgn
  | _, _, _, .end_ _, _ => rfl
  | _, _, _, .let_ _ β, q => congrArg (Rgn.let_ _) (β.proof_rgn_splug q)
  | _, _, _, .pop _ _ β, q => congrArg (Rgn.let_ _) (β.proof_rgn_splug q)
  | _, _, _, .eop _ _ β, q => congrArg (Rgn.let_ _) (β.proof_rgn_splug q)
  | _, _, _, .letpair _ β, q => congrArg (Rgn.letpair _) (β.proof_rgn_splug q)

namespace Iface

variable {Γ L : Ctx S} {P : Iface S Γ L} {keep : Lab P.N → Prop}
  {par : P.KLab keep → Option (P.KLab keep)}

theorem Der.proof_rgn_sreg (G : Prog P) {Γs : Ctx S} {νΓ : ∀ ⦃A : S.Ty⦄, Var Γs A → P.VarName A}
    {Ks : Ctx S} {νK : ∀ ⦃A : S.Ty⦄, Var Ks A → P.LabName A} {n : Option (P.KLab keep)}
    (d : P.Der keep par Γs νΓ Ks νK n) : (d.sreg G).rgn = d.reg G := by
  induction d with
  | @dom Γs νΓ Ks νK n C ch hk hpar hinj hsurj ρ hρ κ hκ sub ih =>
    have hW : (fun (A : S.Ty) (c : Var C A) => ((sub c).sreg G).rgn) =
        fun (A : S.Ty) (c : Var C A) => (sub c).reg G := by
      funext A c
      exact ih c
    show (((G.blk (n.map Subtype.val)).ren κ (Ren.appLift _ ρ)).splug
        (.tmr C ((G.blk (n.map Subtype.val)).ren κ (Ren.appLift _ ρ)).tmr
          fun A c => (sub c).sreg G)).rgn =
      ((G.blk (n.map Subtype.val)).ren κ (Ren.appLift _ ρ)).lets.plug
        (.wh C ((G.blk (n.map Subtype.val)).ren κ (Ren.appLift _ ρ)).tmr.rgn
          fun A c => (sub c).reg G)
    rw [Blk.proof_rgn_splug, ← hW]
    rfl

end Iface

end Ord

end SSA
