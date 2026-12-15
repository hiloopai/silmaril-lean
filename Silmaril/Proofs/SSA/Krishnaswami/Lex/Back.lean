module

public import Silmaril.SSA.Krishnaswami.Lex.Back.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Lex/Back.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

variable {S : Sig}

open LTm Tm

namespace Rgn

variable {Γ Δ : Ctx S} {K L N : Ctx S}

theorem proof_tr_sletWh (W : LSubst S Γ N K) (b : Rgn S Γ N) :
    LEqv (sletWh N W b).tr (b.tr.ssubst W.tr) := by
  have hF : LEqv (whFix N fun _ x => ((W x).lren (Ren.appR N)).tr) W.tr :=
    (LEqv.whFix_congr fun _ x => tr_lren (W x) (Ren.appR N)).trans
      (LEqv.whFix_nr fun _ x => (W x).tr)
  refine (tr_wh _ _ _).trans (((tr_lren b _).ssubst_left _).trans ?_)
  rw [LTm.ssubst_ssubst, rstr_ssubst, LTm.stoup_ssubst]
  exact LEqv.ssubst_right _ ((LEqv.rstr_congr _ (LEqv.cat_congr N (.refl _) hF)).trans
    (LEqv.rstr_appL_cat _ _))

end Rgn

namespace LTm

open Rgn

variable {Γ : Ctx S}

theorem Round.proof_rcd {L M : S.LTy} {t : Lbl S Γ L M} {f : LSubst S Γ (leaves M) (leaves L)}
    (h : Round (.lab M) t f) : LEqv (f.tr.ssubst (flat L)) ((flat M).ssubst t) := by
  rw [flat_ssubst]
  simp only [LSubst.tr, rcd_ssubst, LTm.ssubst, flat_wk]
  exact LEqv.rcd_congr _ h

theorem Round.proof_rcd_wk {L M : S.LTy} {t : Lbl S Γ L M} {f : LSubst S Γ (leaves M) (leaves L)}
    (h : Round (.lab M) t f) {B : S.Ty} :
    LEqv (f.tr.wk.ssubst (flat L)) ((flat M).ssubst (t.wk (B := B))) := by
  have e := h.proof_rcd.wk (B := B)
  simpa only [LTm.wk, ren_ssubst, flat_ren] using e

end LTm

namespace LEqv

open Rgn

variable {Γ : Ctx S}

theorem proof_flat_prod_ssubst (K : Ctx S) (L' M : S.LTy) :
    LEqv
      ((flat (.prod L' M)).ssubst
        (pair ((unflat L').ssubst (rstr Ren.appL (fst stoup)))
          (snd (stoup : Lbl S Γ (.prod (lty (leaves L' ++ K)) M) _))))
      (rstr (Ren.appLift (leaves M) Ren.appL)
        (cat (leaves M) (fst stoup) ((flat M).ssubst (snd stoup)))) :=
  rcd_ext (leaves M ++ leaves L') fun A x =>
    Var.appCases (leaves M)
      (motive := fun x => LEqv
        (proj x ((flat (.prod L' M)).ssubst
          (pair ((unflat L').ssubst (rstr Ren.appL (fst stoup)))
            (snd (stoup : Lbl S Γ (.prod (lty (leaves L' ++ K)) M) _)))))
        (proj x (rstr (Ren.appLift (leaves M) Ren.appL)
          (cat (leaves M) (fst stoup) ((flat M).ssubst (snd stoup))))))
      (fun y => by
        refine (proj_flat_ssubst (M := .prod L' M) _ _).trans ?_
        rw [leaf_appL]
        refine (leaf_congr y (LEqv.snd_pair _ _)).trans (LEqv.symm ?_)
        refine (proj_rstr _ _ _).trans ?_
        rw [Ren.appLift_appL]
        exact (proj_cat_appL y _ _).trans (proj_flat_ssubst y _))
      (fun p => by
        refine (proj_flat_ssubst (M := .prod L' M) _ _).trans ?_
        rw [leaf_appR]
        refine (leaf_congr p (LEqv.fst_pair _ _)).trans ?_
        rw [← leaf_ssubst]
        refine ((leaf_unflat p).ssubst_left _).trans ?_
        rw [proj_ssubst, LTm.stoup_ssubst]
        refine (proj_rstr Ren.appL _ p).trans (LEqv.symm ?_)
        refine (proj_rstr _ _ _).trans ?_
        rw [Ren.appLift_appR]
        exact proj_cat_appR (leaves M) _ _ _) x

theorem proof_whFix_back_fix {K : Ctx S} {L' M : S.LTy} (t : Lbl S Γ (.prod L' M) M)
    (ft : LSubst S Γ (leaves M) (leaves M ++ leaves L'))
    (ht : ∀ ⦃A : S.Ty⦄ (m : Var (leaves M) A),
      LEqv (.lam ((ft m).tr.ssubst (flat (.prod L' M)))) (leaf m t)) :
    LEqv
      (whFix (leaves M) fun _ m =>
        ((ft m).lren (Ren.appLift (leaves M) (Ren.appL (K := K)))).tr)
      ((flat M).ssubst (.fix ((unflat L').ssubst (rstr Ren.appL .stoup)) t)) := by
  have hpres := whFix_pres (K := leaves L' ++ K) (N := leaves M)
    (fun _ m => (ft m).tr.ssubst (rstr (Ren.appLift (leaves M) Ren.appL) .stoup))
    (flat M) (Pure.flat M)
    (t.ssubst (pair ((unflat L').ssubst (rstr Ren.appL (fst stoup))) (snd stoup)))
    (fun A m => by
      refine (proj_flat_ssubst m _).trans ?_
      rw [← leaf_ssubst]
      refine ((ht m).symm.ssubst_left _).trans ?_
      simp only [LTm.ssubst, LTm.ssubst_ssubst, rstr_ssubst]
      refine .lam_congr (ssubst_right _ ?_)
      have h := proof_flat_prod_ssubst (Γ := A :: Γ) K L' M
      simpa only [LTm.wk, LTm.ren, ren_ssubst, unflat_ren, rstr_ren, cat_ren, flat_ren] using h)
  have hn := LEqv.fix_nat (.stoup : Lbl S Γ (lty (leaves L' ++ K)) _)
    ((unflat L').ssubst (rstr Ren.appL .stoup)) t
  rw [LTm.ssubst_stoup] at hn
  simp only [LTm.ssubst_ssubst, rstr_ssubst, LTm.stoup_ssubst] at hn
  exact (whFix_congr fun _ m => tr_lren (ft m) _).trans
    (hpres.trans (ssubst_right (flat M) hn.symm))

end LEqv

namespace LTm

open Rgn

variable {Γ : Ctx S}

theorem proof_back_pair_appL {L M₁ M₂ : S.LTy} (t : Lbl S Γ L M₁) (s : Lbl S Γ L M₂) {A : S.Ty}
    (y : Var (leaves M₂) A) : (pair t s).back y.appL = s.back y :=
  Var.appCases_appL (motive := fun _ => Rgn S (A :: Γ) (leaves L)) _ _ y

theorem proof_back_pair_appR {L M₁ M₂ : S.LTy} (t : Lbl S Γ L M₁) (s : Lbl S Γ L M₂) {A : S.Ty}
    (y : Var (leaves M₁) A) : (pair t s).back (Var.appR (leaves M₂) y) = t.back y :=
  Var.appCases_appR (leaves M₂) (motive := fun _ => Rgn S (A :: Γ) (leaves L)) _ _ y

theorem proof_subst₁_ssubst_flat {L : S.LTy} {P : S.CTy} {A : S.Ty}
    (u : LTm S (A :: Γ) (lty (leaves L)) P) (v : Tm S .pure Γ A) :
    (u.subst₁ v).ssubst (flat L) = (u.ssubst (flat L)).subst₁ v := by
  have e := ssubst_wk_subst₁ u (flat L) v
  rw [flat_wk] at e
  exact e.symm

theorem proof_round_fix {L L' M : S.LTy} (s : Lbl S Γ L L') (t : Lbl S Γ (.prod L' M) M)
    (ihs : Round (.lab L') s s.back) (iht : Round (.lab M) t t.back) :
    Round (.lab M) (fix s t) (backFix s.back t.back) := by
  intro A m
  -- the record of the outer where-block is `Rec_s`, by (NR)
  have hFo : LEqv (whFix (leaves L') fun _ p =>
        (((s.back : LSubst S Γ _ _).wk (B := A) p).lren (Ren.appR (leaves L'))).tr)
      (LSubst.tr s.back).wk := by
    rw [← LSubst.tr_wk]
    exact (LEqv.whFix_congr fun _ p => tr_lren _ _).trans (LEqv.whFix_nr _)
  -- the record of the inner where-block
  have hFi := LEqv.proof_whFix_back_fix (K := leaves L) (t.wk (B := A))
    (LSubst.wk (B := A) t.back) (fun A' m' => by
      have e := (iht m').wk (B := A)
      simpa only [LSubst.wk, LTm.wk, LTm.ren, tr_ren, ren_ssubst, flat_ren, leaf_ren] using e)
  -- the exits of the fix
  have hs : LEqv ((((unflat L').ssubst (rstr Ren.appL .stoup)).ssubst
        (cat (leaves L') .stoup (whFix (leaves L') fun _ p =>
          (((s.back : LSubst S Γ _ _).wk (B := A) p).lren (Ren.appR (leaves L'))).tr))).ssubst
        (flat L)) s.wk := by
    simp only [LTm.ssubst_ssubst, rstr_ssubst, cat_ssubst, LTm.stoup_ssubst]
    refine (LEqv.ssubst_right _ ((LEqv.rstr_appL_cat _ _).trans
      ((hFo.ssubst_left _).trans ihs.proof_rcd_wk))).trans ?_
    rw [← LTm.ssubst_ssubst]
    exact (LEqv.unflat_flat L').ssubst_left _
  have hin : LEqv (Rgn.wh (leaves M) (.br m.appL (.var .z)) fun _ m' =>
        ((LSubst.wk (B := A) t.back) m').lren
          (Ren.appLift (leaves M) (Ren.appL (K := leaves L)))).tr
      (app (leaf m (fix ((unflat L').ssubst (rstr Ren.appL .stoup)) t.wk)) (.var .z)) := by
    refine (tr_wh _ _ _).trans ?_
    simp only [Rgn.tr, LTm.ssubst, proj_ssubst]
    exact LEqv.app_congr ((LEqv.proj_cat_appL m _ _).trans
      ((LEqv.proj_congr m hFi).trans (LEqv.proj_flat_ssubst m _))) (.refl _)
  have h1 : LEqv ((backFix s.back t.back m).tr.ssubst (flat L))
      (((app (leaf m (fix ((unflat L').ssubst (rstr Ren.appL .stoup)) t.wk))
        (.var .z)).ssubst (cat (leaves L') .stoup (whFix (leaves L') fun _ p =>
          (((s.back : LSubst S Γ _ _).wk (B := A) p).lren (Ren.appR (leaves L'))).tr))).ssubst
        (flat L)) :=
    ((tr_wh (leaves L') _ _).trans (hin.ssubst_left _)).ssubst_left (flat L)
  simp only [LTm.ssubst, leaf_ssubst] at h1
  refine (LEqv.lam_congr (h1.trans (LEqv.app_congr
    (LEqv.leaf_congr m (LEqv.fix_congr hs (.refl _))) (.refl _)))).trans ?_
  have e := LEqv.arr_eta (leaf m (fix s t))
  simpa only [LTm.wk, leaf_ren, LTm.ren] using e

theorem proof_back_round {Γ : Ctx S} {L : S.LTy} {P : S.CTy} (u : LTm S Γ L P) : Round P u u.back := by
  induction u with
  | stoup =>
      intro A m
      refine (LEqv.lam_congr (LEqv.app_congr ?_ (.refl _))).trans (LEqv.arr_eta _)
      rw [proj_ssubst, LTm.stoup_ssubst, LTm.wk, leaf_ren]
      exact LEqv.proj_flat m
  | fst t ih =>
      intro A m
      have e := ih (Var.appR _ m)
      rwa [leaf_appR] at e
  | snd t ih =>
      intro A m
      have e := ih m.appL
      rwa [leaf_appL] at e
  | @pair Γ L M₁ M₂ t s iht ihs =>
      intro A m
      refine Var.appCases (leaves M₂)
        (motive := fun m => LEqv (.lam (((pair t s).back m).tr.ssubst (flat L)))
          (leaf (M := .prod M₁ M₂) m (pair t s))) (fun y => ?_) (fun y => ?_) m
      · rw [proof_back_pair_appL, leaf_appL]
        exact (ihs y).trans (LEqv.leaf_congr y (LEqv.snd_pair _ _)).symm
      · rw [proof_back_pair_appR, leaf_appR]
        exact (iht y).trans (LEqv.leaf_congr y (LEqv.fst_pair _ _)).symm
  | top => intro A m; exact nomatch m
  | lam r ih =>
      intro A m
      cases m with
      | z => exact LEqv.lam_congr ih
      | s x => exact nomatch x
  | fix s t ihs iht => exact proof_round_fix s t ihs iht
  | app t v ih =>
      show LEqv (((t.back .z).subst₁ v).tr.ssubst (flat _)) (app t v)
      refine ((tr_subst₁ _ v).ssubst_left _).trans ?_
      rw [proof_subst₁_ssubst_flat]
      exact (LEqv.arr_beta _ v).symm.trans (LEqv.app_congr (ih .z) (.refl _))
  | let_ v r ih =>
      show LEqv ((v.C r.back.tr).ssubst (flat _)) (let_ v r)
      refine ((C_pure v _).ssubst_left _).trans ?_
      rw [proof_subst₁_ssubst_flat]
      exact (LEqv.subst₁ ih (.refl v)).trans (LEqv.let_beta v r).symm
  | op f v r ih =>
      show LEqv (((Tm.eop f v.up).C r.back.tr).ssubst (flat _)) (op f v r)
      have h : LEqv ((Tm.eop f v.up).C r.back.tr) (op f v r.back.tr) := by
        have e := Cren_up_pure (ε := .imp) v (Ren.id _) (LTm.op f (.var .z) r.back.tr.wk₁)
        rwa [op_wk₁_subst₁, Tm.ren_id] at e
      refine (h.ssubst_left _).trans ?_
      simp only [LTm.ssubst, flat_wk]
      exact LEqv.op_congr f (.refl _) ih
  | letpair v r ih =>
      show LEqv ((v.C (.letpair (.var .z) (r.back.tr.ren Ren.wk.lift.lift))).ssubst (flat _))
        (letpair v r)
      have h := C_pure v (LTm.letpair (.var .z) (r.back.tr.ren Ren.wk.lift.lift))
      rw [letpair_wk_subst₁] at h
      refine (h.ssubst_left _).trans ?_
      simp only [LTm.ssubst, flat_wk]
      exact LEqv.letpair_congr (.refl _) ih
  | case v r₁ r₂ ih₁ ih₂ =>
      show LEqv ((v.C (.case (.var .z) (r₁.back.tr.ren Ren.wk.lift)
        (r₂.back.tr.ren Ren.wk.lift))).ssubst (flat _)) (case v r₁ r₂)
      have h := C_pure v (LTm.case (.var .z) r₁.back.tr.wk₁ r₂.back.tr.wk₁)
      rw [case_wk₁_subst₁] at h
      refine (h.ssubst_left _).trans ?_
      simp only [LTm.ssubst, flat_wk]
      exact LEqv.case_congr (.refl _) ih₁ ih₂
  | abort v => exact (tr_abort v).ssubst_left _
  | @slet Γ L M P t u iht ihu =>
      cases P with
      | reg =>
          show LEqv ((sletWh (leaves M) t.back u.back).tr.ssubst (flat L)) (slet t u)
          refine ((proof_tr_sletWh _ _).ssubst_left _).trans ?_
          rw [LTm.ssubst_ssubst]
          refine (LEqv.ssubst_right _ iht.proof_rcd).trans ?_
          rw [← LTm.ssubst_ssubst]
          exact (LEqv.ssubst_left ihu t).trans (LEqv.slet_beta t u).symm
      | lab M' =>
          intro A m
          show LEqv (.lam ((sletWh (leaves M) (LSubst.wk t.back) (u.back m)).tr.ssubst (flat L)))
            (leaf m (slet t u))
          refine LEqv.trans ?_ (LEqv.leaf_congr m (LEqv.slet_beta t u)).symm
          rw [← leaf_ssubst]
          refine LEqv.trans ?_ ((ihu m).ssubst_left t)
          simp only [LTm.ssubst]
          refine .lam_congr (((proof_tr_sletWh _ _).ssubst_left _).trans ?_)
          rw [LTm.ssubst_ssubst, LSubst.tr_wk, LTm.ssubst_ssubst]
          exact LEqv.ssubst_right _ iht.proof_rcd_wk

theorem proof_tr_back {L : S.LTy} (r : Reg S Γ L) : LEqv (r.backRgn.tr.ssubst (flat L)) r :=
  proof_back_round r

end LTm

theorem proof_leaves_lty : (K : Ctx S) → leaves (lty K) = K
  | [] => rfl
  | A :: K => congrArg (A :: ·) (proof_leaves_lty K)

theorem LTm.proof_leaf_lty {Γ : Ctx S} {L : S.LTy} : (K : Ctx S) → {A : S.Ty} →
    (x : Var (leaves (lty K)) A) → (t : Lbl S Γ L (lty K)) → leaf x t = proj (Ren.ofLty K x) t
  | [], _, x, _ => nomatch x
  | _ :: _, _, .z, _ => rfl
  | _ :: K, _, .s x, t => LTm.proof_leaf_lty K x (fst t)

theorem LTm.proof_flat_lty {Γ : Ctx S} (K : Ctx S) :
    (flat (lty K) : Lbl S Γ _ _) = rstr (Ren.ofLty K) stoup := by
  simp only [flat, rstr, LTm.proof_leaf_lty]

namespace Rgn

variable {Γ : Ctx S} {K : Ctx S}

theorem proof_back_tr (r : Rgn S Γ K) : Eqv (r.tr.backRgn.lren (Ren.ofLty K)) r := by
  refine (tr_lren _ _).trans ?_
  rw [← LTm.proof_flat_lty]
  exact LTm.proof_tr_back r.tr

theorem _root_.SSA.Ren.proof_appLift_id : (N : Ctx S) → Ren.appLift N (Ren.id K) = Ren.id (N ++ K)
  | [] => rfl
  | _ :: N => by
      funext A x
      cases x with
      | z => rfl
      | s x => simp only [Ren.appLift, Ren.proof_appLift_id N]; rfl

theorem proof_lren_id (r : Rgn S Γ K) : r.lren (Ren.id K) = r := by
  induction r with
  | br x a => rfl
  | let_ a r ih => simp only [lren, ih]
  | letpair e r ih => simp only [lren, ih]
  | case e r s ihr ihs => simp only [lren, ihr, ihs]
  | wh N r W ihr ihW => simp only [lren, Ren.proof_appLift_id, ihr, ihW]

theorem _root_.SSA.Var.proof_s_heq {K K' : Ctx S} {A B : S.Ty} (e : K' = K) {y : Var K' A}
    {y' : Var K A} (h : HEq y y') : HEq (Var.s (B := B) y) (Var.s (B := B) y') := by
  subst e; cases h; rfl

theorem _root_.SSA.Var.proof_z_heq {K K' : Ctx S} {A : S.Ty} (e : K' = K) :
    HEq (Var.z : Var (A :: K') A) (Var.z : Var (A :: K) A) := by
  subst e; rfl

theorem _root_.SSA.Ren.proof_ofLty_heq : (K : Ctx S) → ∀ ⦃A : S.Ty⦄ (x : Var (leaves (lty K)) A),
    HEq (Ren.ofLty K x) x
  | [], _, x => nomatch x
  | _ :: K, _, .z => (Var.proof_z_heq (proof_leaves_lty K)).symm
  | _ :: K, _, .s x => (Var.proof_s_heq (proof_leaves_lty K) (Ren.proof_ofLty_heq K x).symm).symm

theorem proof_back_tr' (r : Rgn S Γ K) : Eqv (proof_leaves_lty K ▸ r.tr.backRgn) r := by
  have h : ∀ (K' : Ctx S) (e : K' = K) (ρ : Ren K' K) (_ : ∀ ⦃A : S.Ty⦄ (x : Var K' A),
      HEq (ρ x) x) (q : Rgn S Γ K'), e ▸ q = q.lren ρ := by
    intro K' e ρ hρ q
    subst e
    have : ρ = Ren.id _ := by funext A x; exact eq_of_heq (hρ x)
    subst this
    exact (proof_lren_id q).symm
  rw [h _ (proof_leaves_lty K) (Ren.ofLty K) (Ren.proof_ofLty_heq K)]
  exact proof_back_tr r

end Rgn

end SSA
