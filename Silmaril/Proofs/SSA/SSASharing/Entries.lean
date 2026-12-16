module

public import Silmaril.Proofs.SSA.SSASharing.RoundTrip

/-! A binary tree of forwarding blocks realizes the leaves of a packed record. -/

public section

namespace SSA.Sharing.Proofs

open SSA.Ord LTm

variable {S : Sig} {Γ K : Ctx S} {L M T : S.LTy} {A : S.Ty}

private theorem pack_left (t : Lbl S Γ T (.prod L M)) :
    LEqv (.lam (.app (pack (.prod L M) t).wk (.inl (.var .z)))) (pack L (.fst t)) := by
  apply LEqv.lam_congr
  refine (LEqv.arr_beta _ _).trans ?_
  rw [← substTop_eq]
  exact RoundTrip.dispatch_inl t

private theorem pack_right (t : Lbl S Γ T (.prod L M)) :
    LEqv (.lam (.app (pack (.prod L M) t).wk (.inr (.var .z)))) (pack M (.snd t)) := by
  apply LEqv.lam_congr
  refine (LEqv.arr_beta _ _).trans ?_
  rw [← substTop_eq]
  exact RoundTrip.dispatch_inr t

/-- The forwarders implement the two projections of the target record. -/
private theorem tr_fork (i : Var K (.sum L.erase M.erase))
    (θ : Lbl S Γ T (lty K)) (t : Lbl S Γ T (.prod L M))
    (h : LEqv (proj i θ) (pack (.prod L M) t))
    (b : ARgn S Γ (L.erase :: M.erase :: K)) :
    LEqv ((fork i b).rgn.tr.ssubst θ)
      (b.rgn.tr.ssubst (.pair (.pair θ (pack M (.snd t))) (pack L (.fst t)))) := by
  let N := [L.erase, M.erase]
  let W : Rgn.LSubst S Γ N K := fun _ x => (forkBlocks i x).rgn
  have nr : LEqv (whFix N fun _ x => ((W x).lren (Ren.appR N)).tr) W.tr :=
    (LEqv.whFix_congr fun _ x => Rgn.tr_lren (W x) (Ren.appR N)).trans
      (LEqv.whFix_nr fun _ x => (W x).tr)
  simp only [fork, ARgn.rgn, ARgn.rgn_lren]
  refine (((Rgn.tr_wh _ _ _).trans (LEqv.ssubst_right _
    (LEqv.cat_congr N (.refl _) nr))).ssubst_left θ).trans ?_
  rw [ssubst_ssubst, cat_ssubst, stoup_ssubst]
  apply LEqv.ssubst_right
  let w := W.tr.ssubst θ
  have left : LEqv (snd w) (pack L (.fst t)) := by
    unfold w
    simp only [Rgn.LSubst.tr, rcd_ssubst]
    refine (LEqv.proj_rcd (.z : Var N _) _).trans ?_
    simp only [W, forkBlocks, ARgn.rgn, Val.tm, Rgn.tr, ssubst, proj_ssubst, LTm.wk, ← proj_ren]
    exact (LEqv.lam_congr (.app_congr h.wk (.refl _))).trans (pack_left t)
  have right : LEqv (snd (fst w)) (pack M (.snd t)) := by
    unfold w
    simp only [Rgn.LSubst.tr, rcd_ssubst]
    refine (LEqv.proj_rcd (.s .z : Var N _) _).trans ?_
    simp only [W, forkBlocks, ARgn.rgn, Val.tm, Rgn.tr, ssubst, proj_ssubst, LTm.wk, ← proj_ren]
    exact (LEqv.lam_congr (.app_congr h.wk (.refl _))).trans (pack_right t)
  exact .pair_congr (.pair_congr (.refl _) right) left

/-- While adding forwarders, preserve the interpretations of old labels.
For the new labels it suffices to match the projections of the record. -/
private theorem tr_withEntries (M : S.LTy) (i : Var K M.erase) (f : Client Γ K M)
    (θ : Lbl S Γ T (lty K)) (t : Lbl S Γ T M) (r : Reg S Γ T)
    (hi : LEqv (proj i θ) (pack M t))
    (hf : ∀ (J : Ctx S) (ρ : Ren K J) (μ : Ren (leaves M) J) (θ' : Lbl S Γ T (lty J)),
      (∀ ⦃B⦄ (x : Var K B), LEqv (proj (ρ x) θ') (proj x θ)) →
      (∀ ⦃B⦄ (m : Var (leaves M) B), LEqv (proj (μ m) θ') (leaf m t)) →
      LEqv ((f J ρ μ).rgn.tr.ssubst θ') r) :
    LEqv ((withEntries M i f).rgn.tr.ssubst θ) r := by
  induction M generalizing K with
  | arr A =>
    simp only [withEntries]
    refine hf _ _ _ θ (fun _ _ => .refl _) ?_
    intro B m
    cases m with
    | z => exact hi.trans (.arr_eta t)
    | s x => exact nomatch x
  | top =>
    simp only [withEntries]
    exact hf _ _ _ θ (fun _ _ => .refl _) (fun _ x => nomatch x)
  | prod L M ihL ihM =>
    simp only [withEntries]
    refine (tr_fork i θ t hi _).trans (ihL .z _ _ (.fst t) (.snd_pair _ _) ?_)
    intro J ρ μ θ₁ hold hleft
    have hr : LEqv (proj (ρ (.s .z)) θ₁) (pack M (.snd t)) :=
      (hold (.s .z)).trans ((LEqv.snd_congr (.fst_pair _ _)).trans (.snd_pair _ _))
    refine ihM _ _ θ₁ (.snd t) hr ?_
    intro J' σ ν θ₂ hold' hright
    refine hf J' _ _ θ₂ ?_ ?_
    · intro B x
      refine (hold' _).trans ((hold _).trans ?_)
      exact LEqv.proj_congr x ((LEqv.fst_congr (.fst_pair _ _)).trans (.fst_pair _ _))
    · intro B m
      refine Var.appCases (leaves M) (motive := fun m =>
        LEqv (proj (catCh ν (μ.comp σ) m) θ₂) (leaf (M := .prod L M) m t)) ?_ ?_ m
      · intro y
        rw [catCh_appL ν (μ.comp σ) y, leaf_appL]
        exact hright y
      · intro x
        rw [catCh_appR ν (μ.comp σ) x, leaf_appR]
        exact (hold' _).trans (hleft x)

theorem tr_link (q : ARgn S (M.erase :: Γ) K) (b : ARgn S Γ (leaves M))
    (θ : Lbl S Γ T (lty K)) (t : Lbl S Γ T M)
    (h : LEqv (q.rgn.tr.ssubst θ.wk) (dispatch M (.var .z) t.wk)) :
    LEqv ((link (M := M) q b).rgn.tr.ssubst θ) (b.rgn.tr.ssubst ((flat M).ssubst t)) := by
  rw [link, join_rgn]
  refine ((Rgn.tr_sletWh _ _).ssubst_left θ).trans ?_
  rw [ssubst_ssubst]
  refine tr_withEntries M .z _ _ t _ ?_ ?_
  · exact (LEqv.snd_pair _ _).trans (.lam_congr h)
  · intro J ρ μ θ' _ hm
    simp only [ARgn.rgn_lren]
    refine ((Rgn.tr_lren _ _).ssubst_left θ').trans ?_
    rw [ssubst_ssubst, rstr_ssubst, stoup_ssubst, flat_ssubst]
    exact LEqv.ssubst_right _ (LEqv.rcd_congr _ hm)

theorem tr_link_back (t : Lbl S Γ L M) (b : ARgn S Γ (leaves M)) :
    LEqv ((link (M := M) (back t) b).rgn.tr.ssubst (flat L))
      (b.rgn.tr.ssubst ((flat M).ssubst t)) := by
  apply tr_link
  rw [flat_wk]
  exact tr_back_lab t

theorem link_eqv (t : Lbl S Γ L M) (b : ARgn S Γ (leaves M)) :
    Rgn.Eqv (link (M := M) (back t) b).rgn (Rgn.sletWh (leaves M) t.fam b.rgn) := by
  apply cancel_flat
  refine (tr_link_back t b).trans (LEqv.symm ?_)
  refine ((Rgn.tr_sletWh _ _).ssubst_left _).trans ?_
  rw [ssubst_ssubst]
  exact LEqv.ssubst_right _ (tr_back_rcd t)

theorem tr_enter (t : Lbl S Γ L M) (m : Var (leaves M) A) :
    LEqv (.lam ((enter (M := M) (back t) m).rgn.tr.ssubst (flat L))) (leaf m t) := by
  unfold enter
  refine (LEqv.lam_congr (tr_link _ _ _ t.wk ?_)).trans ?_
  · rw [ARgn.rgn_ren, Rgn.tr_ren, flat_wk]
    simpa only [LTm.wk₁, ren_ssubst, flat_ren, dispatch_ren, Tm.ren, Ren.lift,
      wk_ren_lift] using (tr_back_lab t).wk₁ (B := A)
  · simp only [ARgn.rgn, Val.tm, Rgn.tr, ssubst, proj_ssubst]
    refine (LEqv.lam_congr (.app_congr (LEqv.proj_flat_ssubst _ _) (.refl _))).trans ?_
    rw [LTm.wk, ← leaf_ren]
    exact LEqv.arr_eta _

theorem enter_eqv (t : Lbl S Γ L M) (m : Var (leaves M) A) :
    Rgn.Eqv (enter (M := M) (back t) m).rgn (t.fam m) := by
  apply cancel_flat
  have h := (tr_enter t m).trans (tr_back_fam t m).symm
  have β (r : Reg S (A :: Γ) L) : LEqv (.app (LTm.lam r).wk (.var .z)) r :=
    (LEqv.arr_beta _ _).trans (.of_eq (wk₁_subst₁_var r))
  exact (β _).symm.trans ((LEqv.app_congr h.wk (.refl _)).trans (β _))

theorem link_normalize_eqv (t : Lbl S Γ L M) (b : Rgn S Γ (leaves M)) :
    Rgn.Eqv (link (M := M) (back t) (normalize b)).rgn (Rgn.sletWh (leaves M) t.fam b) := by
  refine (link_eqv t (normalize b)).trans ?_
  exact Rgn.Eqv.wh_congr ((normalize_eqv b).lren _) (fun _ _ => .refl _)

end SSA.Sharing.Proofs
