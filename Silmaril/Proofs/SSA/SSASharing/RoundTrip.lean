module

public import Silmaril.SSA.Krishnaswami.Iter.Derived.Thms
public import Silmaril.SSA.Krishnaswami.Trans.RoundTripLab.Thms
public import Silmaril.Proofs.SSA.SSASharing.Normalize

/-! Correctness through Neel Krishnaswami's erasure and dispatch round trip. -/

public section

namespace SSA.Sharing.Proofs

open SSA.Ord LTm Tm

variable {S : Sig} {Γ K : Ctx S} {L M L₀ : S.LTy} {P : S.CTy}

theorem lower_eqv (u : LTm S Γ L P) : Eqv (lower u) u.D := by
  induction u with
  | stoup | top | abort => exact .refl _
  | fst _ h => exact (Eqv.let_congr_right _ h.wk₁).trans (.let_inl_var _)
  | snd _ h => exact (Eqv.let_congr_right _ h.wk₁).trans (.let_inr_var _)
  | pair _ _ h g => exact .case_congr_right _ h.wk₁ g.wk₁
  | lam _ h => exact h
  | fix _ _ h g => exact .let_congr (.iter_congr_right _ g.wk₁) h.wk₁
  | app _ v h => exact (Eqv.let_congr_right _ h).trans (.let_beta v _)
  | let_ _ _ h | op _ _ _ h => exact .let_congr_right _ h
  | letpair _ _ h => exact .letpair_congr_right _ h
  | case _ _ _ h g => exact .case_congr_right _ h g
  | @slet _ _ _ P _ _ h g =>
    cases P with
    | lab _ => exact .let_congr g h.wk₁
    | reg => exact .let_congr g h

private theorem tr_case_var {A B : S.Ty}
    (r : ARgn S (A :: .sum A B :: Γ) K) (s : ARgn S (B :: .sum A B :: Γ) K) :
    (ARgn.case (.var .z) r s).rgn.tr = .case (.var .z) r.rgn.tr s.rgn.tr := by
  simp only [ARgn.rgn, Val.tm, Rgn.tr, Tm.C]
  cren_eq

/-- It suffices to know where each leaf goes. The invariant is stable
under both recursive changes of label context and weakening of values. -/
private theorem tr_route_aux (L : S.LTy) (κ : Ren (leaves L) K)
    (θ : Lbl S Γ L₀ (lty K)) (t : Lbl S Γ L₀ L)
    (h : ∀ ⦃A⦄ (m : Var (leaves L) A), LEqv (proj (κ m) θ) (leaf m t)) :
    LEqv ((route L κ).rgn.tr.ssubst θ.wk) (dispatch L (.var .z) t.wk) := by
  induction L generalizing Γ with
  | arr A =>
    simp only [route, ARgn.rgn, Val.tm, Rgn.tr, LTm.ssubst, proj_ssubst, dispatch]
    refine .app_congr ?_ (.refl _)
    simpa only [LTm.wk, proj_ren, leaf] using (h .z).wk (B := A)
  | top =>
    exact (Rgn.tr_abort (.var .z)).ssubst_left θ.wk
  | prod L M ihL ihM =>
    simp only [route, tr_case_var, LTm.ssubst, dispatch]
    refine .case_congr (.refl _) (ihL _ _ (.fst t.wk) ?_) (ihM _ _ (.snd t.wk) ?_)
    · intro A m
      simpa only [LTm.wk, proj_ren, leaf_appR, leaf_ren, LTm.ren, Ren.comp, Ren.appR] using
        (h (Var.appR (leaves M) m)).wk (B := .sum L.erase M.erase)
    · intro A m
      simpa only [LTm.wk, proj_ren, leaf_appL, leaf_ren, LTm.ren, Ren.comp, Ren.appL] using
        (h m.appL).wk (B := .sum L.erase M.erase)

theorem tr_route (L : S.LTy) :
    LEqv ((route (Γ := Γ) L (Ren.id _)).rgn.tr.ssubst (flat L))
      (dispatch L (.var .z) .stoup) := by
  simpa only [flat_wk, LTm.wk, LTm.ren, flat_ren] using
    tr_route_aux L (Ren.id _) (flat (Γ := Γ) L) .stoup (fun _ m => LEqv.proj_flat m)

private theorem tr_back_aux (u : LTm S Γ L P) :
    LEqv ((back u).rgn.tr.ssubst (flat L)) (u.D.C (dispatch L (.var .z) .stoup)) := by
  refine ((tr_bind (lower u) (Ren.id _) _).ssubst_left _).trans ?_
  rw [Cren_ssubst, flat_wk]
  exact (Cren_congr _ _ (tr_route L)).trans (C_eqv (lower_eqv u) _)

theorem tr_back (r : Reg S Γ L) : LEqv ((back r).rgn.tr.ssubst (flat L)) r :=
  (tr_back_aux r).trans (RoundTrip.C_D_dispatch r)

theorem tr_back_lab (t : Lbl S Γ L M) :
    LEqv ((back t).rgn.tr.ssubst (flat L)) (dispatch M (.var .z) t.wk) := by
  refine (tr_back_aux t).trans ?_
  simpa only [LTm.wk₁, dispatch_ren, LTm.ren, Tm.ren, Ren.lift] using
    RoundTrip.C_D_dispatch_lab t

theorem back_tr (r : Rgn S Γ K) : Rgn.Eqv ((back r.tr).rgn.lren (Ren.ofLty K)) r := by
  refine (Rgn.tr_lren _ _).trans ?_
  rw [← flat_lty]
  exact tr_back r.tr

/-- Cancel the interface conversion, using its inverse on stoups. -/
theorem cancel_flat {u v : LTm S Γ (lty (leaves L)) P}
    (h : LEqv (u.ssubst (flat L)) (v.ssubst (flat L))) : LEqv u v := by
  have g := h.ssubst_left (unflat L)
  rw [ssubst_ssubst, ssubst_ssubst] at g
  have e (x : LTm S Γ (lty (leaves L)) P) :=
    (LEqv.ssubst_right x (LEqv.flat_unflat L)).trans (.of_eq (ssubst_stoup x))
  exact (e u).symm.trans (g.trans (e v))

end SSA.Sharing.Proofs
