module

public import Silmaril.SSA.SSASharing.Defs

/-!
The new case argument uses a nonrecursive where-block. The other cases
and the normalization proof adapt Neel Krishnaswami's `Ord/Strict.lean`
using his public renaming, CPS and loop laws.
-/

public section

namespace SSA.Sharing.Proofs

open SSA.Ord LTm Tm

variable {S : Sig} {Γ Δ K : Ctx S} {A : S.Ty}

theorem join_rgn (r : ARgn S (A :: Γ) K) (b : ARgn S Γ [A]) :
    (join r b).rgn = Rgn.sletWh [A] (Rgn.single r.rgn) b.rgn := by
  simp only [join, ARgn.rgn, ARgn.rgn_lren, Rgn.sletWh]
  congr 1
  funext B x
  cases x with
  | z => exact ARgn.rgn_lren _ _
  | s x => exact nomatch x

/-- Returning to the unique new label is the supplied continuation. -/
private theorem tr_join {ε : Eff} (a : Tm S ε Γ A) (ρ : Ren Γ Δ)
    (r : ARgn S (A :: Δ) K) (b : ARgn S Δ [A])
    (h : LEqv b.rgn.tr (a.Cren ρ jump.rgn.tr)) :
    LEqv (join r b).rgn.tr (a.Cren ρ r.rgn.tr) := by
  rw [join_rgn]
  refine (Rgn.tr_sletWh _ _).trans ((h.ssubst_left _).trans ?_)
  rw [Tm.Cren_ssubst]
  apply Tm.Cren_congr
  change LEqv (.app (.snd (.pair .top (.lam r.rgn.tr.wk₁))) (.var .z)) r.rgn.tr
  exact (LEqv.app_congr (.snd_pair _ _) (.refl _)).trans
    ((LEqv.arr_beta _ _).trans (.of_eq (LTm.wk₁_subst₁_var _)))

local macro "anf_eq" : tactic =>
  `(tactic| ((try simp only [ARgn.rgn, Val.tm, Rgn.tr, Tm.C, Tm.up, ARgn.rgn_ren, ARgn.rgn_lren,
      Rgn.tr_ren]); (try cren_simp); ren_congr))

theorem tr_bind : {ε : Eff} → {Γ Δ : Ctx S} → {L : Ctx S} → {A : S.Ty} → (a : Tm S ε Γ A) →
    (ρ : Ren Γ Δ) → (r : ARgn S (A :: Δ) L) → LEqv (bind a ρ r).rgn.tr (a.Cren ρ r.rgn.tr)
  | _, _, _, _, _, .var x, ρ, r => .of_eq (by simp only [bind]; anf_eq)
  | _, _, _, _, _, .pop p a, ρ, r => by
      simp only [bind, Tm.Cren]
      exact (tr_bind a ρ _).trans (Cren_congr a ρ (.of_eq (by anf_eq)))
  | _, _, _, _, _, .eop f a, ρ, r => by
      simp only [bind, Tm.Cren]
      exact (tr_bind a ρ _).trans (Cren_congr a ρ (.of_eq (by anf_eq)))
  | _, _, _, _, _, .let_ a b, ρ, r => by
      simp only [bind, Tm.Cren]
      exact (tr_bind a ρ _).trans
        (Cren_congr a ρ ((tr_bind b _ _).trans (.of_eq (by anf_eq))))
  | _, _, _, _, _, .unit, ρ, r => .of_eq (by simp only [bind]; anf_eq)
  | _, _, _, _, _, .pair a b, ρ, r => by
      simp only [bind, Tm.Cren]
      exact (tr_bind a ρ _).trans
        (Cren_congr a ρ ((tr_bind b _ _).trans (Cren_congr b _ (.of_eq (by anf_eq)))))
  | _, _, _, _, _, .letpair a b, ρ, r => by
      simp only [bind, Tm.Cren]
      refine (tr_bind a ρ _).trans (Cren_congr a ρ ?_)
      refine LEqv.trans (.of_eq (?_ : _ = LTm.letpair (.var .z)
          (bind b (ρ.comp Ren.wk).lift.lift
            (r.ren ((Ren.wk.comp Ren.wk).comp Ren.wk).lift)).rgn.tr))
        (.letpair_congr (.refl _) ((tr_bind b _ _).trans (.of_eq ?_)))
      · anf_eq
      · anf_eq
  | _, _, _, _, _, .inl a, ρ, r => by
      simp only [bind, Tm.Cren]
      exact (tr_bind a ρ _).trans (Cren_congr a ρ (.of_eq (by anf_eq)))
  | _, _, _, _, _, .inr a, ρ, r => by
      simp only [bind, Tm.Cren]
      exact (tr_bind a ρ _).trans (Cren_congr a ρ (.of_eq (by anf_eq)))
  | _, _, _, _, _, .case a b c, ρ, r => by
      simp only [bind]
      apply tr_join
      refine LEqv.trans ?_ (Cren_case a b c ρ _).symm
      refine (tr_bind a ρ _).trans (Cren_congr a ρ ?_)
      refine LEqv.trans (.of_eq (?_ : _ = LTm.case (.var .z)
          (bind b (ρ.comp Ren.wk).lift jump).rgn.tr
          (bind c (ρ.comp Ren.wk).lift jump).rgn.tr))
        (.case_congr (.refl _) (tr_bind b _ jump) (tr_bind c _ jump))
      anf_eq
  | _, _, _, _, _, .abort a, ρ, r => by
      simp only [bind, Tm.Cren]
      exact (tr_bind a ρ _).trans (Cren_congr a ρ (.of_eq (by anf_eq)))
  | _, _, _, _, L, .iter (A := A) a b, ρ, r => by
      simp only [bind]
      rw [Cren_iter]
      refine (tr_bind a ρ _).trans (Cren_congr a ρ ?_)
      rw [LTm.wk, Loop_ren]
      simp only [ARgn.rgn, Val.tm]
      refine wh_loop b _ _ _ _ ((tr_bind b _ _).trans (Cren_congr b _ ?_))
      refine LEqv.trans (.of_eq (?_ : _ = LTm.case (.var .z)
          ((r.rgn.ren ((Ren.wk.comp Ren.wk).comp Ren.wk).lift).lren (Ren.appR [A])).tr
          (.app (proj .z .stoup) (.var .z))))
        (.case_congr (.refl _) ((Rgn.tr_lren _ _).trans (.of_eq ?_)) (.refl _))
      · anf_eq
      · simp only [Rgn.tr_ren, LTm.ren_ren]
        ren_congr

theorem bindId_eqv {ε : Eff} {Γ : Ctx S} {L : Ctx S} {A : S.Ty} (a : Tm S ε Γ A)
    (r : ARgn S (A :: Γ) L) : Rgn.Eqv (bindId a r).rgn (.let_ a r.rgn) :=
  tr_bind a _ r

theorem normalize_eqv : {Γ L : Ctx S} → (r : Rgn S Γ L) → Rgn.Eqv (normalize r).rgn r
  | _, _, .br ℓ a => by
      refine (bindId_eqv a _).trans ((Rgn.let_beta a _).trans (.of_eq ?_))
      simp [ARgn.rgn, Val.tm, Rgn.subst, Tm.subst, Subst.cons]
  | _, _, .let_ a r => (bindId_eqv a _).trans (Rgn.Eqv.let_congr a (normalize_eqv r))
  | _, _, .letpair e r => by
      refine (bindId_eqv e _).trans (Rgn.Eqv.trans ?_ (Rgn.letpair_bind e r).symm)
      refine Rgn.Eqv.let_congr e ?_
      simp only [ARgn.rgn, Val.tm, ARgn.rgn_ren]
      exact Rgn.Eqv.trans (Rgn.Eqv.letpair_congr _ ((normalize_eqv r).ren _)) (LEqv.refl _)
  | _, _, .case e r s => by
      refine (bindId_eqv e _).trans (Rgn.Eqv.trans ?_ (Rgn.case_bind e r s).symm)
      refine Rgn.Eqv.let_congr e ?_
      simp only [ARgn.rgn, Val.tm, ARgn.rgn_ren]
      exact Rgn.Eqv.trans
        (Rgn.Eqv.case_congr _ ((normalize_eqv r).ren _) ((normalize_eqv s).ren _)) (LEqv.refl _)
  | _, _, .wh N r W => Rgn.Eqv.wh_congr (normalize_eqv r) fun _ x => normalize_eqv (W x)

end SSA.Sharing.Proofs
