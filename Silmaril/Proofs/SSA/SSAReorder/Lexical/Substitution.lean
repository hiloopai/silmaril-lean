module

public import Silmaril.SSA.SSAReorder.Lexical.Defs

/-! Specializing Krishnaswami's (E2b) and (Fuse b). -/

public section

namespace SSA.Rgn.Proofs

open LTm

variable {S : Sig} {Γ K K' L M N : Ctx S}

private theorem ofRen_wk {B : S.Ty} (ρ : Ren K K') :
    (LSubst.ofRen (Γ := Γ) ρ).wk (B := B) = LSubst.ofRen ρ := rfl

private theorem ofRen_up (ρ : Ren K K') :
    (LSubst.ofRen (Γ := Γ) ρ).up N = LSubst.ofRen (Ren.appLift N ρ) := by
  funext A x
  refine Var.appCases N (motive := fun x =>
    (LSubst.ofRen (Γ := Γ) ρ).up N x = LSubst.ofRen (Ren.appLift N ρ) x) ?_ ?_ x
  · intro y
    simp only [LSubst.up, Var.appCases_appL, LSubst.ofRen, Ren.appLift_appL]
  · intro y
    simp only [LSubst.up, Var.appCases_appR, LSubst.ofRen, Ren.appLift_appR, lren, Ren.appR]

/-- Forwarding substitutions act as renamings even under recursive where-blocks. -/
theorem lsubst_ofRen (r : Rgn S Γ K) (ρ : Ren K K') :
    r.lsubst (LSubst.ofRen ρ) = r.lren ρ := by
  induction r generalizing K' with
  | br x a => simp only [lsubst, LSubst.ofRen, subst₁, Rgn.subst, Tm.subst, Subst.cons,
      Tm.up_pure, lren]
  | let_ a r ih => simp only [lsubst, ofRen_wk, ih, lren]
  | letpair a r ih => simp only [lsubst, ofRen_wk, ih, lren]
  | case a r s ihr ihs => simp only [lsubst, ofRen_wk, ihr, ihs, lren]
  | wh N r W ihr ihW => simp only [lsubst, ofRen_up, ofRen_wk, ihr, ihW, lren]

/-- Eta for each forwarded branch identifies the substitution record with restriction. -/
theorem tr_ofRen (ρ : Ren K K') :
    LEqv (LSubst.ofRen (Γ := Γ) ρ).tr (rstr ρ .stoup) := by
  refine LEqv.rcd_congr K fun A x => ?_
  have h := LEqv.arr_eta (proj (ρ x) (.stoup : Lbl S Γ (lty K') _))
  simpa only [LSubst.ofRen, Rgn.tr, LTm.wk, proj_ren, LTm.ren] using h

/-- (E2c) as a specialization of (E2b). -/
theorem tr_lren_of_lsubst (r : Rgn S Γ K) (ρ : Ren K K') :
    LEqv (r.lren ρ).tr (r.tr.ssubst (rstr ρ .stoup)) := by
  rw [← lsubst_ofRen r ρ]
  exact (tr_lsubst r _).trans (LEqv.ssubst_right _ (tr_ofRen ρ))

/-- (Fuse b′) Only the distinguished block encloses the group N.
The types of r, W and U enforce the non-jump and parameter freshness conditions. -/
theorem wh_fuse_b' {B : S.Ty} (r : Rgn S Γ ((B :: M) ++ L))
    (s : Rgn S (B :: Γ) (N ++ ((B :: M) ++ L)))
    (W : ∀ ⦃A : S.Ty⦄, Var M A → Rgn S (A :: Γ) ((B :: M) ++ L))
    (U : Blocks S Γ ((B :: M) ++ L) N) :
    Eqv (wh (B :: M) r (consBlocks (wh N s fun _ y => (U y).ren Ren.wk.lift) W))
      (wh (N ++ (B :: M)) ((r.lren (Ren.appR N)).lren (Ren.assocInv N))
        (catBlocks (consBlocks s fun _ x => (W x).lren (Ren.appR N)) U)) := by
  refine (Eqv.wh_congr (Eqv.refl _) ?_).trans
    (wh_fuse_b r (consBlocks s fun _ x => (W x).lren (Ren.appR N)) U)
  intro A x
  cases x with
  | z => exact Eqv.refl _
  | s y => exact (wh_dead (W y) _).symm

end SSA.Rgn.Proofs
