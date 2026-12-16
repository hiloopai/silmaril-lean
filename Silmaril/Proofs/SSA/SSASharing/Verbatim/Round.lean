module

public import Silmaril.SSA.SSASharing.Verbatim.Defs

/-! Cancel the intermediate weakenings in CPS before comparing lexical syntax. -/

public section

namespace SSA.Sharing.Verbatim.Proofs

variable {S : Sig} {Γ K L : Ctx S} {A : S.Ty}

private theorem back_proj (x : Var K A) (t : Lbl S Γ (lty L) (lty K)) :
    (LTm.proj x t).fam .z = t.fam (Ren.toLty K x) := by
  induction x with
  | z => rfl
  | s x ih => exact ih (.fst t)

private theorem round_br (ℓ : Var L A) (v : Tm S .pure Γ A) :
    round (.br ℓ v) = .br ℓ v := by
  change (((LTm.proj ℓ .stoup).fam .z).subst₁ v).lren (Ren.ofLty L) = _
  rw [back_proj]
  simp [LTm.fam, LTm.back, Rgn.subst₁, Rgn.subst, Tm.subst, Rgn.lren, Subst.cons, Ren.ofLty_toLty]

private theorem renL_id_wk : Subst.renL (Ren.wk (A := A)) (Subst.id (A :: Γ)) = Subst.wk := rfl

theorem round_eq {r : Rgn S Γ L} (hr : Kept r) : round r = r := by
  induction hr with
  | br ℓ v => exact round_br ℓ v
  | _ =>
    simp_all [round, Rgn.tr, Tm.C, Tm.Cren, LTm.subst₁, LTm.subst, Tm.subst, LTm.backRgn, LTm.back,
      LTm.wk₁, LTm.subst_ren, ← Subst.lift_renL, Subst.renL_wk_cons, Subst.lift_id, Rgn.lren,
      Subst.cons, Subst.id, Tm.up, Subst.renL_comp, renL_id_wk, SubstAlg.wk_comp_cons,
      LTm.subst_subst, ← Subst.lift_comp]

theorem round_unit (S : Sig) : round (bindUnit S) = .br .z .unit := by
  rw [← round_br (L := [.unit]) (Γ := []) .z .unit]
  simp [round, bindUnit, Rgn.tr, Tm.C, Tm.Cren, LTm.subst₁, LTm.subst, Tm.subst,
    LTm.proj, Subst.cons]

theorem round_abort {ε : Eff} (x : Var Γ .zero) (r : Rgn S (A :: Γ) L) :
    round (.let_ (ε := ε) (.abort (.var x)) r) = Rgn.abort (.var x) := by
  simp [round, Rgn.tr, Tm.C, Tm.Cren, LTm.subst₁, LTm.subst, Tm.subst, LTm.backRgn,
    LTm.back, Subst.cons, Rgn.lren, Rgn.abort]
  refine ⟨rfl, ?_⟩
  funext B y
  rw [Ren.appLift_appL]

end SSA.Sharing.Verbatim.Proofs
