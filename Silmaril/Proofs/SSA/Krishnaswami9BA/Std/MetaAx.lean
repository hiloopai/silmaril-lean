module

public import Silmaril.SSA.KrishnaswamiDec16.Std.MetaAx.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.MetaLaw.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.MetaThen.Thms
public import Silmaril.SSA.Krishnaswami9BA.Std.AxAgree.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/MetaAx.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Std

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ Δ : Ctx sigD16} {ξ : Comp Γ} {ζ : Comp Δ}

theorem proof_ax_frameClosed9BA : CAx9BA.FrameClosed (ax9BA 𝔸) := by
  intro Γ ξ l L r r' P F h
  cases h <;>
    (rule_by_tag SSA.Std.ax9BA <;> exact AssnD16.star_entails_star_top ‹_›)

theorem proof_ax_substClosed9BA : CAx9BA.SubstClosed (ax9BA 𝔸) := by
  intro Γ Δ ξ ζ l L r r' P σ h
  cases h
  case commute f g v u e e' r h =>
    simp only [CTm9BA.subst, CTm9BA.subst_ren_swap, MSubst.liftC_val, Tm.subst_wk]
    exact .commute f g _ _ (e.subst σ.all) (e'.subst σ.all) _
      (entails_substS_star_topD16 σ.all (by simp only [csubst]) h)
  case flipDiscard r =>
    simp only [CTm9BA.subst, CTm9BA.subst_wk]
    exact .flipDiscard _
  case flipSwap r r' =>
    simp only [CTm9BA.choice_subst]
    exact .flipSwap _ _
  case flipAssoc r₁ r₂ r₃ =>
    simp only [CTm9BA.choice_subst]
    exact .flipAssoc _ _ _
  case flipCommute g u r =>
    simp only [CTm9BA.subst, CTm9BA.subst_ren_swap, MSubst.liftC_val, Tm.subst_wk]
    exact .flipCommute g _ _
  all_goals
    simp only [CTm9BA.subst, CTm9BA.subst_wk, CTm9BA.subst_subst₁, tm_subst_pairD16,
      MSubst.liftC_val, Tm.subst_wk, Tm.subst_lift_z, csubst]
    rule_by_tag SSA.Std.ax9BA
  all_goals
    exact entails_substS_star_topD16 σ.all ((pt_substSD16 _ _ σ.all).trans
      (congrArg₂ ptD16 (Tm.subst_all_lg ..) (Tm.subst_all_lg ..))) ‹_›

end Std

end SSA
