module

public import Silmaril.SSA.UnboundedRemoval.Defs
import Silmaril.SSA.ConcurrentSyntax.Thms
import Silmaril.SSA.ThreadLaws.Commute.Thms

/-! # Keep the precise removal in the parent -/

public section
noncomputable section

namespace SSA.UnboundedRemoval.Proofs

open Ref SSA.Std HavocDerivations
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]
local notation "T" => thr 𝔸
local notation "D" => CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)
variable {Γ : Ctx sig} {k : sig.LTy} {L : LTyR (thr 𝔸).parts Γ k}
  {Q : Assn (model 𝔸) Γ} {F : CAssn (thr 𝔸) Γ} {ε : Fx}

variable {s t : CTm (thr 𝔸) Γ k .reg}

theorem closed : CLaw.SubstClosed (eff 𝔸) (ax 𝔸) :=
  CLaw.substClosed ax_substClosed

theorem wk_sub {A : sig.Ty} (u : CTm T Γ k .reg) (e : Tm sig .pure Γ A) :
    u.wk.subst₁ e = u := by
  rw [CTm.subst₁, CTm.wk_eq_subst, CTm.subst_subst, Subst.wk_comp_cons,
    ConcurrentSyntax.subst_id]

theorem wk_lift {A B : sig.Ty} (u : CTm T Γ k .reg) :
    (u.wk (A := A)).ren (Ren.wk (A := B)).lift = (u.wk (A := B)).wk := by
  rw [← CTm.subst_ofRen, ← Subst.lift_ofRen, CTm.subst_wk, ← CTm.wk_eq_subst]

theorem lift_pred {A B : sig.Ty} (q : Assn (model 𝔸) Γ) :
    (q.wk (A := A)).ren (Ren.wk (A := B)).lift = (q.wk (A := B)).wk := by
  rw [← Assn.substS_ofRen, ← Subst.lift_ofRen, Assn.substS_wk,
    Assn.substS_ofRen, ← Assn.wk_eq_ren]

theorem remove_wk {A : sig.Ty} : (remove Q s).wk (A := A) = remove Q.wk s.wk := by
  change CTm.exhale .unit (Q.wk.ren Ren.wk.lift) (s.wk.ren Ren.wk.lift) = _
  rw [lift_pred, wk_lift]
  rfl

abbrev ret : CTm T Γ (.arr .unit) .reg := .app .stoup .unit

theorem ret_type (μ : Mode) (F : CAssn T Γ) :
    D (.reg μ (.arr .unit F.wk .none) ret F Fx.none) :=
  .app μ (.stoup μ) .unit (Fx.le_refl _)

theorem finish_type (h : D (.reg .part L s F ε)) :
    D (.reg .part L (.app (.lam s.wk) .unit) F Fx.none) := by
  have w := (CDer.subEffectReg .part h (Fx.le_none _)).wk_reg closed .unit
  exact .app .part (.lam .part w) .unit (Fx.le_refl _)

theorem finish (h : D (.reg .part L s F ε)) :
    D (.eqReg true L (.app (.lam s.wk) .unit) s F) := by
  have e := CDer.arrBeta (b := true) (finish_type h) ((wk_sub s .unit).symm ▸ h)
  rwa [wk_sub] at e

theorem remove_type {μ : Mode} (hd : PrecisePart Q) (h : D (.reg μ L s F ε)) :
    D (.reg μ L (remove Q s) ((liftA T Q).star F) Fx.none) := by
  have a := CDer.exhale (𝓔 := eff 𝔸) (L := L) (F := F) (ε := ε) μ .unit hd
    (.conseq μ (h.wk_reg closed .unit) fun _ _ z => z.1)
  exact .subEffectReg μ a (Fx.le_none _)

theorem remove_eq (hd : PrecisePart Q) (h : D (.eqReg true L s t F)) :
    D (.eqReg true L (remove Q s) (remove Q t) ((liftA T Q).star F)) :=
  .congExhale .unit hd ((h.wk_eqReg closed .unit).eqConseq fun _ _ z => z.1)

theorem cut_remove (hd : PrecisePart Q) (h : D (.reg .part L s F ε)) :
    D (.eqReg true L (before (remove Q ret) s) (remove Q s) ((liftA T Q).star F)) := by
  have w := (CDer.subEffectReg .part h (Fx.le_none _)).wk_reg closed .unit
  have c := CDer.sletReg .part (.lam (L := L) .part w) (remove_type hd (ret_type .part F))
  have eq := remove_eq hd (finish h)
  have j : (remove Q ret).ssubst (.lam s.wk) = remove Q (.app (.lam s.wk) .unit) := by
    simp only [remove, CTm.ssubst, ← CTm.ssubst_wk, ret]
  have d := remove_type hd (finish_type h)
  have b := CDer.stoupBetaReg (b := true) c (j.symm ▸ d)
  rw [j] at b
  exact b.transReg eq

variable {P R : FmlIn (thr 𝔸) Γ} {c : CTm (thr 𝔸) Γ (.arr .unit) .reg} {δ : Fx}

theorem transfer (hd : PrecisePart Q) (hl : c.Local)
    (hc : D (.reg .tot (.arr .unit R.wk.assn Fx.none) c P.assn δ))
    (h : D (.reg .part L s (R.assn.star F) ε)) :
    D (.eqReg true L (remove Q (before c s)) (before c (remove Q s))
      ((liftA T Q).star (P.assn.star F))) := by
  have w := (CDer.subEffectReg .part h (Fx.le_none _)).wk_reg closed .unit
  have hr : D (.reg .part (L.wk (A := .unit)) s.wk (R.wk.assn.star F.wk) Fx.none) := by
    rw [Std.assn_wk]
    exact w
  have m := Silmaril.SSA.ThreadLaws.Commute.derive (P := P) (Q := R) (L := L) closed
    (fun γ => thr_precise (P.at γ)) hc (remove_type hd (ret_type .tot F)) hr hl trivial
  have ident : (before c s).wk (A := .unit) = before c.wk s.wk := by
    change CTm.slet (.lam (s.wk.ren Ren.wk.lift)) c.wk = _
    rw [wk_lift]
    rfl
  change D (.eqReg true L (before c (before (remove Q ret) s))
    (.slet (.lam (before c.wk s.wk)) (remove Q ret)) _) at m
  rw [← ident] at m
  rw [Std.assn_wk R] at hc
  have child := CDer.forgetReg hc
  have a := cut_remove hd h
  rw [star_left_comm] at a
  have b := CDer.congSletReg (CDer.congLam (L := L) Fx.none (a.wk_eqReg closed .unit))
    (.reflReg (.frameReg .part child ((liftA T Q).star F)))
  have cs := CDer.sletReg .part (.lam (L := L) .part w) (.frameReg .part child F)
  have e := cut_remove hd cs
  rw [star_left_comm] at m b
  exact e.symmReg.transReg (m.symmReg.transReg b)

end SSA.UnboundedRemoval.Proofs
