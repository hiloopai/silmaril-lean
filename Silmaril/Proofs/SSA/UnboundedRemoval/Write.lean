module

public import Silmaril.Proofs.SSA.UnboundedRemoval.Transfer

/-! # Exchange a changing write with an arbitrary precise removal -/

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

variable {s t : CTm (thr 𝔸) Γ k .reg} {x : Tm sig .pure Γ (.base .loc)}
  {v : Tm sig .pure Γ (.base .val)}

abbrev put (x : Tm sig .pure Γ (.base .loc)) (v : Tm sig .pure Γ (.base .val))
    (s : CTm T Γ k .reg) : CTm T Γ k .reg :=
  .op SEOp.write (.pair x v) s.wk

theorem put_type {μ : Mode} (h : D (.reg μ L s ((liftA T (pt x v)).star F) ε)) :
    D (.reg μ L (put x v s) ((liftA T (ptAny x)).star F) Fx.none) := by
  have w : D (.reg μ L.wk s.wk
      ((liftA T (((specs 𝔸).sp SEOp.write).postAt (.pair x v) .unit)).star F.wk) ε) := by
    rw [write_postAt]
    exact h.wk_reg closed .unit
  have a := CDer.op (Sg := specs 𝔸) (𝓔 := eff 𝔸) (L := L) (F := F) (ε := ε)
    (f := SEOp.write) μ (.pair x v) .unit w
  rw [write_preAt] at a
  exact .subEffectReg μ a (Fx.le_none _)

theorem put_eq (h : D (.eqReg true L s t ((liftA T (pt x v)).star F))) :
    D (.eqReg true L (put x v s) (put x v t) ((liftA T (ptAny x)).star F)) := by
  have w : D (.eqReg true L.wk s.wk t.wk
      ((liftA T (((specs 𝔸).sp SEOp.write).postAt (.pair x v) .unit)).star F.wk)) := by
    rw [write_postAt]
    exact h.wk_eqReg closed .unit
  have a := CDer.congOp (Sg := specs 𝔸) (L := L) (F := F) (f := SEOp.write) (.pair x v) .unit w
  rwa [write_preAt] at a

theorem before_type {R U : CAssn T Γ} {c : CTm T Γ (.arr .unit) .reg} {δ : Fx}
    (hc : D (.reg .tot (.arr .unit U.wk Fx.none) c R δ))
    (h : D (.reg .part L s (U.star F) ε)) :
    D (.reg .part L (before c s) (R.star F) δ) := by
  have w := (CDer.subEffectReg .part h (Fx.le_none _)).wk_reg closed .unit
  exact .sletReg .part (.lam .part w) (.frameReg .part (.forgetReg hc) F)

theorem put_total :
    D (.reg .tot (.arr .unit (liftA T (pt x v)).wk Fx.none)
      (put x v ret) (liftA T (ptAny x)) Fx.none) := by
  have h := put_type (F := .emp) (x := x) (v := v) (ret_type .tot ((liftA T (pt x v)).star .emp))
  rwa [star_emp, star_emp] at h

theorem cut_put (h : D (.reg .part L s ((liftA T (pt x v)).star F) ε)) :
    D (.eqReg true L (before (put x v ret) s) (put x v s) ((liftA T (ptAny x)).star F)) := by
  have j : (put x v ret).ssubst (.lam s.wk) = put x v (.app (.lam s.wk) .unit) := by
    simp only [put, CTm.ssubst, ← CTm.ssubst_wk, ret]
  have b := CDer.stoupBetaReg (b := true) (before_type put_total h)
    (j.symm ▸ put_type (finish_type h))
  rw [j] at b
  exact b.transReg (put_eq (finish h))

theorem put_remove (hd : PrecisePart Q) (h : D (.reg .part L s ((liftA T (pt x v)).star F) ε)) :
    D (.eqReg true L (remove Q (put x v s)) (put x v (remove Q s)) (input Q (ptAny x) F)) := by
  let P := (BodyIn.ptAny (𝔸 := 𝔸) x).fml 0
  let R := (BodyIn.pt (𝔸 := 𝔸) x v).fml 0
  have p : P.assn = liftA T (ptAny x) := fml_ptAny_assn x 0
  have r : R.assn = liftA T (pt x v) := fml_pt_assn x v 0
  have a : D (.reg .tot (.arr .unit R.wk.assn Fx.none) (put x v ret) P.assn Fx.none) := by
    rw [Std.assn_wk, p, r]
    exact put_total
  have m := transfer hd (c := put x v ret) trivial a (r.symm ▸ h)
  rw [p] at m
  have b := remove_type hd h
  rw [star_left_comm] at b
  have e := cut_put b
  rw [star_left_comm] at e
  exact (remove_eq hd (cut_put h)).symmReg.transReg (m.transReg e)

end SSA.UnboundedRemoval.Proofs
