module

public import Silmaril.Proofs.SSA.UnboundedRemoval.Decode

/-! # Send a choice through a representable one-cell formula -/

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

local notation "B" => sig.etrg SEOp.ch
variable {u : Tm sig .pure Γ .unit} {r : CTm (thr 𝔸) (sig.etrg SEOp.ch :: Γ) k .reg}

abbrev send (x : Tm sig .pure Γ (.base .loc)) (u : Tm sig .pure Γ .unit)
    (s : CTm T Γ k .reg) : CTm T Γ k .reg :=
  .op SEOp.ch u (put x.wk encode s.wk)

theorem send_type {μ : Mode} (h : D (.reg μ L s ((liftA T (ptAny x)).star F) ε)) :
    D (.reg μ L (send x u s) ((liftA T (ptAny x)).star F) Fx.none) := by
  have a := h.wk_reg closed B
  change D (.reg μ L.wk (s.wk (A := B)) ((liftA T (ptAny x).wk).star F.wk) ε) at a
  rw [cell_wk] at a
  have c := put_type (v := encode) (CDer.conseq μ a forget_value)
  rw [← cell_wk] at c
  exact ch_type c

theorem send_eq (h : D (.eqReg true L s t ((liftA T (ptAny x)).star F))) :
    D (.eqReg true L (send x u s) (send x u t) ((liftA T (ptAny x)).star F)) := by
  have a := h.wk_eqReg closed B
  change D (.eqReg true L.wk (s.wk (A := B)) t.wk ((liftA T (ptAny x).wk).star F.wk)) at a
  rw [cell_wk] at a
  have c := put_eq (v := encode) (a.eqConseq forget_value)
  rw [← cell_wk] at c
  exact ch_eq c

theorem send_total :
    D (.reg .tot (.arr .unit (liftA T (ptAny x)).wk Fx.none)
      (send x u ret) (liftA T (ptAny x)) Fx.none) := by
  have h := send_type (x := x) (u := u) (F := .emp) (ret_type .tot ((liftA T (ptAny x)).star .emp))
  rwa [star_emp] at h

theorem cut_send (h : D (.reg .part L s ((liftA T (ptAny x)).star F) ε)) :
    D (.eqReg true L (before (send x u ret) s) (send x u s) ((liftA T (ptAny x)).star F)) := by
  have j : (send x u ret).ssubst (.lam s.wk) = send x u (.app (.lam s.wk) .unit) := by
    simp only [send, put, CTm.ssubst, ← CTm.ssubst_wk, ret]
  have b := CDer.stoupBetaReg (b := true) (before_type send_total h)
    (j.symm ▸ send_type (finish_type h))
  rw [j] at b
  exact b.transReg (send_eq (finish h))

theorem send_remove (hd : PrecisePart Q) (h : D (.reg .part L s ((liftA T (ptAny x)).star F) ε)) :
    D (.eqReg true L (remove Q (send x u s)) (send x u (remove Q s)) (input Q (ptAny x) F)) := by
  let P := (BodyIn.ptAny (𝔸 := 𝔸) x).fml 0
  have p : P.assn = liftA T (ptAny x) := fml_ptAny_assn x 0
  have a : D (.reg .tot (.arr .unit P.wk.assn Fx.none) (send x u ret) P.assn Fx.none) := by
    rw [Std.assn_wk, p]
    exact send_total
  have m := transfer hd (c := send x u ret) trivial a (p.symm ▸ h)
  rw [p] at m
  have b := remove_type hd h
  rw [star_left_comm] at b
  have e := cut_send (u := u) b
  rw [star_left_comm] at e
  exact (remove_eq hd (cut_send h)).symmReg.transReg (m.transReg e)

theorem received (h : D (.reg .part L.wk r F.wk ε)) :
    D (.eqReg true L.wk (put x.wk encode (receive x r).wk) (clear x.wk r)
      ((liftA T (ptAny x.wk)).star F.wk)) :=
  (put_eq (deliver h)).transReg (erase_write h)

theorem round_trip (h : D (.reg .part L.wk r F.wk ε)) :
    D (.eqReg true L (send x u (receive x r)) (clear x (.op SEOp.ch u r))
      ((liftA T (ptAny x)).star F)) := by
  have b := received (x := x) h
  rw [← cell_wk] at b
  exact (ch_eq (F := (liftA T (ptAny x)).star F) b).transReg (clear_choice h)

end SSA.UnboundedRemoval.Proofs
