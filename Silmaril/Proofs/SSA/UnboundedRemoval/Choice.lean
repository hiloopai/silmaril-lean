module

public import Silmaril.Proofs.SSA.UnboundedRemoval.Send

/-! # Cancel the scratch allocation on both sides of the choice equation -/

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

variable {s : CTm (thr 𝔸) Γ k .reg} {x : Tm sig .pure Γ (.base .loc)}

local notation "B" => sig.etrg SEOp.ch
variable {u : Tm sig .pure Γ .unit} {r : CTm (thr 𝔸) (sig.etrg SEOp.ch :: Γ) k .reg}

/-- In the second order the message has already been sent. Move
only the write back through the exhale before decoding it. -/
theorem delayed (hd : PrecisePart Q) (h : D (.reg .part L.wk r F.wk ε)) :
    D (.eqReg true L (send x u (remove Q (receive x r)))
      (clear x (.op SEOp.ch u (remove Q.wk r))) (input (ptAny x) Q F)) := by
  have hw : PrecisePart (Q.wk (A := B)) := fun γ => hd γ.1
  have a := (receive_type (x := x) h).wk_reg closed B
  change D (.reg .part L.wk ((receive x r).wk (A := B))
    ((liftA T (ptAny x).wk).star F.wk) Fx.none) at a
  rw [cell_wk] at a
  have e := put_remove hw (v := encode) (CDer.conseq .part a forget_value)
  have m := e.symmReg.transReg ((remove_eq hw (received h)).transReg (clear_remove hw h))
  rw [input_swap, ← cell_wk, ← remove_wk] at m
  have n := ch_eq (u := u) (F := input (ptAny x) Q F) m
  exact n.transReg (clear_choice (F := (liftA T Q).star F) (remove_type hw h))

theorem with_key (hd : PrecisePart Q) (h : D (.reg .part L.wk r F.wk ε)) :
    D (.eqReg true L (clear x (remove Q (.op SEOp.ch u r)))
      (clear x (.op SEOp.ch u (remove Q.wk r))) (input (ptAny x) Q F)) := by
  have e := (clear_remove (x := x) hd (ch_type (u := u) h)).symmReg
  have c := e.transReg ((remove_eq hd (round_trip h)).symmReg.transReg
    (send_remove hd (receive_type h)))
  rw [input_swap] at c
  exact c.transReg (delayed hd h)

theorem cancel (h : D (.reg .part L s F ε)) :
    D (.eqReg true L (.op SEOp.alloc (numT 0) (clear (.var .z) s.wk)) s F) := by
  have c := clear_type (x := .var .z) (h.wk_reg closed (.base .loc))
  have w : D (.reg .part L.wk (clear (.var .z) s.wk)
      ((liftA T (((specs 𝔸).sp SEOp.alloc).postAt (numT 0) .unit)).star F.wk) Fx.none) := by
    rw [alloc_postAt_num]
    exact .conseq .part c forget_value
  have a := CDer.op (Sg := specs 𝔸) (𝓔 := eff 𝔸) (L := L) (F := F) (ε := Fx.none)
    (f := SEOp.alloc) .part (numT 0) .unit w
  rw [alloc_preAt, liftA_emp, emp_star] at a
  exact CDer.law' (.ax (.allocFree (numT 0) s)) a h

private theorem remove_ren {Δ : Ctx sig} (ρ : Ren Γ Δ) :
    (remove Q s).ren ρ = remove (Q.ren ρ) (s.ren ρ) := by
  change CTm.exhale .unit (Q.wk.ren ρ.lift) (s.wk.ren ρ.lift) = _
  rw [← Assn.substS_ofRen, ← CTm.subst_ofRen, ← Subst.lift_ofRen, Assn.substS_wk,
    CTm.subst_wk, Assn.substS_ofRen, CTm.subst_ofRen]
  rfl

private theorem under_key (h : D (.reg .part L.wk r F.wk ε)) :
    D (.reg .part (L.wk (A := sig.etrg SEOp.alloc)).wk (r.ren Ren.wk.lift) F.wk.wk ε) := by
  have a := h.ren closed (Ren.wk (A := sig.etrg SEOp.alloc)).lift
  change D (.reg .part (L.wk.ren Ren.wk.lift) (r.ren (Ren.wk (A := sig.etrg SEOp.alloc)).lift)
    (F.wk.ren Ren.wk.lift) ε) at a
  rwa [← LTyR.substS_ofRen, ← Assn.substS_ofRen, ← Subst.lift_ofRen, LTyR.substS_wk,
    Assn.substS_wk, LTyR.substS_ofRen, Assn.substS_ofRen, ← LTyR.wk_eq_ren, ← Assn.wk_eq_ren] at a

theorem choice (hd : PrecisePart Q) (h : D (.reg .part L.wk r F.wk ε)) :
    D (.eqReg true L (remove Q (.op SEOp.ch u r)) (.op SEOp.ch u (remove Q.wk r))
      ((liftA T Q).star F)) := by
  let lhs := remove Q (.op SEOp.ch u r)
  let rhs := CTm.op SEOp.ch u (remove Q.wk r)
  have hw : PrecisePart (Q.wk (A := sig.etrg SEOp.alloc)) := fun γ => hd γ.1
  have e := with_key (x := .var .z) (u := u.wk) hw (under_key h)
  have l : lhs.wk (A := sig.etrg SEOp.alloc) = remove Q.wk (.op SEOp.ch u.wk (r.ren Ren.wk.lift)) := by
    rw [show lhs = remove Q _ from rfl, remove_wk]
    rfl
  have t : rhs.wk (A := sig.etrg SEOp.alloc) = .op SEOp.ch u.wk (remove Q.wk.wk (r.ren Ren.wk.lift)) := by
    change CTm.op SEOp.ch u.wk ((remove Q.wk r).ren Ren.wk.lift) = _
    rw [remove_ren, lift_pred]
  rw [← l, ← t] at e
  have w : D (.eqReg true L.wk (clear (.var .z) lhs.wk) (clear (.var .z) rhs.wk)
      ((liftA T (((specs 𝔸).sp SEOp.alloc).postAt (numT 0) .unit)).star
        ((liftA T Q).star F).wk)) := by
    rw [alloc_postAt_num]
    exact e.eqConseq forget_value
  have a := CDer.congOp (L := L) (F := (liftA T Q).star F) (f := SEOp.alloc) (numT 0) .unit w
  rw [alloc_preAt, liftA_emp, emp_star] at a
  have b := remove_type hd (ch_type (u := u) h)
  have b' := remove_type (Q := Q.wk (A := B)) (fun γ => hd γ.1) h
  have d := ch_type (u := u) (F := (liftA T Q).star F) b'
  exact (cancel b).symmReg.transReg (a.transReg (cancel d))

end SSA.UnboundedRemoval.Proofs
