module

public import Silmaril.Proofs.SSA.UnboundedRemoval.Choice
public import Silmaril.Proofs.SSA.UnboundedRemoval.Action

/-! # Separate removal and refill in the original outer havoc questions -/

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

variable {s : CTm (thr 𝔸) Γ k .reg}

local notation "spec" => Specs.sp (specs 𝔸)
variable {f : SEOp} {a : Tm sig .pure Γ (sig.esrc f)} {e : Tm sig .pure Γ ((specs 𝔸).sp f).G}
  {r : CTm (thr 𝔸) (sig.etrg f :: Γ) k .reg}

theorem typed (hd : PrecisePart Q)
    (h : D (.reg .part L.wk r ((liftA T ((spec f).postAt a e)).star F.wk) ε)) :
    D (.reg .part L (remove Q (.op f a r)) (input Q ((spec f).preAt a e) F) Fx.none) ∧
      D (.reg .part L (.op f a (remove Q.wk r)) (input Q ((spec f).preAt a e) F) Fx.none) := by
  refine ⟨remove_type hd (op_type h), ?_⟩
  have b := remove_type (Q := Q.wk (A := sig.etrg f)) (fun γ => hd γ.1) h
  rw [star_left_comm] at b
  rw [input_swap]
  exact op_type (F := (liftA T Q).star F) b

theorem exchange (hn : f ≠ .alloc) (hd : PrecisePart Q)
    (h : D (.reg .part L.wk r ((liftA T ((spec f).postAt a e)).star F.wk) ε)) :
    D (.eqReg true L (remove Q (.op f a r)) (.op f a (remove Q.wk r))
      (input Q ((spec f).preAt a e) F)) := by
  cases f with
  | read =>
    rw [read_preAt (𝔸 := 𝔸) a e]
    exact read_arg hd h
  | write => exact write_arg hd h
  | alloc => exact (hn rfl).elim
  | free =>
    rw [free_postAt (𝔸 := 𝔸) a e, liftA_emp, emp_star] at h
    rw [free_preAt (𝔸 := 𝔸) a e]
    exact free_arg hd h
  | ch =>
    change D (.reg .part L.wk r ((liftA T .emp).star F.wk) ε) at h
    rw [liftA_emp, emp_star] at h
    change D (.eqReg true L _ _ ((liftA T Q).star ((liftA T .emp).star F)))
    rw [liftA_emp, emp_star]
    exact choice hd h

theorem split_reset (Q : Assn (model 𝔸) Γ) (s : CTm T Γ k .reg) :
    CTm.havoc Q s = remove Q (refill Q s) := by
  change _ = CTm.exhale .unit Q.wk (.inhale .unit (Q.wk.ren Ren.wk.lift) (s.wk.ren Ren.wk.lift))
  rw [lift_pred, wk_lift]
  rfl

theorem refill_type (h : D (.reg .part L s ((liftA T Q).star F) ε)) :
    D (.reg .part L (refill Q s) F Fx.none) := by
  have w := h.wk_reg closed .unit
  have i := CDer.inhale (Sg := specs 𝔸) (𝓔 := eff 𝔸) (L := L) (F := F) (P := Q.wk) (ε := ε) w
  exact .subEffectReg _ i (Fx.le_none _)

variable (hn : f ≠ .alloc) (hd : PrecisePart Q)
  (h : CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)
    (.reg .part L.wk r (input Q.wk (((specs 𝔸).sp f).postAt a e) F.wk) ε))

include hn hd h

theorem after :
    D (.eqReg true L (.op f a (CTm.havoc Q.wk r)) (remove Q (.op f a (refill Q.wk r)))
      (input Q ((spec f).preAt a e) F)) := by
  rw [split_reset]
  exact (exchange hn hd (refill_type h)).symmReg

theorem commute_iff :
    D (.eqReg true L (CTm.havoc Q (.op f a r)) (.op f a (CTm.havoc Q.wk r))
      (input Q ((spec f).preAt a e) F)) ↔
    D (.eqReg true L (remove Q (refill Q (.op f a r))) (remove Q (.op f a (refill Q.wk r)))
      (input Q ((spec f).preAt a e) F)) := by
  rw [← split_reset]
  have t := after hn hd h
  exact ⟨fun b => b.transReg t, fun b => b.transReg t.symmReg⟩

theorem past_iff :
    D (.eqReg true L (CTm.havoc Q (.op f a (CTm.havoc Q.wk r))) (.op f a (CTm.havoc Q.wk r))
      (input Q ((spec f).preAt a e) F)) ↔
    D (.eqReg true L (CTm.havoc Q (remove Q (.op f a (refill Q.wk r))))
      (remove Q (.op f a (refill Q.wk r))) (input Q ((spec f).preAt a e) F)) := by
  have t := after hn hd h
  have p := ContextsComparison.UpTo.congruence closed hd t
  exact ⟨fun b => p.symmReg.transReg (b.transReg t), fun b => p.transReg (b.transReg t.symmReg)⟩

end SSA.UnboundedRemoval.Proofs
