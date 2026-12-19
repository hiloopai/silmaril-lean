module

public import Silmaril.Proofs.SSA.UnboundedRemoval.Havoc

/-! # One unit-return test controls absorption at every separated suffix -/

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

open ContextsComparison

theorem erase (hd : PrecisePart Q) (test : eraseTest Q true) (h : D (.reg .part L s F ε)) :
    D (.eqReg true L (CTm.havoc Q (remove Q s)) (remove Q s) ((liftA T Q).star F)) := by
  have t := test.eqFrameReg F
  change D (.eqReg true (.arr .unit (Assn.emp.star F.wk) Fx.none)
    (CTm.havoc Q (remove Q ret)) (remove Q ret) _) at t
  rw [emp_star] at t
  have w := (CDer.subEffectReg .part h (Fx.le_none _)).wk_reg closed .unit
  have k := CDer.lam (𝓔 := eff 𝔸) (L := L) .part w
  have e := CDer.congSletReg (.reflLab k) t
  have j : (CTm.havoc Q (remove Q ret)).ssubst (.lam s.wk) =
      CTm.havoc Q (remove Q (.app (.lam s.wk) .unit)) := by
    simp only [CTm.havoc, remove, CTm.ssubst, ← CTm.ssubst_wk, ret]
  have c := CDer.sletReg .part k (UpTo.typing closed hd (remove_type hd (ret_type .part F)))
  have d := UpTo.typing closed hd (remove_type hd (finish_type h))
  have b := CDer.stoupBetaReg (b := true) c (j.symm ▸ d)
  rw [j] at b
  have n := b.transReg (UpTo.congruence closed hd (remove_eq hd (finish h)))
  exact n.symmReg.transReg (e.transReg (cut_remove hd h))

theorem erase_iff (hd : PrecisePart Q) :
    eraseTest Q true ↔
      ∀ (k : sig.LTy) (L : LTyR (T).parts Γ k) (s : CTm T Γ k .reg) (F : CAssn T Γ) (ε : Fx),
        D (.reg .part L s F ε) →
        D (.eqReg true L (CTm.havoc Q (remove Q s)) (remove Q s) ((liftA T Q).star F)) := by
  refine ⟨fun test _ _ _ _ _ h => erase hd test h, fun h => ?_⟩
  have e := h _ _ _ _ _ (ret_type .part .emp)
  rwa [star_emp, wk_emp] at e

theorem cell_test (x : Tm sig .pure Γ (.base .loc)) : eraseTest (ptAny (𝔸 := 𝔸) x) true := by
  apply (erase_iff cell_precise).2
  intro k L s F ε h
  have t := clear_type (x := x) h
  have e := clear_as_remove (x := x) h
  have b := CDer.law' (b := true) (.ax (Std.ax.havocFree x s))
    (UpTo.typing closed cell_precise t) t
  exact (UpTo.congruence closed cell_precise e.symmReg).transReg (b.transReg e)

theorem past_of_erase (hn : f ≠ .alloc) (hd : PrecisePart Q) (test : eraseTest Q true)
    (h : D (.reg .part L.wk r (input Q.wk ((spec f).postAt a e) F.wk) ε)) :
    D (.eqReg true L (CTm.havoc Q (.op f a (CTm.havoc Q.wk r))) (.op f a (CTm.havoc Q.wk r))
      (input Q ((spec f).preAt a e) F)) :=
  (past_iff hn hd h).mpr (erase hd test (op_type (refill_type h)))

end SSA.UnboundedRemoval.Proofs
