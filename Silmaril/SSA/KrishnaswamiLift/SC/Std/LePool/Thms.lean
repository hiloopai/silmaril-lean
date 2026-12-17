module

public import Silmaril.SSA.KrishnaswamiLift.SC.Std.Defs
public import Silmaril.SSA.KrishnaswamiPartialRo.Conc.SafetySound.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Std.LePool.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/LePool.lean
   Revision 2cf150eaba886f3be0bd3ebb420418dd3dac3aef. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.V2cf150ea.SC.Std

open Designated Designated.Ref Designated.SC Designated.SC.Std Nom SepAlg
open SSA.Std (sigD16)
open SSA.Ref (CRuleD16)
open SSA.V60339516.Ref (CDerOn)
open SSA.Vff77e904.Ref (CJudg)
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy}
  {L : LTyR (thr 𝔸).parts Γ k} {r r' : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ}

variable {R : Bool → CRuleD16 → Prop}

/-- Interpret a true-flag choice equation in the pool order including stuckness. -/
theorem CLe.poolLeAt_std (hA1 : ∀ b, ¬ R b .acquire1)
    (hDet : R true .det → (RunOrder.SC.Std.poolEq 𝔸).DetSound (effSem 𝔸))
    (hU : R true .fixUnif → (RunOrder.SC.Std.poolEq 𝔸).Unif)
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (CJudg.le true L r r' P)) :
    CValidReg L r P ∧ CValidReg L r' P ∧ Designated.SC.PoolLeAtR r r' P :=
  Vff77e904.SC.Std.CLe.poolLeAt_std hA1 hDet hU h.toPrevious

/-- Interpret a false-flag choice equation in the pool order including stuckness. -/
theorem CLe.poolLeAt_std_inner (hA1 : ∀ b, ¬ R b .acquire1)
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (CJudg.le false L r r' P)) :
    CValidReg L r P ∧ CValidReg L r' P ∧ Designated.SC.PoolLeAtR r r' P :=
  Vff77e904.SC.Std.CLe.poolLeAt_std_inner hA1 h.toPrevious

/-- Project the true-flag refinement to the four-clause order. -/
theorem CLe.poolLeAtS_std (hA1 : ∀ b, ¬ R b .acquire1)
    (hDet : R true .det → (RunOrder.SC.Std.poolEq 𝔸).DetSound (effSem 𝔸))
    (hU : R true .fixUnif → (RunOrder.SC.Std.poolEq 𝔸).Unif)
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (CJudg.le true L r r' P)) :
    CValidReg L r P ∧ CValidReg L r' P ∧ Designated.SC.PoolLeAt r r' P :=
  Vff77e904.SC.Std.CLe.poolLeAtS_std hA1 hDet hU h.toPrevious

/-- Project the false-flag refinement to the four-clause order. -/
theorem CLe.poolLeAtS_std_inner (hA1 : ∀ b, ¬ R b .acquire1)
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (CJudg.le false L r r' P)) :
    CValidReg L r P ∧ CValidReg L r' P ∧ Designated.SC.PoolLeAt r r' P :=
  Vff77e904.SC.Std.CLe.poolLeAtS_std_inner hA1 h.toPrevious

end SSA.V2cf150ea.SC.Std
