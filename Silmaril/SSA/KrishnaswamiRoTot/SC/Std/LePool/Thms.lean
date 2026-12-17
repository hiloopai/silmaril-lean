module

public import Silmaril.SSA.KrishnaswamiLift.SC.Std.LePool.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.MetaRules.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.SC.Std.EqPoolRoCut.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.SC.Std.EqPoolThr.Thms
public import Silmaril.SSA.KrishnaswamiPoolOrders.Compatibility.Orders.Thms

/-!
[**Neel Krishnaswami**](../../../../../../NOTICES/KrishnaswamiSSA/README.md),
*ssa-v2*, `lean/SSA/SC/Std/LePool.lean` at
`029ee33c7f2a022ced9aab709519aa7b191b8c63`.
-/

public section

namespace SSA.V029ee33c.SC.Std

open Designated Designated.SC
open Designated.Ref hiding CJudg CEffAlg CLaw CDer CDerOn CStep CEq
open Designated.SC.Std hiding eff
open Vff77e904.SC.Std (eff)
open V029ee33c.Ref
open SSA.Std (sigD16)
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy}
  {L : LTyR (thr 𝔸).parts Γ k} {r r' : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ}

variable {R : Bool → CRule → Prop}

theorem CLe.poolLeAt_std (hA1 : ∀ b, ¬ R b .acquire1)
    (hEE : ¬ R true .eqEffectReg ∧ ¬ R true .eqEffectLab)
    (hDet : R true .det → (RunOrder.SC.Std.poolEq 𝔸).DetSound (effSem 𝔸))
    (hU : R true .fixUnif → (RunOrder.SC.Std.poolEq 𝔸).Unif)
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (Vff77e904.Ref.CJudg.le true L r r' P)) :
    CValidReg L r P ∧ CValidReg L r' P ∧ Designated.SC.PoolLeAtR r r' P :=
  RunOrder.SC.Std.ceqReg_poolEq_le_iff.1 (CEq.sound_std_seg (hEE := hEE) hA1 hDet hU (j := .reg L (CTm.choice r r') r' P) h)

theorem CLe.poolLeAt_std_inner (hA1 : ∀ b, ¬ R b .acquire1)
    (hEE : ¬ R true .eqEffectReg ∧ ¬ R true .eqEffectLab)
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (Vff77e904.Ref.CJudg.le false L r r' P)) :
    CValidReg L r P ∧ CValidReg L r' P ∧ Designated.SC.PoolLeAtR r r' P :=
  RunOrder.SC.Std.ceqReg_poolEq_le_iff.1 (CEq.sound_std_inner (hEE := hEE) hA1 (j := .reg L (CTm.choice r r') r' P) h)

theorem CLe.poolLeAtS_std (hA1 : ∀ b, ¬ R b .acquire1)
    (hEE : ¬ R true .eqEffectReg ∧ ¬ R true .eqEffectLab)
    (hDet : R true .det → (RunOrder.SC.Std.poolEq 𝔸).DetSound (effSem 𝔸))
    (hU : R true .fixUnif → (RunOrder.SC.Std.poolEq 𝔸).Unif)
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (Vff77e904.Ref.CJudg.le true L r r' P)) :
    CValidReg L r P ∧ CValidReg L r' P ∧ Designated.SC.PoolLeAt r r' P := by
  obtain ⟨hv, hv', hp⟩ := CLe.poolLeAt_std (hEE := hEE) hA1 hDet hU h
  exact ⟨hv, hv', PoolOrders.SC.PoolLeAt.poolLeAtS hp⟩

theorem CLe.poolLeAtS_std_inner (hA1 : ∀ b, ¬ R b .acquire1)
    (hEE : ¬ R true .eqEffectReg ∧ ¬ R true .eqEffectLab)
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (Vff77e904.Ref.CJudg.le false L r r' P)) :
    CValidReg L r P ∧ CValidReg L r' P ∧ Designated.SC.PoolLeAt r r' P := by
  obtain ⟨hv, hv', hp⟩ := CLe.poolLeAt_std_inner (hEE := hEE) hA1 h
  exact ⟨hv, hv', PoolOrders.SC.PoolLeAt.poolLeAtS hp⟩

end SSA.V029ee33c.SC.Std
