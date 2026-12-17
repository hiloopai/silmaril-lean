module

public import Silmaril.SSA.KrishnaswamiEqEffect.Generic.Calculus.Conc.Le.Thms
public import Silmaril.SSA.KrishnaswamiEqEffect.SC.Std.EqPoolThr.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Std.LePool.Thms

/-!
Neel Krishnaswami, *ssa-v2*, `lean/SSA/SC/Std/LePool.lean`
at `a743ddf418004dd17b504a146be59e99a84b64d5`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.Va743ddf4

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated.SC
open _root_.SSA.Va743ddf4.Ref
open _root_.SSA.Designated.SC.Std
open _root_.SSA.Vff77e904.SC.Std
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace SC.Std

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ} {k : SSA.Std.sigD16.LTy}
  {L : LTyR (thr 𝔸).parts Γ k} {r r' : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ}

variable {R : Bool → CRuleD16 → Prop}

theorem CLe.poolLeAt_std (hA1 : ∀ b, ¬ R b .acquire1)
    (hEE : ¬ R true .eqEffectReg ∧ ¬ R true .eqEffectLab)
    (hDet : R true .det → (RunOrder.SC.Std.poolEq 𝔸).DetSound (effSem 𝔸))
    (hU : R true .fixUnif → (RunOrder.SC.Std.poolEq 𝔸).Unif)
    (h : CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) R (Vff77e904.Ref.CJudg.le true L r r' P)) :
    CValidReg L r P ∧ CValidReg L r' P ∧ Designated.SC.PoolLeAtR r r' P :=
  RunOrder.SC.Std.ceqReg_poolEq_le_iff.1 (CEq.sound_std_seg (hEE := hEE) hA1 hDet hU (j := .reg L (CTm.choice r r') r' P) h)

theorem CLe.poolLeAt_std_inner (hA1 : ∀ b, ¬ R b .acquire1)
    (hEE : ¬ R true .eqEffectReg ∧ ¬ R true .eqEffectLab)
    (h : CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) R (Vff77e904.Ref.CJudg.le false L r r' P)) :
    CValidReg L r P ∧ CValidReg L r' P ∧ Designated.SC.PoolLeAtR r r' P :=
  RunOrder.SC.Std.ceqReg_poolEq_le_iff.1 (CEq.sound_std_inner (hEE := hEE) hA1 (j := .reg L (CTm.choice r r') r' P) h)

theorem CLe.poolLeAtS_std (hA1 : ∀ b, ¬ R b .acquire1)
    (hEE : ¬ R true .eqEffectReg ∧ ¬ R true .eqEffectLab)
    (hDet : R true .det → (RunOrder.SC.Std.poolEq 𝔸).DetSound (effSem 𝔸))
    (hU : R true .fixUnif → (RunOrder.SC.Std.poolEq 𝔸).Unif)
    (h : CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) R (Vff77e904.Ref.CJudg.le true L r r' P)) :
    CValidReg L r P ∧ CValidReg L r' P ∧ Designated.SC.PoolLeAt r r' P := by
  obtain ⟨hv, hv', hp⟩ := CLe.poolLeAt_std (hEE := hEE) hA1 hDet hU h
  exact ⟨hv, hv', hp.poolLeAt⟩

theorem CLe.poolLeAtS_std_inner (hA1 : ∀ b, ¬ R b .acquire1)
    (hEE : ¬ R true .eqEffectReg ∧ ¬ R true .eqEffectLab)
    (h : CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) R (Vff77e904.Ref.CJudg.le false L r r' P)) :
    CValidReg L r P ∧ CValidReg L r' P ∧ Designated.SC.PoolLeAt r r' P := by
  obtain ⟨hv, hv', hp⟩ := CLe.poolLeAt_std_inner (hEE := hEE) hA1 h
  exact ⟨hv, hv', hp.poolLeAt⟩

end SC.Std

end SSA.Va743ddf4
