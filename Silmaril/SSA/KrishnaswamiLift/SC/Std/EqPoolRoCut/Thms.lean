module

public import Silmaril.SSA.KrishnaswamiLift.SC.Std.Defs
public import Silmaril.SSA.KrishnaswamiPartialRo.Conc.SafetySound.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Std.EqPoolRoCut.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/EqPoolRoCut.lean
   Revision 2cf150eaba886f3be0bd3ebb420418dd3dac3aef. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.V2cf150ea.SC.Std

open Designated Designated.Ref Designated.SC Designated.SC.Std Nom SepAlg
open SSA.Std (sigD16)
open SSA.Ref (CRuleD16)
open SSA.V60339516.Ref (CDerOn)
open SSA.Vff77e904.Ref (PoolThreadLaws)
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- A false-flag equation holds for the standard pool equality. -/
theorem CEq.sound_std_inner {R : Bool → CRuleD16 → Prop} (hA1 : ∀ b, ¬ R b .acquire1)
    {j : CEqJ (thr 𝔸)}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (Vff77e904.Ref.CEqJ.judg false j)) :
    j.Holds (RunOrder.SC.Std.poolEq 𝔸) :=
  Vff77e904.SC.Std.CEq.sound_std_inner hA1 h.toPrevious

/-- Project the false-flag equation to the four-clause pool order. -/
theorem CEq.poolEqAtS_std_inner {R : Bool → CRuleD16 → Prop} (hA1 : ∀ b, ¬ R b .acquire1)
    {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy}
    {L : LTyR (thr 𝔸).parts Γ k} {r r' : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (.eqReg false L r r' P)) :
    CValidReg L r P ∧ CValidReg L r' P ∧ Designated.SC.PoolEqAt r r' P :=
  Vff77e904.SC.Std.CEq.poolEqAtS_std_inner hA1 h.toPrevious

/-- Soundness at flag true, with the thread laws supplied explicitly. -/
theorem CEq.sound_std_of_thr {R : Bool → CRuleD16 → Prop} (hA1 : ∀ b, ¬ R b .acquire1)
    (hDet : R true .det → (RunOrder.SC.Std.poolEq 𝔸).DetSound (effSem 𝔸))
    (hU : R true .fixUnif → (RunOrder.SC.Std.poolEq 𝔸).Unif)
    (hThr : PoolThreadLaws (thr 𝔸) (effSem 𝔸) (eff 𝔸)) {j : CEqJ (thr 𝔸)}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (Vff77e904.Ref.CEqJ.judg true j)) :
    j.Holds (RunOrder.SC.Std.poolEq 𝔸) :=
  Vff77e904.SC.Std.CEq.sound_std_of_thr hA1 hDet hU hThr h.toPrevious

/-- Four-clause pool equality from a true-flag equation and the thread laws. -/
theorem CEq.poolEqAtS_std_of_thr {R : Bool → CRuleD16 → Prop} (hA1 : ∀ b, ¬ R b .acquire1)
    (hDet : R true .det → (RunOrder.SC.Std.poolEq 𝔸).DetSound (effSem 𝔸))
    (hU : R true .fixUnif → (RunOrder.SC.Std.poolEq 𝔸).Unif)
    (hThr : PoolThreadLaws (thr 𝔸) (effSem 𝔸) (eff 𝔸)) {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy}
    {L : LTyR (thr 𝔸).parts Γ k} {r r' : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (.eqReg true L r r' P)) :
    CValidReg L r P ∧ CValidReg L r' P ∧ Designated.SC.PoolEqAt r r' P :=
  Vff77e904.SC.Std.CEq.poolEqAtS_std_of_thr hA1 hDet hU hThr h.toPrevious

end SSA.V2cf150ea.SC.Std
