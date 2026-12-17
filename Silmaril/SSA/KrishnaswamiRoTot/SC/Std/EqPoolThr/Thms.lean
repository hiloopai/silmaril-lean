module

public import Silmaril.SSA.KrishnaswamiLift.SC.Std.EqPoolThr.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.CtxTy.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.MetaRules.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.SC.Std.EqPoolHoles.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.SC.Std.EqPoolRoCut.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.SC.Std.EqTEqCtx.Thms
public import Silmaril.SSA.KrishnaswamiPoolOrders.Compatibility.Orders.Thms

/-!
[**Neel Krishnaswami**](../../../../../../NOTICES/KrishnaswamiSSA/README.md),
*ssa-v2*, `lean/SSA/SC/Std/EqPoolThr.lean` at
`029ee33c7f2a022ced9aab709519aa7b191b8c63`.
-/

public section

namespace SSA.V029ee33c.SC.Std

open Designated Designated.SC
open Designated.Ref hiding CJudg CEffAlg CLaw CDer CDerOn CStep CEq
open Designated.SC.Std
open V029ee33c.Ref
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

theorem CEq.sound_std_seg {R : Bool → CRule → Prop} (hA1 : ∀ b, ¬ R b .acquire1)
    (hEE : ¬ R true .eqEffectReg ∧ ¬ R true .eqEffectLab)
    (hDet : R true .det → (RunOrder.SC.Std.poolEq 𝔸).DetSound (effSem 𝔸)) (hU : R true .fixUnif → (RunOrder.SC.Std.poolEq 𝔸).Unif)
    {j : CEqJ (thr 𝔸)} (h : CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) R (Vff77e904.Ref.CEqJ.judg true j)) :
    j.Holds (RunOrder.SC.Std.poolEq 𝔸) :=
  CEq.sound_std_of_thr (hEE := hEE) hA1 hDet hU Vff77e904.SC.Std.poolThreadLaws_std h

theorem CEq.poolEqAt_std_seg {R : Bool → CRule → Prop} (hA1 : ∀ b, ¬ R b .acquire1)
    (hEE : ¬ R true .eqEffectReg ∧ ¬ R true .eqEffectLab)
    (hDet : R true .det → (RunOrder.SC.Std.poolEq 𝔸).DetSound (effSem 𝔸)) (hU : R true .fixUnif → (RunOrder.SC.Std.poolEq 𝔸).Unif)
    {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ} {k : SSA.Std.sigD16.LTy} {L : LTyR (thr 𝔸).parts Γ k}
    {r r' : CTm (thr 𝔸) Γ ξ k .reg}
    {P : CAssn (thr 𝔸) Γ} (h : CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) R (.eqReg true L r r' P)) :
    CValidReg L r P ∧ CValidReg L r' P ∧ Designated.SC.PoolEqAtR r r' P :=
  RunOrder.SC.Std.ceqReg_poolEq_iff.1 (CEq.sound_std_seg (hEE := hEE) hA1 hDet hU (j := .reg L r r' P) h)

theorem CEq.poolEqAtS_std_seg {R : Bool → CRule → Prop} (hA1 : ∀ b, ¬ R b .acquire1)
    (hEE : ¬ R true .eqEffectReg ∧ ¬ R true .eqEffectLab)
    (hDet : R true .det → (RunOrder.SC.Std.poolEq 𝔸).DetSound (effSem 𝔸)) (hU : R true .fixUnif → (RunOrder.SC.Std.poolEq 𝔸).Unif)
    {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ} {k : SSA.Std.sigD16.LTy} {L : LTyR (thr 𝔸).parts Γ k}
    {r r' : CTm (thr 𝔸) Γ ξ k .reg}
    {P : CAssn (thr 𝔸) Γ} (h : CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) R (.eqReg true L r r' P)) :
    CValidReg L r P ∧ CValidReg L r' P ∧ Designated.SC.PoolEqAt r r' P :=
  CEq.poolEqAtS_std_of_thr (hEE := hEE) hA1 hDet hU Vff77e904.SC.Std.poolThreadLaws_std h

theorem CEq.ctxEq_std_seg {R : Bool → CRule → Prop} (hA1 : ∀ b, ¬ R b .acquire1)
    (hEE : ¬ R true .eqEffectReg ∧ ¬ R true .eqEffectLab)
    (hDet : R true .det → (RunOrder.SC.Std.poolEq 𝔸).DetSound (effSem 𝔸)) (hU : R true .fixUnif → (RunOrder.SC.Std.poolEq 𝔸).Unif)
    {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ} {k : SSA.Std.sigD16.LTy} {L : LTyR (thr 𝔸).parts Γ k}
    {r r' : CTm (thr 𝔸) Γ ξ k .reg}
    {P : CAssn (thr 𝔸) Γ} (h : CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) R (.eqReg true L r r' P)) :
    Pool.Fill.CtxEqRev (model 𝔸).Mt (thr 𝔸).sem (regTy L P) ∅ (regFill r) (regFill r') :=
  CEq.ctxEq_std_of_thr_seg (hEE := hEE) hA1 hDet hU Vff77e904.SC.Std.poolThreadLaws_std h

theorem CEq.ctxEqR_std_seg {R : Bool → CRule → Prop} (hA1 : ∀ b, ¬ R b .acquire1)
    (hEE : ¬ R true .eqEffectReg ∧ ¬ R true .eqEffectLab)
    (hDet : R true .det → (RunOrder.SC.Std.poolEq 𝔸).DetSound (effSem 𝔸)) (hU : R true .fixUnif → (RunOrder.SC.Std.poolEq 𝔸).Unif)
    {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ} {k : SSA.Std.sigD16.LTy} {L : LTyR (thr 𝔸).parts Γ k}
    {r r' : CTm (thr 𝔸) Γ ξ k .reg}
    {P : CAssn (thr 𝔸) Γ} (h : CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) R (.eqReg true L r r' P)) :
    Pool.Fill.CtxEqR (model 𝔸).Mt (thr 𝔸).sem (regTy L P) ∅ (regFill r) (regFill r') := by
  obtain ⟨hv, hv', hp⟩ := CEq.poolEqAt_std_seg (hEE := hEE) hA1 hDet hU h
  exact PoolOrders.SC.PoolEqAt.ctxEqR SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 not_blocked SSA.Std.localActD16 hv hv' hp

theorem CEq.out_ctx_std_seg {R R' : Bool → CRule → Prop}
    (hA1 : ∀ b, ¬ R b .acquire1)
    (hEE : ¬ R true .eqEffectReg ∧ ¬ R true .eqEffectLab) (hA1' : ∀ b, ¬ R' b .acquire1)
    (hEE' : ¬ R' true .eqEffectReg ∧ ¬ R' true .eqEffectLab)
    (hDet : R true .det → (RunOrder.SC.Std.poolEq 𝔸).DetSound (effSem 𝔸)) (hU : R true .fixUnif → (RunOrder.SC.Std.poolEq 𝔸).Unif)
    {Γ' : Ctx SSA.Std.sigD16} {ξ' : Comp Γ'} {l' : SSA.Std.sigD16.LTy} {L' : LTyR (thr 𝔸).parts Γ' l'}
    {r r' : CTm (thr 𝔸) Γ' ξ' l' .reg} {P' : CAssn (thr 𝔸) Γ'}
    (h : CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) R (.eqReg true L' r r' P'))
    {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ} {l : SSA.Std.sigD16.LTy} {L : LTyR (thr 𝔸).parts Γ l}
    {C : CCtx (thr 𝔸) Γ' ξ' l' Γ ξ l .reg} {P : CAssn (thr 𝔸) Γ}
    (hC : V029ee33c.Ref.CCtxDer (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) R' L' P' (.reg L C P))
    (γ : (model 𝔸).env Γ) {h₀ g w : Heap 𝔸} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    (model 𝔸).Mt.withSched.out (run (St.init (Tree.forget ((C.plug r).den γ)))) w =
        (model 𝔸).Mt.withSched.out (run (St.init (Tree.forget ((C.plug r').den γ)))) w ∧
      ¬ (model 𝔸).Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w :=
  CEq.out_ctx_std_of_thr_seg (hEE := hEE) hA1 hA1' hEE' hDet hU Vff77e904.SC.Std.poolThreadLaws_std h hC γ hp hj

end SSA.V029ee33c.SC.Std
