module

public import Silmaril.SSA.KrishnaswamiLift.SC.Std.EqTEqCtx.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.CtxTy.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.MetaRules.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.SC.Conc.EqTEqCtx.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.SC.Conc.EqTEqCtxR.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.SC.Std.EqExample.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.SC.Std.EqTEqEff.Thms

/-!
[**Neel Krishnaswami**](../../../../../../NOTICES/KrishnaswamiSSA/README.md),
*ssa-v2*, `lean/SSA/SC/Std/EqTEqCtx.lean` at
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

variable {Γ' : Ctx SSA.Std.sigD16} {ξ' : Comp Γ'} {l' : SSA.Std.sigD16.LTy} {L' : LTyR (thr 𝔸).parts Γ' l'}
  {r r' : CTm (thr 𝔸) Γ' ξ' l' .reg} {P' : CAssn (thr 𝔸) Γ'}

theorem CEq.proof_out_ctx_std_of_thr_seg {R R' : Bool → CRule → Prop}
    (hA1 : ∀ b, ¬ R b .acquire1)
    (hEE : ¬ R true .eqEffectReg ∧ ¬ R true .eqEffectLab) (hA1' : ∀ b, ¬ R' b .acquire1)
    (hEE' : ¬ R' true .eqEffectReg ∧ ¬ R' true .eqEffectLab)
    (hDet : R true .det → (RunOrder.SC.Std.poolEq 𝔸).DetSound (effSem 𝔸)) (hU : R true .fixUnif → (RunOrder.SC.Std.poolEq 𝔸).Unif)
    (hThr : Vff77e904.Ref.PoolThreadLaws (thr 𝔸) (effSem 𝔸) (Vff77e904.SC.Std.eff 𝔸))
    (h : CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) R (.eqReg true L' r r' P'))
    {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ} {l : SSA.Std.sigD16.LTy} {L : LTyR (thr 𝔸).parts Γ l}
    {C : CCtx (thr 𝔸) Γ' ξ' l' Γ ξ l .reg} {P : CAssn (thr 𝔸) Γ}
    (hC : V029ee33c.Ref.CCtxDer (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) R' L' P' (.reg L C P))
    (γ : (model 𝔸).env Γ) {h₀ g w : Heap 𝔸} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    (model 𝔸).Mt.withSched.out (run (St.init (Tree.forget ((C.plug r).den γ)))) w =
        (model 𝔸).Mt.withSched.out (run (St.init (Tree.forget ((C.plug r').den γ)))) w ∧
      ¬ (model 𝔸).Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w :=
  V029ee33c.Ref.CCtxDer.out_eq_of_eq_thr SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16 specs_valid
    (fun h hv hv' => teqAt_ax h hv hv') (Vff77e904.SC.Std.eff_actValid 𝔸)
      (fun b h => (hA1 b h).elim) hEE (fun b h => (hA1' b h).elim) hEE'
      (fun _ => Vff77e904.SC.Std.sat_poolEq_of_thr hThr) hDet hU h hC γ hp hj

end SSA.V029ee33c.SC.Std
