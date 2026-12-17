module

public import Silmaril.SSA.KrishnaswamiStageOps.Std.Ctx.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Std.EqPoolRoCut.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Conc.CtxSound.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Std.MetaAx.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/Ctx.lean
   Revision aec6fb553e800aebde68380dab7b86ef6da49fba. See docs/ssa/ssa-v2/krishnaswami-run-order.md. -/

@[expose] public section

namespace SSA.RunOrder

open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace SC.Std

open _root_.SSA.Std (noEqEffect_of_isEqD16 sigD16)
open _root_.SSA.Designated.SC.Std

open _root_.SSA.RunOrder.Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {Γ' : Ctx sigD16} {ξ' : Comp Γ'} {l' : sigD16.LTy} {L' : LTyR (thr 𝔸).parts Γ' l'}
  {r r' : CTm (thr 𝔸) Γ' ξ' l' .reg} {P' : CAssn (thr 𝔸) Γ'}

/-- **Congruence at the standard model**: an equation derived without `eq-effect`, in a context
typed without `eq-effect`, is derived without `eq-effect`; and with no law of threads if the
equation has none. -/
theorem CEq.cong_std {b : Bool}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) (fun _ => CRuleD16.NoEqEffect) (.eqReg b L' r r' P'))
    {J : CCtxJ (thr 𝔸) Γ' ξ' l'}
    (hC : CCtxDer (specs 𝔸).lift (eff 𝔸) (ax 𝔸) (fun _ => CRuleD16.NoEqEffect) L' P' J) :
    CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) (fun _ => CRuleD16.NoEqEffect) ((J.eq r r').judg b) :=
  CCtxDer.cong (fun _ _ hc => hc) noEqEffect_of_isEqD16 ⟨by decide, by decide⟩
    (fun _ _ => ⟨by decide, by decide⟩) (CLaw.substClosed ax_substClosed) h hC

end SC.Std

end SSA.RunOrder
