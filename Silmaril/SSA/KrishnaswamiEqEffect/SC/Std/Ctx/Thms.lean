module

public import Silmaril.SSA.KrishnaswamiEqEffect.SC.Conc.CtxSound.Thms
public import Silmaril.SSA.KrishnaswamiEqEffect.SC.Std.EqPoolRoCut.Thms
public import Silmaril.SSA.KrishnaswamiEqEffect.SC.Std.MetaAx.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Std.Ctx.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Std.Eff.Thms

/-!
Neel Krishnaswami, *ssa-v2*, `lean/SSA/SC/Std/Ctx.lean`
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

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {Γ' : Ctx SSA.Std.sigD16} {ξ' : Comp Γ'} {l' : SSA.Std.sigD16.LTy} {L' : LTyR (thr 𝔸).parts Γ' l'}
  {r r' : CTm (thr 𝔸) Γ' ξ' l' .reg} {P' : CAssn (thr 𝔸) Γ'}

theorem CEq.cong_std {b : Bool}
    (h : CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) (fun _ => CRuleD16.NoEqEffect) (.eqReg b L' r r' P'))
    {J : CCtxJ (thr 𝔸) Γ' ξ' l'}
    (hC : CCtxDer (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) (fun _ => CRuleD16.NoEqEffect) L' P' J) :
    CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) (fun _ => CRuleD16.NoEqEffect) (Ref.CEqJ.judg b (J.eq r r')) :=
  CCtxDer.cong (fun _ _ hc => hc) SSA.Std.noEqEffect_of_isEqD16 ⟨by decide, by decide⟩
    (fun _ _ => ⟨by decide, by decide⟩) (Vff77e904.Ref.CLaw.substClosed ax_substClosed) h hC

end SC.Std

end SSA.Va743ddf4
