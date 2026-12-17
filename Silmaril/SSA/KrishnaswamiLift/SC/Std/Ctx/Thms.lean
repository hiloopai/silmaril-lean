module

public import Silmaril.SSA.KrishnaswamiLift.Generic.CtxTy.Thms
public import Silmaril.SSA.KrishnaswamiLift.SC.Std.Defs
public import Silmaril.SSA.KrishnaswamiRunOrder.Std.Ctx.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.MetaLaw.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/Ctx.lean
   Revision 2cf150eaba886f3be0bd3ebb420418dd3dac3aef. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.V2cf150ea.SC.Std

open Designated Designated.Ref Designated.SC Designated.SC.Std Nom SepAlg
open SSA.Std (sigD16 noEqEffect_of_isEqD16)
open SSA.Ref (CRuleD16)
open SSA.V60339516.Ref (CDerOn)
open SSA.V2cf150ea.Ref (CCtxDer)
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {Γ' : Ctx sigD16} {ξ' : Comp Γ'} {l' : sigD16.LTy} {L' : LTyR (thr 𝔸).parts Γ' l'}
  {r r' : CTm (thr 𝔸) Γ' ξ' l' .reg} {P' : CAssn (thr 𝔸) Γ'}

/-- Derive the plugged equation when the context and the hole use no eq-effect rules. -/
theorem CEq.cong_std {b : Bool}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) (fun _ => CRuleD16.NoEqEffect) (.eqReg b L' r r' P'))
    {J : CCtxJ (thr 𝔸) Γ' ξ' l'}
    (hC : CCtxDer (specs 𝔸).lift (eff 𝔸) (ax 𝔸) (fun _ => CRuleD16.NoEqEffect) L' P' J) :
    CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) (fun _ => CRuleD16.NoEqEffect)
      (Vff77e904.Ref.CEqJ.judg b (J.eq r r')) :=
  CCtxDer.cong (fun _ _ hc => hc) noEqEffect_of_isEqD16 ⟨by decide, by decide⟩
    (fun _ _ => ⟨by decide, by decide⟩) (Vff77e904.Ref.CLaw.substClosed ax_substClosed) h hC

end SSA.V2cf150ea.SC.Std
