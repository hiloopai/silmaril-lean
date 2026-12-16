module

public import Silmaril.SSA.KrishnaswamiDec16.Std.Ctx.Thms
public import Silmaril.SSA.Krishnaswami9BA.Std.EqPoolRoCut.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.CtxSound.Thms
public import Silmaril.SSA.Krishnaswami9BA.Std.MetaAx.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/Ctx.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Std

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {Γ' : Ctx sigD16} {ξ' : Comp Γ'} {l' : sigD16.LTy} {L' : LTyRD16 (thrD16 𝔸).parts Γ' l'}
  {r r' : CTm9BA (thrD16 𝔸) Γ' ξ' l' .reg} {P' : CAssnD16 (thrD16 𝔸) Γ'}

/-- **Congruence at the standard model**: an equation derived without `eq-effect`, in a context
typed without `eq-effect`, is derived without `eq-effect`; and with no law of threads if the
equation has none. -/
theorem CEq9BA.cong_std {b : Bool}
    (h : CDerOn9BA (specsD16 𝔸) (eff9BA 𝔸) (ax9BA 𝔸) (fun _ => CRuleD16.NoEqEffect) (.eqReg b L' r r' P'))
    {J : CCtxJ9BA (thrD16 𝔸) Γ' ξ' l'}
    (hC : CCtxDer9BA (specsD16 𝔸) (eff9BA 𝔸) (ax9BA 𝔸) (fun _ => CRuleD16.NoEqEffect) L' P' J) :
    CDerOn9BA (specsD16 𝔸) (eff9BA 𝔸) (ax9BA 𝔸) (fun _ => CRuleD16.NoEqEffect) ((J.eq r r').judg b) :=
  CCtxDer9BA.cong (fun _ _ hc => hc) noEqEffect_of_isEqD16 ⟨by decide, by decide⟩
    (fun _ _ => ⟨by decide, by decide⟩) (CLaw9BA.substClosed ax_substClosed9BA) h hC

end Std

end SSA
