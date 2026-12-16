module

public import Silmaril.SSA.Krishnaswami9BA.Std.Ctx.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.CtxSound.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Std.EqPoolRoCut.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Std.MetaAx.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/Ctx.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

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
theorem Graded.CEq.cong_std {b : Bool}
    (h : Graded.CDerOn (specsD16 𝔸) (Graded.eff 𝔸) (ax9BA 𝔸) (fun _ => CRuleD16.NoEqEffect) (.eqReg b L' r r' P'))
    {J : CCtxJ9BA (thrD16 𝔸) Γ' ξ' l'}
    (hC : Graded.CCtxDer (specsD16 𝔸) (Graded.eff 𝔸) (ax9BA 𝔸) (fun _ => CRuleD16.NoEqEffect) L' P' J) :
    Graded.CDerOn (specsD16 𝔸) (Graded.eff 𝔸) (ax9BA 𝔸) (fun _ => CRuleD16.NoEqEffect) ((J.eq r r').judgGraded b) :=
  Graded.CCtxDer.cong (fun _ _ hc => hc) noEqEffect_of_isEqD16 ⟨by decide, by decide⟩
    (fun _ _ => ⟨by decide, by decide⟩) (Graded.CLaw.substClosed ax_substClosed9BA) h hC

end Std

end SSA
