module

public import Silmaril.SSA.KrishnaswamiLift.SC.Std.Defs
public import Silmaril.SSA.KrishnaswamiPartialRo.Conc.SafetySound.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Std.EqPoolHolesR.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/EqPoolHolesR.lean
   Revision 2cf150eaba886f3be0bd3ebb420418dd3dac3aef. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.V2cf150ea.SC.Std

open Designated Designated.Ref Designated.SC Designated.SC.Std Nom SepAlg
open SSA.Std (sigD16)
open SSA.Ref (CRuleD16)
open SSA.V60339516.Ref (CDerOn)
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- A false-flag equation also preserves possible stuckness in safe pools with holes. -/
theorem CEq.ctxEqR_std_inner_seg {R : Bool → CRuleD16 → Prop} (hA1 : ∀ b, ¬ R b .acquire1)
    {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy}
    {L : LTyR (thr 𝔸).parts Γ k} {r r' : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (.eqReg false L r r' P)) :
    SSA.Pool.Fill.CtxEqR (model 𝔸).Mt (thr 𝔸).sem (regTy L P) ∅ (regFill r) (regFill r') :=
  Vff77e904.SC.Std.CEq.ctxEqR_std_inner_seg hA1 h.toPrevious

end SSA.V2cf150ea.SC.Std
