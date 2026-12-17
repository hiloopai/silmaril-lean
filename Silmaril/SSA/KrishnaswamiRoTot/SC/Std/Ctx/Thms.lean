module

public import Silmaril.SSA.KrishnaswamiLift.SC.Std.Ctx.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.CtxTy.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.MetaRules.Thms

/-!
[**Neel Krishnaswami**](../../../../../../NOTICES/KrishnaswamiSSA/README.md),
*ssa-v2*, `lean/SSA/SC/Std/Ctx.lean` at
`029ee33c7f2a022ced9aab709519aa7b191b8c63`.
-/

public section

namespace SSA.V029ee33c.SC.Std

open Designated Designated.SC
open Designated.Ref hiding CJudg CEffAlg CLaw CDer CDerOn CStep CEq
open Designated.SC.Std hiding eff
open Vff77e904.SC.Std (eff)
open V029ee33c.Ref
open SSA.Std (sigD16)
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

theorem noEqEffect_of_isEq : ∀ c : CRule, c.isEq = true → CRule.NoEqEffect c := by
  intro c hc
  cases c <;> first | exact absurd hc (by decide) | decide

variable {Γ' : Ctx sigD16} {ξ' : Comp Γ'} {l' : sigD16.LTy} {L' : LTyR (thr 𝔸).parts Γ' l'}
  {r r' : CTm (thr 𝔸) Γ' ξ' l' .reg} {P' : CAssn (thr 𝔸) Γ'}

theorem CEq.cong_std {b : Bool}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) (fun _ => CRule.NoEqEffect) (.eqReg b L' r r' P'))
    {J : CCtxJ (thr 𝔸) Γ' ξ' l'}
    (hC : V029ee33c.Ref.CCtxDer (specs 𝔸).lift (eff 𝔸) (ax 𝔸) (fun _ => CRule.NoEqEffect) L' P' J) :
    CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) (fun _ => CRule.NoEqEffect) (Vff77e904.Ref.CEqJ.judg b (J.eq r r')) :=
  V029ee33c.Ref.CCtxDer.cong (fun _ _ hc => hc) noEqEffect_of_isEq ⟨by decide, by decide⟩
    (fun _ _ => ⟨by decide, by decide⟩) (Vff77e904.Ref.CLaw.substClosed ax_substClosed) h hC

end SSA.V029ee33c.SC.Std
