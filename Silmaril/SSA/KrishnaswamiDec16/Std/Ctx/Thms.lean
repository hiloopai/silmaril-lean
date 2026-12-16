module

public import Silmaril.SSA.KrishnaswamiRevised.Std.Ctx.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Std.EqPoolRoCut.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.CtxSound.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Std.MetaAx.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/Ctx.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Std

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- The rules of equality are not the rules `eq-effect`. -/
theorem noEqEffect_of_isEqD16 : ∀ c : CRuleD16, c.isEq = true → CRuleD16.NoEqEffect c := by
  intro c hc
  cases c <;> first | exact absurd hc (by decide) | decide

variable {Γ' : Ctx sigD16} {l' : sigD16.LTy} {L' : LTyRD16 (thrD16 𝔸).parts Γ' l'}
  {r r' : CTmD16 (thrD16 𝔸) Γ' l' .reg} {P' : CAssnD16 (thrD16 𝔸) Γ'}

/-- **Congruence at the standard model**: an equation derived without `eq-effect`, in a context
typed without `eq-effect`, is derived without `eq-effect`; and with no law of threads if the
equation has none. -/
theorem CEqD16.cong_std {b : Bool}
    (h : CDerOnD16 (specsD16 𝔸) (effD16 𝔸) (axD16 𝔸) (fun _ => CRuleD16.NoEqEffect) (.eqReg b L' r r' P'))
    {J : CCtxJD16 (thrD16 𝔸) Γ' l'}
    (hC : CCtxDerD16 (specsD16 𝔸) (effD16 𝔸) (axD16 𝔸) (fun _ => CRuleD16.NoEqEffect) L' P' J) :
    CDerOnD16 (specsD16 𝔸) (effD16 𝔸) (axD16 𝔸) (fun _ => CRuleD16.NoEqEffect) ((J.eq r r').judg b) :=
  CCtxDerD16.cong (fun _ _ hc => hc) noEqEffect_of_isEqD16 ⟨by decide, by decide⟩
    (fun _ _ => ⟨by decide, by decide⟩) (CLawD16.substClosed ax_substClosedD16) h hC

end Std

end SSA
