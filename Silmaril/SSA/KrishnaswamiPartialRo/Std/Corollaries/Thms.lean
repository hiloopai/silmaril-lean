module

public import Silmaril.SSA.KrishnaswamiPartialRo.Std.EqPoolHolesRuns.Thms
public import Silmaril.SSA.KrishnaswamiPartialRo.Std.DetConv.Thms

/-! Two further corollaries by **Neel Krishnaswami**, *ssa-v2*,
`lean/SSA/SC/Std/{DetConv,EqPoolHolesRuns}.lean` at
`65c6efbd780080efc293bff9c46334581a70db0b`. The rule family is unchanged.
See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.V60339516.SC.Std

open Designated Designated.Ref Designated.SC Designated.SC.Std
open _root_.SSA.V60339516.Ref
open _root_.SSA.Ref (CRuleD16)
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {R : Bool → CRuleD16 → Prop}

/-- Partial safety on runs and the declared effect of a standard region. -/
theorem CDerOn.reg_std (hU : ∀ b, R b .fixUnif → (poolEqRuns 𝔸).Unif)
    {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ} {k : SSA.Std.sigD16.LTy}
    {L : LTyR (thr 𝔸).parts Γ k} {r : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ}
    {ε : (Vff77e904.SC.Std.eff 𝔸).E Γ} (h : CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) R (.reg .part L r P ε)) :
    (scRuns (thr 𝔸)).ValidReg L r P ∧ V4b3f8f5b.SC.CEffRegR L r P ((Vff77e904.SC.Std.eff 𝔸).fx ε) :=
  CDerOn.reg_std_ofDet (fun _ _ => Vb0560279.SC.Std.detSoundOrder) hU h

/-- Contextual equality with the deadlock observation, at either equation flag. -/
theorem CEq.ctxEq_std (hU : ∀ b, R b .fixUnif → (poolEqRuns 𝔸).Unif)
    {b : Bool} {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ} {k : SSA.Std.sigD16.LTy}
    {L : LTyR (thr 𝔸).parts Γ k} {r r' : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ}
    (h : CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) R (.eqReg b L r r' P)) :
    V4b3f8f5b.SC.Pool.Fill.CtxEqRuns (model 𝔸).Mt (thr 𝔸).sem (regTy L P) ∅ (regFill r) (regFill r') :=
  CEq.ctxEq_std_ofDet (fun _ _ => Vb0560279.SC.Std.detSoundOrder) hU h

end SSA.V60339516.SC.Std
