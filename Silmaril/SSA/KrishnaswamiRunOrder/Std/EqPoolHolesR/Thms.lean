module

public import Silmaril.SSA.KrishnaswamiPoolContexts.Std.EqPoolHolesR.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Std.EqPoolHoles.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Std.EqPoolRLaws.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/EqPoolHolesR.lean
   Revision aec6fb553e800aebde68380dab7b86ef6da49fba. See docs/ssa/ssa-v2/krishnaswami-run-order.md. -/

@[expose] public section

namespace SSA.RunOrder

open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace SC.Std

open _root_.SSA.Std (equivariantD16 localActD16 noInventD16 sigD16)
open _root_.SSA.Designated.SC.Std

open _root_.SSA.RunOrder.Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- **(T3) for `out⁺` at the standard model**, for an equation between regions derived with no law of
threads and locks, with any rules. -/
theorem CEq.ctxEqR_std_inner {R : Bool → CRuleD16 → Prop} {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy}
    {L : LTyR (thr 𝔸).parts Γ k} {r r' : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (.eqReg false L r r' P)) :
    Pool.Fill.CtxEqR (model 𝔸).Mt (thr 𝔸).sem (regTy L P) ∅ (regFill r) (regFill r') := by
  obtain ⟨hv, hv', hp⟩ := CEq.poolEqAtR_std_inner h
  exact PoolEqAtR.ctxEqR equivariantD16 noInventD16 Heap.w1 not_blocked localActD16 hv hv' hp

end SC.Std

end SSA.RunOrder
