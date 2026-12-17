module

public import Silmaril.SSA.KrishnaswamiSharedContexts.Std.EqPoolHolesRuns.Thms
public import Silmaril.SSA.StandardClosedRuns.Equations.Thms

/-!
# Contextual equality from a standard SC derivation

Neel Krishnaswami's statements are in `SSA.V014e1d3a.SC.Std`.
In `SSA.StandardClosedRuns`, the general theorem below uses Silmaril's
soundness proof for derived judgments. The heap example is Krishnaswami's.
See `docs/ssa/ssa-v2/comparisons/krishnaswami-shared-contexts.md`.
-/

public section

namespace SSA.StandardClosedRuns

open Designated Designated.Ref Designated.SC Designated.SC.Std
open scoped ProdAlg

export SSA.V014e1d3a.SC.Std (prog3_ctxEqR_order_laws)

/-- Silmaril's `region` in the notation of the standard order laws.
At either flag, the derivation suffices for any choice of enabled rules. -/
theorem CEq.ctxEqR_std_order_laws {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]
    {R : Bool → SSA.Ref.CRuleD16 → Prop} {b : Bool} {Γ : Ctx SSA.Std.sigD16}
    {ξ : Comp Γ} {k : SSA.Std.sigD16.LTy} {L : LTyR (thr 𝔸).parts Γ k}
    {r r' : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ}
    (h : RunOrder.Ref.CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (.eqReg b L r r' P)) :
    V4b3f8f5b.SC.Pool.Fill.CtxEqRuns (model 𝔸).Mt (thr 𝔸).sem (regTy L P) ∅ (regFill r) (regFill r') :=
  region h

end SSA.StandardClosedRuns
