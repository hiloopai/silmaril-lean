module

public import Silmaril.SSA.RAStandardOrder.Judgment.Thms
public import Silmaril.SSA.RAStandardOrder.Context.Thms

/-!
# Release–acquire consequences of the standard SSA run calculus

Independent Silmaril proofs using Neel Krishnaswami's single-witness run effects.
See `docs/ssa/ssa-v2/comparisons/ra-standard-order.md`.
-/

public section

namespace SSA.RAStandardOrder

open Designated Designated.Ref Designated.SC Designated.SC.Std RunEffects.Judgment
open scoped ProdAlg

variable {A Mem : Type} [DecidableEq A] [Infinite A] [NomSepAlg A Mem]
  (R : RAV.Over (model A).Mt Mem) {K : Bool → SSA.Ref.CRuleD16 → Prop} {b : Bool}
  {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ} {l k : SSA.Std.sigD16.LTy}
  {L : LTyR (thr A).parts Γ l} {N : LTyR (thr A).parts Γ k}

/-- A derived region equation at either flag holds in all programs typed on runs. -/
theorem regionEq {r u : CTm (thr A) Γ ξ l .reg} {P : CAssn (thr A) Γ}
    (d : RunOrder.Ref.CDerOn (specs A).lift (eff A) (ax A) K (.eqReg b L r u P)) :
    CtxEq R (thr A).sem (regTy L P) ∅ (regFill r) (regFill u) :=
  (ctxEq_iff R (thr A).sem_smul).mpr (ctxEq_std_order d)

/-- Each label invocation may supply a different environment and incoming value. -/
theorem labelEq {t v : CTm (thr A) Γ ξ l (.lab k)}
    (d : RunOrder.Ref.CDerOn (specs A).lift (eff A) (ax A) K (.eqLab b L t v N)) :
    CtxEq R (thr A).sem (Label.ty L N) ∅ (Label.fill t) (Label.fill v) :=
  (ctxEq_iff R (thr A).sem_smul).mpr (Label.semOrder_context SSA.Std.equivariantD16
    SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16 not_blocked (standard_semOrder d))

end SSA.RAStandardOrder
