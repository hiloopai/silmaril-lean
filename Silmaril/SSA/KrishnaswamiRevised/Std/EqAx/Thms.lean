module

public import Silmaril.SSA.Krishnaswami.Std.EqAx.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.EqPoolLaw.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Std.AxAgree.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/EqAx.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Std

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig} {k : sig.LTy}

/-- **The heap equations, for pools, by the bridge.**  For each instance of a heap rule whose
two sides are valid, the pools of the two sides show the same at each part of the
precondition. -/
theorem poolEqAt_axRev {L : LTyR (thr 𝔸).parts Γ k}
    {s s' : CTm (thr 𝔸) Γ k .reg} {P : CAssn (thr 𝔸) Γ} (h : ax 𝔸 L s s' P)
    (hv : CValidRegRev L s P) (hv' : CValidRegRev L s' P) : PoolEqAt s s' P :=
  AgreeAtRev.poolEqAt (poolBridgeRev (thr 𝔸) equivariant noInvent Heap.w1) equivariant noInvent Heap.w1
    localAct (agreeAt_axRev h) hv hv'

end Std

end SSA
