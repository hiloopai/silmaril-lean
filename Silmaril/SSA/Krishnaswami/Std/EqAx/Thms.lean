module

public import Silmaril.SSA.Krishnaswami.Conc.EqPoolLaw.Thms
public import Silmaril.SSA.Krishnaswami.Std.AxAgree.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/EqAx.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The heap equations of the standard model, for pools
(notes/concurrent/equations.md 4.7, 4.8; theorems.md (L1))

* `Std.poolEqAt_ax`: each axiom (`Std.ax 𝔸`, `Std/AxAgree.lean`) whose two sides are valid makes
  pools that show the same: the two sides are two trees of the model that agree along frames,
  before one continuation (`Std.agreeAt_ax`), read for pools by the bridge (`poolBridge`,
  `AgreeAt.poolEqAt`).
-/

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
theorem poolEqAt_ax {L : LTyR (thr 𝔸).parts Γ k}
    {s s' : CTm (thr 𝔸) Γ k .reg} {P : CAssn (thr 𝔸) Γ} (h : ax 𝔸 L s s' P)
    (hv : CValidReg L s P) (hv' : CValidReg L s' P) : PoolEqAt s s' P :=
  AgreeAt.poolEqAt (poolBridge (thr 𝔸) equivariant noInvent Heap.w1) equivariant noInvent Heap.w1
    localAct (agreeAt_ax h) hv hv'

end Std

end SSA
