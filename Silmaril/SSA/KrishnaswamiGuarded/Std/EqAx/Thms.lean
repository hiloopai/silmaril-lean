module

public import Silmaril.SSA.Krishnaswami9BA.Std.EqAx.Thms
public import Silmaril.SSA.KrishnaswamiGuarded.Conc.EqPoolLaw.Thms
public import Silmaril.SSA.KrishnaswamiGuarded.Std.AxAgree.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/EqAx.lean
   Revision 899e2461a94d6d3108c5cbcc73d59fafacb5d69e. See docs/ssa/ssa-v2/krishnaswami-guarded.md. -/

@[expose] public section

namespace SSA.Guarded

open _root_.SSA.Ref

open SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace SC.Std

open _root_.SSA.Std

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy}

/-- **The heap equations, for pools, by the bridge.**  For each instance of a heap rule whose
two sides are valid, the pools of the two sides show the same at each part of the
precondition. -/
theorem poolEqAt_ax {L : LTyR (thr 𝔸).parts Γ k}
    {s s' : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ} (h : ax 𝔸 L s s' P)
    (hv : CValidReg L s P) (hv' : CValidReg L s' P) : PoolEqAt s s' P :=
  AgreeAt.poolEqAt equivariantD16 noInventD16 Heap.w1 localActD16 (agreeAt_ax h) hv hv'

end SC.Std

end SSA.Guarded
