module

public import Silmaril.SSA.KrishnaswamiRevised.Std.EqAx.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqPoolLaw.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Std.AxAgree.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/EqAx.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Std

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sigD16} {k : sigD16.LTy}

/-- **The heap equations, for pools, by the bridge.**  For each instance of a heap rule whose
two sides are valid, the pools of the two sides show the same at each part of the
precondition. -/
theorem poolEqAt_axD16 {L : LTyRD16 (thrD16 𝔸).parts Γ k}
    {s s' : CTmD16 (thrD16 𝔸) Γ k .reg} {P : CAssnD16 (thrD16 𝔸) Γ} (h : axD16 𝔸 L s s' P)
    (hv : CValidRegD16 L s P) (hv' : CValidRegD16 L s' P) : PoolEqAtD16 s s' P :=
  AgreeAtD16.poolEqAt equivariantD16 noInventD16 Heap.w1 localActD16 (agreeAt_axD16 h) hv hv'

end Std

end SSA
