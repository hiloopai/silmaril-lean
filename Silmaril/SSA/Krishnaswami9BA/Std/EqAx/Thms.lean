module

public import Silmaril.SSA.KrishnaswamiDec16.Std.EqAx.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.EqPoolLaw.Thms
public import Silmaril.SSA.Krishnaswami9BA.Std.AxAgree.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/EqAx.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Std

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy}

/-- **The heap equations, for pools, by the bridge.**  For each instance of a heap rule whose
two sides are valid, the pools of the two sides show the same at each part of the
precondition. -/
theorem poolEqAt_ax9BA {L : LTyRD16 (thrD16 𝔸).parts Γ k}
    {s s' : CTm9BA (thrD16 𝔸) Γ ξ k .reg} {P : CAssnD16 (thrD16 𝔸) Γ} (h : ax9BA 𝔸 L s s' P)
    (hv : CValidReg9BA L s P) (hv' : CValidReg9BA L s' P) : PoolEqAt9BA s s' P :=
  AgreeAt9BA.poolEqAt equivariantD16 noInventD16 Heap.w1 localActD16 (agreeAt_ax9BA h) hv hv'

end Std

end SSA
