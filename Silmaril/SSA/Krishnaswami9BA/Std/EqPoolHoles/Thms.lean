module

public import Silmaril.SSA.KrishnaswamiDec16.Std.EqPoolHoles.Thms
public import Silmaril.SSA.Krishnaswami9BA.Std.EqPoolRoCut.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.EqPoolHolesT3.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/EqPoolHoles.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Std

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- **(T3) at the standard model**, for an equation between regions derived with no law of threads
and locks, with any rules: no program with holes that is safe at the type tells the two regions
apart. -/
theorem CEq9BA.ctxEq_std_inner {R : Bool → CRuleD16 → Prop} {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy}
    {L : LTyRD16 (thrD16 𝔸).parts Γ k} {r r' : CTm9BA (thrD16 𝔸) Γ ξ k .reg} {P : CAssnD16 (thrD16 𝔸) Γ}
    (h : CDerOn9BA (specsD16 𝔸) (eff9BA 𝔸) (ax9BA 𝔸) R (.eqReg false L r r' P)) :
    Pool.Fill.CtxEqRev (modelD16 𝔸).Mt (thrD16 𝔸).sem (regTyD16 L P) ∅ (regFill9BA r) (regFill9BA r') := by
  obtain ⟨hv, hv', hp⟩ := CEq9BA.poolEqAt_std_inner h
  exact PoolEqAt9BA.ctxEq equivariantD16 noInventD16 Heap.w1 localActD16 hv hv' hp

/-- (T3) at the standard model, for an equation between regions derived with the laws of threads
and locks, from these laws for pools: no program with holes that is safe at the type tells the two
regions apart. -/
theorem CEq9BA.ctxEq_std_of_thr {R : Bool → CRuleD16 → Prop}
    (hDet : R true .det → (poolEqD16 𝔸).DetSound9BA (effSemD16 𝔸)) (hU : R true .fixUnif → (poolEqD16 𝔸).Unif)
    (hThr : PoolThreadLaws9BA (thrD16 𝔸) (effSemD16 𝔸) (eff9BA 𝔸)) {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy}
    {L : LTyRD16 (thrD16 𝔸).parts Γ k} {r r' : CTm9BA (thrD16 𝔸) Γ ξ k .reg} {P : CAssnD16 (thrD16 𝔸) Γ}
    (h : CDerOn9BA (specsD16 𝔸) (eff9BA 𝔸) (ax9BA 𝔸) R (.eqReg true L r r' P)) :
    Pool.Fill.CtxEqRev (modelD16 𝔸).Mt (thrD16 𝔸).sem (regTyD16 L P) ∅ (regFill9BA r) (regFill9BA r') := by
  obtain ⟨hv, hv', hp⟩ := CEq9BA.poolEqAt_std_of_thr hDet hU hThr h
  exact PoolEqAt9BA.ctxEq equivariantD16 noInventD16 Heap.w1 localActD16 hv hv' hp

/-- (T3) on the equation of `Std/EqExample.lean`. -/
theorem prog3_ctxEq9BA :
    Pool.Fill.CtxEqRev (modelD16 𝔸).Mt (thrD16 𝔸).sem (regTyD16 lty7D16 (Ref.obsAD16 (thrD16 𝔸) [] ⊤ ∅)) ∅
      (regFill9BA (prog39BA (𝔸 := 𝔸))) (regFill9BA exit79BA) :=
  CEq9BA.ctxEq_std_inner (prog3_eq9BA false)

end Std

end SSA
