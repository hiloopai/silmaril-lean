module

public import Silmaril.SSA.Krishnaswami9BA.Std.EqPoolHoles.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.EqPoolHolesT3.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Std.EqPoolRoCut.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/EqPoolHoles.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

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
theorem Graded.CEq.ctxEq_std_inner {R : Bool → CRuleD16 → Prop} {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy}
    {L : LTyRD16 (thrD16 𝔸).parts Γ k} {r r' : CTm9BA (thrD16 𝔸) Γ ξ k .reg} {P : CAssnD16 (thrD16 𝔸) Γ}
    (h : Graded.CDerOn (specsD16 𝔸) (Graded.eff 𝔸) (ax9BA 𝔸) R (.eqReg false L r r' P)) :
    Pool.Fill.CtxEqRev (modelD16 𝔸).Mt (thrD16 𝔸).sem (regTyD16 L P) ∅ (regFill9BA r) (regFill9BA r') := by
  obtain ⟨hv, hv', hp⟩ := Graded.CEq.poolEqAt_std_inner h
  exact PoolEqAt9BA.ctxEq equivariantD16 noInventD16 Heap.w1 localActD16 hv hv' hp

/-- (T3) at the standard model, for an equation between regions derived with the laws of threads
and locks, from these laws for pools: no program with holes that is safe at the type tells the two
regions apart. -/
theorem Graded.CEq.ctxEq_std_of_thr {R : Bool → CRuleD16 → Prop}
    (hDet : R true .det → (poolEqD16 𝔸).DetSound9BA (effSemD16 𝔸)) (hU : R true .fixUnif → (poolEqD16 𝔸).Unif)
    (hThr : Graded.PoolThreadLaws (thrD16 𝔸) (effSemD16 𝔸) (Graded.eff 𝔸)) {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy}
    {L : LTyRD16 (thrD16 𝔸).parts Γ k} {r r' : CTm9BA (thrD16 𝔸) Γ ξ k .reg} {P : CAssnD16 (thrD16 𝔸) Γ}
    (h : Graded.CDerOn (specsD16 𝔸) (Graded.eff 𝔸) (ax9BA 𝔸) R (.eqReg true L r r' P)) :
    Pool.Fill.CtxEqRev (modelD16 𝔸).Mt (thrD16 𝔸).sem (regTyD16 L P) ∅ (regFill9BA r) (regFill9BA r') := by
  obtain ⟨hv, hv', hp⟩ := Graded.CEq.poolEqAt_std_of_thr hDet hU hThr h
  exact PoolEqAt9BA.ctxEq equivariantD16 noInventD16 Heap.w1 localActD16 hv hv' hp

end Std

end SSA
