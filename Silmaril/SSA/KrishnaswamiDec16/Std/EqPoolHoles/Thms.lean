module

public import Silmaril.SSA.KrishnaswamiRevised.Std.EqPoolHoles.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Std.EqPoolRoCut.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqPoolHolesT3.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/EqPoolHoles.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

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
theorem CEqD16.ctxEq_std_inner {R : Bool → CRuleD16 → Prop} {Γ : Ctx sigD16} {k : sigD16.LTy}
    {L : LTyRD16 (thrD16 𝔸).parts Γ k} {r r' : CTmD16 (thrD16 𝔸) Γ k .reg} {P : CAssnD16 (thrD16 𝔸) Γ}
    (h : CDerOnD16 (specsD16 𝔸) (effD16 𝔸) (axD16 𝔸) R (.eqReg false L r r' P)) :
    Pool.Fill.CtxEqRev (modelD16 𝔸).Mt (thrD16 𝔸).sem (regTyD16 L P) ∅ (regFillD16 r) (regFillD16 r') := by
  obtain ⟨hv, hv', hp⟩ := CEqD16.poolEqAt_std_inner h
  exact PoolEqAtD16.ctxEq equivariantD16 noInventD16 Heap.w1 localActD16 hv hv' hp

/-- (T3) at the standard model, for an equation between regions derived with the laws of threads
and locks, from these laws for pools: no program with holes that is safe at the type tells the two
regions apart. -/
theorem CEqD16.ctxEq_std_of_thr {R : Bool → CRuleD16 → Prop}
    (hDet : R true .det → (poolEqD16 𝔸).DetSound (effSemD16 𝔸)) (hU : R true .fixUnif → (poolEqD16 𝔸).Unif)
    (hThr : PoolThreadLawsD16 (thrD16 𝔸) (effSemD16 𝔸) (effD16 𝔸)) {Γ : Ctx sigD16} {k : sigD16.LTy}
    {L : LTyRD16 (thrD16 𝔸).parts Γ k} {r r' : CTmD16 (thrD16 𝔸) Γ k .reg} {P : CAssnD16 (thrD16 𝔸) Γ}
    (h : CDerOnD16 (specsD16 𝔸) (effD16 𝔸) (axD16 𝔸) R (.eqReg true L r r' P)) :
    Pool.Fill.CtxEqRev (modelD16 𝔸).Mt (thrD16 𝔸).sem (regTyD16 L P) ∅ (regFillD16 r) (regFillD16 r') := by
  obtain ⟨hv, hv', hp⟩ := CEqD16.poolEqAt_std_of_thr hDet hU hThr h
  exact PoolEqAtD16.ctxEq equivariantD16 noInventD16 Heap.w1 localActD16 hv hv' hp

/-- (T3) on the equation of `Std/EqExample.lean`. -/
theorem prog3_ctxEqD16 :
    Pool.Fill.CtxEqRev (modelD16 𝔸).Mt (thrD16 𝔸).sem (regTyD16 lty7D16 (Ref.obsAD16 (thrD16 𝔸) [] ⊤ ∅)) ∅
      (regFillD16 (prog3D16 (𝔸 := 𝔸))) (regFillD16 exit7D16) :=
  CEqD16.ctxEq_std_inner (prog3_eqD16 false)

end Std

end SSA
