module

public import Silmaril.SSA.KrishnaswamiValidity.Std.EqPoolHoles.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqPoolHolesT3.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Std.EqPoolRoCut.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/EqPoolHoles.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace SC.Std

open _root_.SSA.Std

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- **(T3) at the standard model**, for an equation between regions derived with no law of threads
and locks, with any rules: no program with holes that is safe at the type tells the two regions
apart. -/
theorem CEq.ctxEq_std_inner {R : Bool → CRuleD16 → Prop} {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy}
    {L : LTyR (thr 𝔸).parts Γ k} {r r' : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ}
    (h : CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) R (.eqReg false L r r' P)) :
    Pool.Fill.CtxEqRev (model 𝔸).Mt (thr 𝔸).sem (regTy L P) ∅ (regFill r) (regFill r') := by
  obtain ⟨hv, hv', hp⟩ := CEq.poolEqAt_std_inner h
  exact PoolEqAt.ctxEq equivariantD16 noInventD16 Heap.w1 localActD16 hv hv' hp

/-- (T3) at the standard model, for an equation between regions derived with the laws of threads
and locks, from these laws for pools: no program with holes that is safe at the type tells the two
regions apart. -/
theorem CEq.ctxEq_std_of_thr {R : Bool → CRuleD16 → Prop}
    (hDet : R true .det → (poolEq 𝔸).DetSound (effSem 𝔸)) (hU : R true .fixUnif → (poolEq 𝔸).Unif)
    (hThr : PoolThreadLaws (thr 𝔸) (effSem 𝔸) (eff 𝔸)) {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy}
    {L : LTyR (thr 𝔸).parts Γ k} {r r' : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ}
    (h : CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) R (.eqReg true L r r' P)) :
    Pool.Fill.CtxEqRev (model 𝔸).Mt (thr 𝔸).sem (regTy L P) ∅ (regFill r) (regFill r') := by
  obtain ⟨hv, hv', hp⟩ := CEq.poolEqAt_std_of_thr hDet hU hThr h
  exact PoolEqAt.ctxEq equivariantD16 noInventD16 Heap.w1 localActD16 hv hv' hp

/-- (T3) on the equation of `SC/Std/EqExample.lean`. -/
theorem prog3_ctxEq :
    Pool.Fill.CtxEqRev (model 𝔸).Mt (thr 𝔸).sem (regTy lty7 (Ref.obsA (thr 𝔸) [] ⊤ ∅)) ∅
      (regFill (prog3 (𝔸 := 𝔸))) (regFill exit7) :=
  CEq.ctxEq_std_inner (prog3_eq false)

end SC.Std

end SSA.Designated
