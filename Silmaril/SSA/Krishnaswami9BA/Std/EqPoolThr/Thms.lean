module

public import Silmaril.SSA.KrishnaswamiB387.Std.EqPoolThr.Thms
public import Silmaril.SSA.Krishnaswami9BA.Std.EqPoolHoles.Thms
public import Silmaril.SSA.Krishnaswami9BA.Std.EqTEqCtx.Thms
public import Silmaril.SSA.Krishnaswami9BA.Thread.PoolLawGoals.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/EqPoolThr.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Std

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- **The laws of threads and locks hold of the pools of the standard model.** -/
theorem poolThreadLaws_std9BA : PoolThreadLaws9BA (thrD16 𝔸) (effSemD16 𝔸) (eff9BA 𝔸) :=
  poolThreadLaws9BA equivariantD16 noInventD16 Heap.w1 localActD16 (effSemD16 𝔸) (eff9BA 𝔸)

/-- **The equality of pools of the standard model satisfies every law**, those of threads and
locks too, with the heap equations as its axioms. -/
theorem sat_poolEq_proved9BA : (poolEqD16 𝔸).Sat9BA (effSemD16 𝔸) (eff9BA 𝔸) (ax9BA 𝔸) true :=
  sat_poolEq_of_thr9BA poolThreadLaws_std9BA

/-- **(T2) at the standard model, for pools, with the laws of threads and locks**: an equation
derived with the rules `R` holds of the equality of pools.  If `R true` has the rule `det`, or
`fix-unif`, the equality of pools is to have what the rule asks; nothing is asked for the rules of
`R false`, nor for `fix-unif` for names. -/
theorem CEq9BA.sound_std {R : Bool → CRuleD16 → Prop}
    (hDet : R true .det → (poolEqD16 𝔸).DetSound9BA (effSemD16 𝔸)) (hU : R true .fixUnif → (poolEqD16 𝔸).Unif)
    {j : CEqJ9BA (thrD16 𝔸)} (h : CDerOn9BA (specsD16 𝔸) (eff9BA 𝔸) (ax9BA 𝔸) R (j.judg true)) :
    j.Holds (poolEqD16 𝔸) :=
  CEq9BA.sound_std_of_thr hDet hU poolThreadLaws_std9BA h

/-- A derived equation between regions of the standard model, with the laws of threads and locks:
both sides are valid, and their pools show the same at each part of the precondition. -/
theorem CEq9BA.poolEqAt_std {R : Bool → CRuleD16 → Prop}
    (hDet : R true .det → (poolEqD16 𝔸).DetSound9BA (effSemD16 𝔸)) (hU : R true .fixUnif → (poolEqD16 𝔸).Unif)
    {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy} {L : LTyRD16 (thrD16 𝔸).parts Γ k}
    {r r' : CTm9BA (thrD16 𝔸) Γ ξ k .reg}
    {P : CAssnD16 (thrD16 𝔸) Γ} (h : CDerOn9BA (specsD16 𝔸) (eff9BA 𝔸) (ax9BA 𝔸) R (.eqReg true L r r' P)) :
    CValidReg9BA L r P ∧ CValidReg9BA L r' P ∧ PoolEqAt9BA r r' P :=
  CEq9BA.poolEqAt_std_of_thr hDet hU poolThreadLaws_std9BA h

/-- (T3) at the standard model, for an equation between regions derived with the laws of threads
and locks: no program with holes that is safe at the type tells the two regions apart. -/
theorem CEq9BA.ctxEq_std {R : Bool → CRuleD16 → Prop}
    (hDet : R true .det → (poolEqD16 𝔸).DetSound9BA (effSemD16 𝔸)) (hU : R true .fixUnif → (poolEqD16 𝔸).Unif)
    {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy} {L : LTyRD16 (thrD16 𝔸).parts Γ k}
    {r r' : CTm9BA (thrD16 𝔸) Γ ξ k .reg}
    {P : CAssnD16 (thrD16 𝔸) Γ} (h : CDerOn9BA (specsD16 𝔸) (eff9BA 𝔸) (ax9BA 𝔸) R (.eqReg true L r r' P)) :
    Pool.Fill.CtxEqRev (modelD16 𝔸).Mt (thrD16 𝔸).sem (regTyD16 L P) ∅ (regFill9BA r) (regFill9BA r') :=
  CEq9BA.ctxEq_std_of_thr hDet hU poolThreadLaws_std9BA h

/-- **Contextual equivalence at the standard model, with the laws of threads and locks**: an
equation between regions derived with the rules `R`, in a context typed with any rules, gives the
same `out` of the two programs, and it is not a fault.  If `R true` has the rule `det`, or
`fix-unif`, the equality of pools is to have what the rule asks. -/
theorem CEq9BA.out_ctx_std {R R' : Bool → CRuleD16 → Prop}
    (hDet : R true .det → (poolEqD16 𝔸).DetSound9BA (effSemD16 𝔸)) (hU : R true .fixUnif → (poolEqD16 𝔸).Unif)
    {Γ' : Ctx sigD16} {ξ' : Comp Γ'} {l' : sigD16.LTy} {L' : LTyRD16 (thrD16 𝔸).parts Γ' l'}
    {r r' : CTm9BA (thrD16 𝔸) Γ' ξ' l' .reg} {P' : CAssnD16 (thrD16 𝔸) Γ'}
    (h : CDerOn9BA (specsD16 𝔸) (eff9BA 𝔸) (ax9BA 𝔸) R (.eqReg true L' r r' P'))
    {Γ : Ctx sigD16} {ξ : Comp Γ} {l : sigD16.LTy} {L : LTyRD16 (thrD16 𝔸).parts Γ l}
    {C : CCtx9BA (thrD16 𝔸) Γ' ξ' l' Γ ξ l .reg} {P : CAssnD16 (thrD16 𝔸) Γ}
    (hC : CCtxDer9BA (specsD16 𝔸) (eff9BA 𝔸) (ax9BA 𝔸) R' L' P' (.reg L C P))
    (γ : (modelD16 𝔸).env Γ) {h₀ g w : Heap 𝔸} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 (Heap 𝔸) (thrD16 𝔸).Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    (modelD16 𝔸).Mt.withSched.out (run (St.init (Tree.forget ((C.plug r).den γ)))) w =
        (modelD16 𝔸).Mt.withSched.out (run (St.init (Tree.forget ((C.plug r').den γ)))) w ∧
      ¬ (modelD16 𝔸).Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w :=
  CEq9BA.out_ctx_std_of_thr hDet hU poolThreadLaws_std9BA h hC γ hp hj

end Std

end SSA
