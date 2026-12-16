module

public import Silmaril.SSA.Krishnaswami9BA.Std.EqPoolThr.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Std.EqPoolHoles.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Std.EqTEqCtx.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Thread.PoolLawGoals.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/EqPoolThr.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Std

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- **The laws of threads and locks hold of the pools of the standard model.** -/
theorem Graded.poolThreadLaws_std : Graded.PoolThreadLaws (thrD16 𝔸) (effSemD16 𝔸) (Graded.eff 𝔸) :=
  Graded.poolThreadLaws equivariantD16 noInventD16 Heap.w1 localActD16 (effSemD16 𝔸) (Graded.eff 𝔸)

/-- **The equality of pools of the standard model satisfies every law**, those of threads and
locks too, with the heap equations as its axioms. -/
theorem Graded.sat_poolEq_proved : (poolEqD16 𝔸).SatGraded (effSemD16 𝔸) (Graded.eff 𝔸) (ax9BA 𝔸) true :=
  Graded.sat_poolEq_of_thr Graded.poolThreadLaws_std

/-- **(T2) at the standard model, for pools, with the laws of threads and locks**: an equation
derived with the rules `R` holds of the equality of pools.  If `R true` has the rule `det`, or
`fix-unif`, the equality of pools is to have what the rule asks; nothing is asked for the rules of
`R false`, nor for `fix-unif` for names. -/
theorem Graded.CEq.sound_std {R : Bool → CRuleD16 → Prop}
    (hDet : R true .det → (poolEqD16 𝔸).DetSound9BA (effSemD16 𝔸)) (hU : R true .fixUnif → (poolEqD16 𝔸).Unif)
    {j : CEqJ9BA (thrD16 𝔸)} (h : Graded.CDerOn (specsD16 𝔸) (Graded.eff 𝔸) (ax9BA 𝔸) R (j.judgGraded true)) :
    j.Holds (poolEqD16 𝔸) :=
  Graded.CEq.sound_std_of_thr hDet hU Graded.poolThreadLaws_std h

/-- A derived equation between regions of the standard model, with the laws of threads and locks:
both sides are valid, and their pools show the same at each part of the precondition. -/
theorem Graded.CEq.poolEqAt_std {R : Bool → CRuleD16 → Prop}
    (hDet : R true .det → (poolEqD16 𝔸).DetSound9BA (effSemD16 𝔸)) (hU : R true .fixUnif → (poolEqD16 𝔸).Unif)
    {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy} {L : LTyRD16 (thrD16 𝔸).parts Γ k}
    {r r' : CTm9BA (thrD16 𝔸) Γ ξ k .reg}
    {P : CAssnD16 (thrD16 𝔸) Γ} (h : Graded.CDerOn (specsD16 𝔸) (Graded.eff 𝔸) (ax9BA 𝔸) R (.eqReg true L r r' P)) :
    CValidReg9BA L r P ∧ CValidReg9BA L r' P ∧ PoolEqAt9BA r r' P :=
  Graded.CEq.poolEqAt_std_of_thr hDet hU Graded.poolThreadLaws_std h

/-- (T3) at the standard model, for an equation between regions derived with the laws of threads
and locks: no program with holes that is safe at the type tells the two regions apart. -/
theorem Graded.CEq.ctxEq_std {R : Bool → CRuleD16 → Prop}
    (hDet : R true .det → (poolEqD16 𝔸).DetSound9BA (effSemD16 𝔸)) (hU : R true .fixUnif → (poolEqD16 𝔸).Unif)
    {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy} {L : LTyRD16 (thrD16 𝔸).parts Γ k}
    {r r' : CTm9BA (thrD16 𝔸) Γ ξ k .reg}
    {P : CAssnD16 (thrD16 𝔸) Γ} (h : Graded.CDerOn (specsD16 𝔸) (Graded.eff 𝔸) (ax9BA 𝔸) R (.eqReg true L r r' P)) :
    Pool.Fill.CtxEqRev (modelD16 𝔸).Mt (thrD16 𝔸).sem (regTyD16 L P) ∅ (regFill9BA r) (regFill9BA r') :=
  Graded.CEq.ctxEq_std_of_thr hDet hU Graded.poolThreadLaws_std h

/-- **Contextual equivalence at the standard model, with the laws of threads and locks**: an
equation between regions derived with the rules `R`, in a context typed with any rules, gives the
same `out` of the two programs, and it is not a fault.  If `R true` has the rule `det`, or
`fix-unif`, the equality of pools is to have what the rule asks. -/
theorem Graded.CEq.out_ctx_std {R R' : Bool → CRuleD16 → Prop}
    (hDet : R true .det → (poolEqD16 𝔸).DetSound9BA (effSemD16 𝔸)) (hU : R true .fixUnif → (poolEqD16 𝔸).Unif)
    {Γ' : Ctx sigD16} {ξ' : Comp Γ'} {l' : sigD16.LTy} {L' : LTyRD16 (thrD16 𝔸).parts Γ' l'}
    {r r' : CTm9BA (thrD16 𝔸) Γ' ξ' l' .reg} {P' : CAssnD16 (thrD16 𝔸) Γ'}
    (h : Graded.CDerOn (specsD16 𝔸) (Graded.eff 𝔸) (ax9BA 𝔸) R (.eqReg true L' r r' P'))
    {Γ : Ctx sigD16} {ξ : Comp Γ} {l : sigD16.LTy} {L : LTyRD16 (thrD16 𝔸).parts Γ l}
    {C : CCtx9BA (thrD16 𝔸) Γ' ξ' l' Γ ξ l .reg} {P : CAssnD16 (thrD16 𝔸) Γ}
    (hC : Graded.CCtxDer (specsD16 𝔸) (Graded.eff 𝔸) (ax9BA 𝔸) R' L' P' (.reg L C P))
    (γ : (modelD16 𝔸).env Γ) {h₀ g w : Heap 𝔸} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 (Heap 𝔸) (thrD16 𝔸).Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    (modelD16 𝔸).Mt.withSched.out (run (St.init (Tree.forget ((C.plug r).den γ)))) w =
        (modelD16 𝔸).Mt.withSched.out (run (St.init (Tree.forget ((C.plug r').den γ)))) w ∧
      ¬ (modelD16 𝔸).Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w :=
  Graded.CEq.out_ctx_std_of_thr hDet hU Graded.poolThreadLaws_std h hC γ hp hj

end Std

end SSA
