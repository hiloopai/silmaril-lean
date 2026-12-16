module

public import Silmaril.SSA.KrishnaswamiDec16.Std.EqPoolHoles.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Std.EqTEqCtx.Thms
public import Silmaril.SSA.KrishnaswamiB387.Thread.PoolLawGoals.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/EqPoolThr.lean
   Revision b38772309c535fd1b8fd0c80639f50b3617641aa. See docs/ssa/guides/ssa-krishnaswami-b387.md. -/

/-!
# Pool equations at the standard model

`SSA.Std.poolThreadLaws_std` discharges the thread and lock obligations.
The outer determinism and uniformity rules retain their separate hypotheses.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Std

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- **The laws of threads and locks hold of the pools of the standard model.** -/
theorem poolThreadLaws_std : PoolThreadLawsD16 (thrD16 𝔸) (effSemD16 𝔸) (effD16 𝔸) :=
  poolThreadLaws equivariantD16 noInventD16 Heap.w1 localActD16 (effSemD16 𝔸) (effD16 𝔸)

/-- **The equality of pools of the standard model satisfies every law**, those of threads and
locks too, with the heap equations as its axioms. -/
theorem sat_poolEq_proved : (poolEqD16 𝔸).Sat (effSemD16 𝔸) (effD16 𝔸) (axD16 𝔸) true :=
  sat_poolEq_of_thrD16 poolThreadLaws_std

/-- **(T2) at the standard model, for pools, with the laws of threads and locks**: an equation
derived with the rules `R` holds of the equality of pools.  If `R true` has the rule `det`, or
`fix-unif`, the equality of pools is to have what the rule asks; nothing is asked for the rules of
`R false`, nor for `fix-unif` for names. -/
theorem CEqD16.sound_std {R : Bool → CRuleD16 → Prop}
    (hDet : R true .det → (poolEqD16 𝔸).DetSound (effSemD16 𝔸)) (hU : R true .fixUnif → (poolEqD16 𝔸).Unif)
    {j : CEqJD16 (thrD16 𝔸)} (h : CDerOnD16 (specsD16 𝔸) (effD16 𝔸) (axD16 𝔸) R (j.judg true)) :
    j.Holds (poolEqD16 𝔸) :=
  CEqD16.sound_std_of_thr hDet hU poolThreadLaws_std h

/-- A derived equation between regions of the standard model, with the laws of threads and locks:
both sides are valid, and their pools show the same at each part of the precondition. -/
theorem CEqD16.poolEqAt_std {R : Bool → CRuleD16 → Prop}
    (hDet : R true .det → (poolEqD16 𝔸).DetSound (effSemD16 𝔸)) (hU : R true .fixUnif → (poolEqD16 𝔸).Unif)
    {Γ : Ctx sigD16} {k : sigD16.LTy} {L : LTyRD16 (thrD16 𝔸).parts Γ k} {r r' : CTmD16 (thrD16 𝔸) Γ k .reg}
    {P : CAssnD16 (thrD16 𝔸) Γ} (h : CDerOnD16 (specsD16 𝔸) (effD16 𝔸) (axD16 𝔸) R (.eqReg true L r r' P)) :
    CValidRegD16 L r P ∧ CValidRegD16 L r' P ∧ PoolEqAtD16 r r' P :=
  CEqD16.poolEqAt_std_of_thr hDet hU poolThreadLaws_std h

/-- (T3) at the standard model, for an equation between regions derived with the laws of threads
and locks: no program with holes that is safe at the type tells the two regions apart. -/
theorem CEqD16.ctxEq_std {R : Bool → CRuleD16 → Prop}
    (hDet : R true .det → (poolEqD16 𝔸).DetSound (effSemD16 𝔸)) (hU : R true .fixUnif → (poolEqD16 𝔸).Unif)
    {Γ : Ctx sigD16} {k : sigD16.LTy} {L : LTyRD16 (thrD16 𝔸).parts Γ k} {r r' : CTmD16 (thrD16 𝔸) Γ k .reg}
    {P : CAssnD16 (thrD16 𝔸) Γ} (h : CDerOnD16 (specsD16 𝔸) (effD16 𝔸) (axD16 𝔸) R (.eqReg true L r r' P)) :
    Pool.Fill.CtxEqRev (modelD16 𝔸).Mt (thrD16 𝔸).sem (regTyD16 L P) ∅ (regFillD16 r) (regFillD16 r') :=
  CEqD16.ctxEq_std_of_thr hDet hU poolThreadLaws_std h

/-- **Contextual equivalence at the standard model, with the laws of threads and locks**: an
equation between regions derived with the rules `R`, in a context typed with any rules, gives the
same `out` of the two programs, and it is not a fault.  If `R true` has the rule `det`, or
`fix-unif`, the equality of pools is to have what the rule asks. -/
theorem CEqD16.out_ctx_std {R R' : Bool → CRuleD16 → Prop}
    (hDet : R true .det → (poolEqD16 𝔸).DetSound (effSemD16 𝔸)) (hU : R true .fixUnif → (poolEqD16 𝔸).Unif)
    {Γ' : Ctx sigD16} {l' : sigD16.LTy} {L' : LTyRD16 (thrD16 𝔸).parts Γ' l'}
    {r r' : CTmD16 (thrD16 𝔸) Γ' l' .reg} {P' : CAssnD16 (thrD16 𝔸) Γ'}
    (h : CDerOnD16 (specsD16 𝔸) (effD16 𝔸) (axD16 𝔸) R (.eqReg true L' r r' P'))
    {Γ : Ctx sigD16} {l : sigD16.LTy} {L : LTyRD16 (thrD16 𝔸).parts Γ l}
    {C : CCtxD16 (thrD16 𝔸) Γ' l' Γ l .reg} {P : CAssnD16 (thrD16 𝔸) Γ}
    (hC : CCtxDerD16 (specsD16 𝔸) (effD16 𝔸) (axD16 𝔸) R' L' P' (.reg L C P))
    (γ : (modelD16 𝔸).env Γ) {h₀ g w : Heap 𝔸} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 (Heap 𝔸) (thrD16 𝔸).Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    (modelD16 𝔸).Mt.withSched.out (run (St.init (Tree.forget ((C.plug r).den γ)))) w =
        (modelD16 𝔸).Mt.withSched.out (run (St.init (Tree.forget ((C.plug r').den γ)))) w ∧
      ¬ (modelD16 𝔸).Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w :=
  CEqD16.out_ctx_std_of_thr hDet hU poolThreadLaws_std h hC γ hp hj

end Std

end SSA
