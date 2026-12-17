module

public import Silmaril.SSA.KrishnaswamiStageOps.Std.EqPoolThr.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Std.EqPoolHolesR.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Std.EqTEqCtx.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/EqPoolThr.lean
   Revision aec6fb553e800aebde68380dab7b86ef6da49fba. See docs/ssa/ssa-v2/krishnaswami-run-order.md. -/

@[expose] public section

namespace SSA.RunOrder

open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace SC.Std

open _root_.SSA.Std (equivariantD16 localActD16 noInventD16 sigD16)
open _root_.SSA.Designated.SC.Std

open _root_.SSA.RunOrder.Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- **The laws of threads and locks hold of the pools of the standard model**, in the order of four
clauses.  On runs: `poolThreadLawsR_std`. -/
theorem poolThreadLaws_std : RunOrder.Ref.PoolThreadLaws (thr 𝔸) (effSem 𝔸) (eff 𝔸) :=
  RunOrder.Ref.poolThreadLaws equivariantD16 noInventD16 Heap.w1 localActD16 (effSem 𝔸) (eff 𝔸)

/-- **The equality of pools of the standard model satisfies every law**, those of threads and
locks too, with the heap equations as its axioms. -/
theorem sat_poolEq_proved : (poolEq 𝔸).SatRun (effSem 𝔸) (eff 𝔸) (ax 𝔸) true :=
  sat_poolEq_of_thr poolThreadLawsR_std

/-- **(T2) at the standard model, for pools, with the laws of threads and locks**: an equation
derived with the rules `R` holds of the equality of pools.  If `R true` has the rule `det`, or
`fix-unif`, the equality of pools is to have what the rule asks; nothing is asked for the rules of
`R false`, nor for `fix-unif` for names. -/
theorem CEq.sound_std {R : Bool → CRuleD16 → Prop}
    (hDet : R true .det → (poolEq 𝔸).DetSound (effSem 𝔸)) (hU : R true .fixUnif → (poolEq 𝔸).Unif)
    {j : CEqJ (thr 𝔸)} (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (j.judg true)) :
    j.Holds (poolEq 𝔸) :=
  CEq.sound_std_of_thr hDet hU poolThreadLawsR_std h

/-- A derived equation between regions of the standard model, with the laws of threads and locks:
both sides are valid, and their pools are equal on runs at each part of the precondition: they show
the same, and each is stuck where the other is. -/
theorem CEq.poolEqAtR_std {R : Bool → CRuleD16 → Prop}
    (hDet : R true .det → (poolEq 𝔸).DetSound (effSem 𝔸)) (hU : R true .fixUnif → (poolEq 𝔸).Unif)
    {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy} {L : LTyR (thr 𝔸).parts Γ k}
    {r r' : CTm (thr 𝔸) Γ ξ k .reg}
    {P : CAssn (thr 𝔸) Γ} (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (.eqReg true L r r' P)) :
    CValidReg L r P ∧ CValidReg L r' P ∧ PoolEqAtR r r' P :=
  ceqReg_poolEq_iff.1 (CEq.sound_std hDet hU (j := .reg L r r' P) h)

/-- A derived equation between regions of the standard model, with the laws of threads and locks:
both sides are valid, and their pools show the same at each part of the precondition. -/
theorem CEq.poolEqAt_std {R : Bool → CRuleD16 → Prop}
    (hDet : R true .det → (poolEq 𝔸).DetSound (effSem 𝔸)) (hU : R true .fixUnif → (poolEq 𝔸).Unif)
    {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy} {L : LTyR (thr 𝔸).parts Γ k}
    {r r' : CTm (thr 𝔸) Γ ξ k .reg}
    {P : CAssn (thr 𝔸) Γ} (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (.eqReg true L r r' P)) :
    CValidReg L r P ∧ CValidReg L r' P ∧ PoolEqAt r r' P :=
  CEq.poolEqAt_std_of_thr hDet hU poolThreadLawsR_std h

/-- (T3) at the standard model, for an equation between regions derived with the laws of threads
and locks: no program with holes that is safe at the type tells the two regions apart. -/
theorem CEq.ctxEq_std {R : Bool → CRuleD16 → Prop}
    (hDet : R true .det → (poolEq 𝔸).DetSound (effSem 𝔸)) (hU : R true .fixUnif → (poolEq 𝔸).Unif)
    {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy} {L : LTyR (thr 𝔸).parts Γ k}
    {r r' : CTm (thr 𝔸) Γ ξ k .reg}
    {P : CAssn (thr 𝔸) Γ} (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (.eqReg true L r r' P)) :
    Pool.Fill.CtxEqRev (model 𝔸).Mt (thr 𝔸).sem (regTy L P) ∅ (regFill r) (regFill r') :=
  CEq.ctxEq_std_of_thr hDet hU poolThreadLawsR_std h

/-- **(T3) for `out⁺` at the standard model**, for an equation between regions derived with the
laws of threads and locks: no program with holes that is safe at the type tells the two regions
apart, by its results, its divergence or its deadlocks. -/
theorem CEq.ctxEqR_std {R : Bool → CRuleD16 → Prop}
    (hDet : R true .det → (poolEq 𝔸).DetSound (effSem 𝔸)) (hU : R true .fixUnif → (poolEq 𝔸).Unif)
    {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy} {L : LTyR (thr 𝔸).parts Γ k}
    {r r' : CTm (thr 𝔸) Γ ξ k .reg}
    {P : CAssn (thr 𝔸) Γ} (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (.eqReg true L r r' P)) :
    Pool.Fill.CtxEqR (model 𝔸).Mt (thr 𝔸).sem (regTy L P) ∅ (regFill r) (regFill r') := by
  obtain ⟨hv, hv', hp⟩ := CEq.poolEqAtR_std hDet hU h
  exact PoolEqAtR.ctxEqR equivariantD16 noInventD16 Heap.w1 not_blocked localActD16 hv hv' hp

/-- **Contextual equivalence at the standard model, with the laws of threads and locks**: an
equation between regions derived with the rules `R`, in a context typed with any rules, gives the
same `out` of the two programs, and it is not a fault.  If `R true` has the rule `det`, or
`fix-unif`, the equality of pools is to have what the rule asks. -/
theorem CEq.out_ctx_std {R R' : Bool → CRuleD16 → Prop}
    (hDet : R true .det → (poolEq 𝔸).DetSound (effSem 𝔸)) (hU : R true .fixUnif → (poolEq 𝔸).Unif)
    {Γ' : Ctx sigD16} {ξ' : Comp Γ'} {l' : sigD16.LTy} {L' : LTyR (thr 𝔸).parts Γ' l'}
    {r r' : CTm (thr 𝔸) Γ' ξ' l' .reg} {P' : CAssn (thr 𝔸) Γ'}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (.eqReg true L' r r' P'))
    {Γ : Ctx sigD16} {ξ : Comp Γ} {l : sigD16.LTy} {L : LTyR (thr 𝔸).parts Γ l}
    {C : CCtx (thr 𝔸) Γ' ξ' l' Γ ξ l .reg} {P : CAssn (thr 𝔸) Γ}
    (hC : CCtxDer (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R' L' P' (.reg L C P))
    (γ : (model 𝔸).env Γ) {h₀ g w : Heap 𝔸} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    (model 𝔸).Mt.withSched.out (run (St.init (Tree.forget ((C.plug r).den γ)))) w =
        (model 𝔸).Mt.withSched.out (run (St.init (Tree.forget ((C.plug r').den γ)))) w ∧
      ¬ (model 𝔸).Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w :=
  CEq.out_ctx_std_of_thr hDet hU poolThreadLawsR_std h hC γ hp hj

end SC.Std

end SSA.RunOrder
