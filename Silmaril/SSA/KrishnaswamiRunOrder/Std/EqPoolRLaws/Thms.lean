module

public import Silmaril.SSA.KrishnaswamiRunTriples.Std.EqPoolRLaws.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Std.EqPoolRoCut.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Thread.PoolLawGoals.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/EqPoolRLaws.lean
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

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy}

/-- An equation between regions of the standard model derived with no law of threads and locks,
with any rules: both sides are valid, and their pools are equal on runs at each part of the
precondition. -/
theorem CEq.poolEqAtR_std_inner {R : Bool → CRuleD16 → Prop} {L : LTyR (thr 𝔸).parts Γ k}
    {r r' : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (.eqReg false L r r' P)) :
    CValidReg L r P ∧ CValidReg L r' P ∧ PoolEqAtR r r' P :=
  ceqReg_poolEq_iff.1 (CEq.sound_std_inner (j := .reg L r r' P) h)

/-- **Every law, for pools on runs, at the standard model**: for each instance of a law whose two
sides are valid, the pools of the two sides are equal on runs at each part of the precondition.
There is no hypothesis. -/
theorem poolEqAtR_law_std {L : LTyR (thr 𝔸).parts Γ k} {s s' : CTm (thr 𝔸) Γ ξ k .reg}
    {P : CAssn (thr 𝔸) Γ}
    (hl : RunOrder.Ref.CLaw (eff 𝔸) (ax 𝔸) (fun j => j.Valid (effSem 𝔸)) true L s s' P)
    (hv : CValidReg L s P) (hv' : CValidReg L s' P) : PoolEqAtR s s' P :=
  poolEqAtR_law equivariantD16 noInventD16 Heap.w1 not_blocked localActD16
    (fun h hv hv' => poolEqAtR_ax h hv hv') poolThreadLawsR_std hl hv hv'

end SC.Std

end SSA.RunOrder
