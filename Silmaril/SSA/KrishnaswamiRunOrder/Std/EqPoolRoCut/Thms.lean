module

public import Silmaril.SSA.KrishnaswamiStageOps.Std.EqPoolRoCut.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Std.EqPoolR.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Std.EqTEq.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Std.EqExample.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Conc.EqPoolRLaw.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Conc.EqPoolHolesR.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/EqPoolRoCut.lean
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

/-- **The equality of pools of the standard model satisfies the laws that are not laws of threads
and locks**, with the heap equations as its axioms. -/
theorem sat_poolEq_inner_proved : (poolEq 𝔸).SatRun (effSem 𝔸) (eff 𝔸) (ax 𝔸) false :=
  sat_ofPoolR_inner equivariantD16 noInventD16 Heap.w1 not_blocked localActD16
    fun h hv hv' => poolEqAtR_ax h hv hv'

/-- **(T2) at the standard model, for pools**, for an equation derived with no law of threads and
locks, with any rules, `eq-effect`, `det` and `fix-unif` too: it holds of the equality of pools.
There is no hypothesis. -/
theorem CEq.sound_std_inner {R : Bool → CRuleD16 → Prop} {j : CEqJ (thr 𝔸)}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (j.judg false)) : j.Holds (poolEq 𝔸) :=
  CDerOn.eq_sound_poolR_inner equivariantD16 noInventD16 Heap.w1 not_blocked localActD16 specs_valid
    (eff_actValid 𝔸) (fun h hv hv' => teqAt_ax h hv hv') h

/-- An equation between regions of the standard model derived with no law of threads and locks,
with any rules: both sides are valid, and their pools show the same at each part of the
precondition. -/
theorem CEq.poolEqAt_std_inner {R : Bool → CRuleD16 → Prop} {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy}
    {L : LTyR (thr 𝔸).parts Γ k} {r r' : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (.eqReg false L r r' P)) :
    CValidReg L r P ∧ CValidReg L r' P ∧ PoolEqAt r r' P := by
  obtain ⟨hv, hv', hp⟩ := ceqReg_poolEq_iff.1 (CEq.sound_std_inner (j := .reg L r r' P) h)
  exact ⟨hv, hv', hp.poolEqAt⟩

/-! ## With the laws of threads and locks -/

/-- The equality of pools of the standard model satisfies every law, from the laws of threads and
locks on runs. -/
theorem sat_poolEq_of_thr (hThr : PoolThreadLawsR (thr 𝔸) (effSem 𝔸) (eff 𝔸)) :
    (poolEq 𝔸).SatRun (effSem 𝔸) (eff 𝔸) (ax 𝔸) true :=
  sat_ofPoolR equivariantD16 noInventD16 Heap.w1 not_blocked localActD16
    (fun h hv hv' => poolEqAtR_ax h hv hv') hThr

/-- **(T2) at the standard model, for pools, from the laws of threads and locks**: an equation
derived with the rules `R` holds of the equality of pools.  The derivation may use the rules
`eq-effect`: their equation has no law of threads.  If `R true` has the rule `det`, or `fix-unif`,
the equality of pools is to have what the rule asks; nothing is asked for the rules of `R false`,
nor for `fix-unif` for names. -/
theorem CEq.sound_std_of_thr {R : Bool → CRuleD16 → Prop}
    (hDet : R true .det → (poolEq 𝔸).DetSound (effSem 𝔸)) (hU : R true .fixUnif → (poolEq 𝔸).Unif)
    (hThr : PoolThreadLawsR (thr 𝔸) (effSem 𝔸) (eff 𝔸)) {j : CEqJ (thr 𝔸)}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (j.judg true)) : j.Holds (poolEq 𝔸) :=
  CDerOn.eq_sound_poolR_thr equivariantD16 noInventD16 Heap.w1 localActD16 specs_valid (eff_actValid 𝔸)
    (fun h hv hv' => teqAt_ax h hv hv') (fun _ => sat_poolEq_of_thr hThr) hDet hU h

/-- A derived equation between regions of the standard model: both sides are valid, and their
pools show the same at each part of the precondition, from the laws of threads and locks. -/
theorem CEq.poolEqAt_std_of_thr {R : Bool → CRuleD16 → Prop}
    (hDet : R true .det → (poolEq 𝔸).DetSound (effSem 𝔸)) (hU : R true .fixUnif → (poolEq 𝔸).Unif)
    (hThr : PoolThreadLawsR (thr 𝔸) (effSem 𝔸) (eff 𝔸)) {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy}
    {L : LTyR (thr 𝔸).parts Γ k} {r r' : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (.eqReg true L r r' P)) :
    CValidReg L r P ∧ CValidReg L r' P ∧ PoolEqAt r r' P := by
  obtain ⟨hv, hv', hp⟩ :=
    ceqReg_poolEq_iff.1 (CEq.sound_std_of_thr hDet hU hThr (j := .reg L r r' P) h)
  exact ⟨hv, hv', hp.poolEqAt⟩

end SC.Std

end SSA.RunOrder
