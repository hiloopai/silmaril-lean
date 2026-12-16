module

public import Silmaril.SSA.KrishnaswamiValidity.Std.EqPoolRoCut.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqPoolRoCutLaw.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqTEqSound.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Std.EqExample.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Std.EqTEq.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/EqPoolRoCut.lean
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

/-- The bridge at the standard model. -/
theorem poolBridge_std : PoolBridge (thr 𝔸) := poolBridge (thr 𝔸) equivariantD16 noInventD16 Heap.w1

/-- The congruence for loops at the standard model. -/
theorem poolDaggerLe_std : PoolDaggerLe (thr 𝔸) :=
  poolDaggerLe (thr 𝔸) equivariantD16 noInventD16 Heap.w1 localActD16

/-- `discard`, `duplicate` and `commute-ro` at the standard model. -/
theorem poolRoLaws_proved : PoolRoLaws (thr 𝔸) (effSem 𝔸) (eff 𝔸) :=
  poolRoLaws equivariantD16 noInventD16 Heap.w1 localActD16

/-- **The equality of pools of the standard model satisfies the laws that are not laws of threads
and locks**, with the heap equations as its axioms. -/
theorem sat_poolEq_inner_proved : (poolEq 𝔸).Sat (effSem 𝔸) (eff 𝔸) (ax 𝔸) false :=
  sat_ofPool_inner equivariantD16 noInventD16 Heap.w1 localActD16 fun h hv hv' => poolEqAt_ax h hv hv'

/-- **(T2) at the standard model, for pools**, for an equation derived with no law of threads and
locks, with any rules, `eq-effect`, `det` and `fix-unif` too: it holds of the equality of pools.
There is no hypothesis. -/
theorem CEq.sound_std_inner {R : Bool → CRuleD16 → Prop} {j : CEqJ (thr 𝔸)}
    (h : CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) R (j.judg false)) : j.Holds (poolEq 𝔸) :=
  CDerOn.eq_sound_pool_inner equivariantD16 noInventD16 Heap.w1 localActD16 specs_valid (eff_actValid 𝔸)
    (fun h hv hv' => teqAt_ax h hv hv') h

/-- An equation between regions of the standard model derived with no law of threads and locks,
with any rules: both sides are valid, and their pools show the same at each part of the
precondition. -/
theorem CEq.poolEqAt_std_inner {R : Bool → CRuleD16 → Prop} {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy}
    {L : LTyR (thr 𝔸).parts Γ k} {r r' : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ}
    (h : CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) R (.eqReg false L r r' P)) :
    CValidReg L r P ∧ CValidReg L r' P ∧ PoolEqAt r r' P :=
  CDerOn.poolEqAt_inner equivariantD16 noInventD16 Heap.w1 localActD16 specs_valid (eff_actValid 𝔸)
    (fun h hv hv' => teqAt_ax h hv hv') h

/-- (T2) on the equation of `SC/Std/EqExample.lean`: both programs are valid, and their pools show
the same at each part of `obs(⊤, ∅)`. -/
theorem prog3_pool_proved :
    CValidReg lty7 (prog3 (𝔸 := 𝔸)) (Ref.obsA (thr 𝔸) [] ⊤ ∅) ∧
      CValidReg lty7 (exit7 (𝔸 := 𝔸)) (Ref.obsA (thr 𝔸) [] ⊤ ∅) ∧
      PoolEqAt (prog3 (𝔸 := 𝔸)) exit7 (Ref.obsA (thr 𝔸) [] ⊤ ∅) :=
  CEq.poolEqAt_std_inner (prog3_eq false)

/-! ## With the laws of threads and locks -/

/-- The equality of pools of the standard model satisfies every law, from the laws of threads and
locks. -/
theorem sat_poolEq_of_thr (hThr : PoolThreadLaws (thr 𝔸) (effSem 𝔸) (eff 𝔸)) :
    (poolEq 𝔸).Sat (effSem 𝔸) (eff 𝔸) (ax 𝔸) true :=
  sat_ofPool_of_thr equivariantD16 noInventD16 Heap.w1 localActD16
    (fun h hv hv' => poolEqAt_ax h hv hv') hThr

/-- **(T2) at the standard model, for pools, from the laws of threads and locks**: an equation
derived with the rules `R` holds of the equality of pools.  The derivation may use the rules
`eq-effect`: their equation has no law of threads.  If `R true` has the rule `det`, or `fix-unif`,
the equality of pools is to have what the rule asks; nothing is asked for the rules of `R false`,
nor for `fix-unif` for names. -/
theorem CEq.sound_std_of_thr {R : Bool → CRuleD16 → Prop}
    (hDet : R true .det → (poolEq 𝔸).DetSound (effSem 𝔸)) (hU : R true .fixUnif → (poolEq 𝔸).Unif)
    (hThr : PoolThreadLaws (thr 𝔸) (effSem 𝔸) (eff 𝔸)) {j : CEqJ (thr 𝔸)}
    (h : CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) R (j.judg true)) : j.Holds (poolEq 𝔸) :=
  CDerOn.eq_sound_pool_thr equivariantD16 noInventD16 Heap.w1 localActD16 specs_valid (eff_actValid 𝔸)
    (fun h hv hv' => teqAt_ax h hv hv') (fun _ => sat_poolEq_of_thr hThr) hDet hU h

/-- A derived equation between regions of the standard model: both sides are valid, and their
pools show the same at each part of the precondition, from the laws of threads and locks. -/
theorem CEq.poolEqAt_std_of_thr {R : Bool → CRuleD16 → Prop}
    (hDet : R true .det → (poolEq 𝔸).DetSound (effSem 𝔸)) (hU : R true .fixUnif → (poolEq 𝔸).Unif)
    (hThr : PoolThreadLaws (thr 𝔸) (effSem 𝔸) (eff 𝔸)) {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy}
    {L : LTyR (thr 𝔸).parts Γ k} {r r' : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ}
    (h : CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) R (.eqReg true L r r' P)) :
    CValidReg L r P ∧ CValidReg L r' P ∧ PoolEqAt r r' P :=
  (Ref.ceqReg_pool_iff equivariantD16 noInventD16 Heap.w1 localActD16).1
    (CEq.sound_std_of_thr hDet hU hThr (j := .reg L r r' P) h)

end SC.Std

end SSA.Designated
