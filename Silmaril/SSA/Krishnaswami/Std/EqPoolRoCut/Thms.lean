module

public import Silmaril.SSA.Krishnaswami.Std.EqPool.Thms
public import Silmaril.SSA.Krishnaswami.Std.EqExample.Thms
public import Silmaril.SSA.Krishnaswami.Conc.EqPoolRoCutLaw.Thms
public import Silmaril.SSA.Krishnaswami.Conc.EqSound.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/EqPoolRoCut.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The equations of the standard model hold of pools
(notes/concurrent/theorems.md (T2), (L1), (L3); (D12))

At the standard model, with its specifications `specs 𝔸`, its algebra of effects `eff 𝔸`, its
predicates of effects `effSem 𝔸` and the heap equations `ax 𝔸`, the equations derived with no law
of threads and locks hold of the equality of pools `poolEq 𝔸`.  The bridge (`poolBridge`), the
congruence for loops (`poolDaggerLe`) and the laws by an effect (`poolRoLaws`) hold; the other
hypotheses of the general statements are facts of the standard model.

An equation is taken as derived with a set of rules `R` (`CDerOn`).  If `R` has a rule `eq-effect`,
(T2) asks that the equality of pools keeps the predicates of effects (`EqSem.KeepsEff`), which is
not proved of it; if `R` has none it asks nothing.  `CDerOn` with every rule is `CDer`
(`cDer_iff_on`).

* `poolBridge_std`, `poolDaggerLe_std`, `poolRoLaws_proved`: the bridge, the congruence for loops
  and the laws by an effect at the standard model.
* `sat_poolEq_inner_proved`: the equality of pools satisfies the laws that are not laws of threads
  and locks, with the heap equations as its axioms.
* `CEq.sound_std_inner_proved`: **(T2)** for the equations derived with no law of threads and
  locks.
* `CEq.poolEqAt_std_inner_proved`: for such an equation between regions, both sides are valid and
  their pools show the same at each part of the precondition.
* `CEq.sound_std_inner_noEqEffect`, `CEq.poolEqAt_std_inner_noEqEffect`: the two, for a derivation
  without `eq-effect` (`CRule.NoEqEffect`), with no hypothesis.
* `prog3_pool_proved`: the example of `Std/EqExample.lean`.
* `sat_poolEq_of_thr`, `CEq.sound_std_of_thr`, `CEq.poolEqAt_std_of_thr`: every law, with the laws of
  threads and locks as the one hypothesis.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Std

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- The bridge at the standard model. -/
theorem poolBridge_std : PoolBridge (thr 𝔸) := poolBridge (thr 𝔸) equivariant noInvent Heap.w1

/-- The congruence for loops at the standard model. -/
theorem poolDaggerLe_std : PoolDaggerLe (thr 𝔸) :=
  poolDaggerLe (thr 𝔸) equivariant noInvent Heap.w1 localAct

/-- `discard`, `duplicate` and `commute-ro` at the standard model. -/
theorem poolRoLaws_proved : PoolRoLaws (thr 𝔸) (effSem 𝔸) (eff 𝔸) :=
  poolRoLaws equivariant noInvent Heap.w1 localAct

/-- **The equality of pools of the standard model satisfies the laws that are not laws of threads
and locks**, with the heap equations as its axioms. -/
theorem sat_poolEq_inner_proved : (poolEq 𝔸).Sat (effSem 𝔸) (eff 𝔸) (ax 𝔸) false :=
  sat_ofPool_inner equivariant noInvent Heap.w1 localAct w2 fun h hv hv' => poolEqAt_ax h hv hv'

/-- **(T2) at the standard model**, for an equation derived with no law of threads and locks: it
holds of the equality of pools.  If the derivation uses `eq-effect`, the equality of pools is asked
to keep the predicates of effects. -/
theorem CEq.sound_std_inner_proved {R : CRule → Prop}
    (hK : R .eqEffectReg ∨ R .eqEffectLab → (poolEq 𝔸).KeepsEff (effSem 𝔸)) {j : CEqJ (thr 𝔸)}
    (h : CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) R (j.judg false)) : j.Holds (poolEq 𝔸) :=
  CDerOn.eq_sound_of equivariant noInvent Heap.w1 w2 localAct specs_valid
    (EffGens.std equivariant noInvent Heap.w1 localAct specs_valid (eff 𝔸)) (poolEq 𝔸)
    sat_poolEq_inner_proved hK h

/-- An equation between regions of the standard model derived with no law of threads and locks:
both sides are valid, and their pools show the same at each part of the precondition. -/
theorem CEq.poolEqAt_std_inner_proved {R : CRule → Prop}
    (hK : R .eqEffectReg ∨ R .eqEffectLab → (poolEq 𝔸).KeepsEff (effSem 𝔸)) {Γ : Ctx sig}
    {k : sig.LTy} {L : LTyR (thr 𝔸).parts Γ k} {r r' : CTm (thr 𝔸) Γ k .reg}
    {P : CAssn (thr 𝔸) Γ} (h : CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) R (.eqReg false L r r' P)) :
    CValidReg L r P ∧ CValidReg L r' P ∧ PoolEqAt r r' P :=
  (ceqReg_pool_iff equivariant noInvent Heap.w1 localAct).1
    (CEq.sound_std_inner_proved hK (j := .reg L r r' P) h)

/-- **(T2) at the standard model**, for an equation derived with no law of threads and locks and
without `eq-effect`: it holds of the equality of pools. -/
theorem CEq.sound_std_inner_noEqEffect {j : CEqJ (thr 𝔸)}
    (h : CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) CRule.NoEqEffect (j.judg false)) :
    j.Holds (poolEq 𝔸) :=
  CEq.sound_std_inner_proved (fun h => (CRule.NoEqEffect.not_or h).elim) h

/-- An equation between regions of the standard model derived with no law of threads and locks
and without `eq-effect`: both sides are valid, and their pools show the same at each part of the
precondition. -/
theorem CEq.poolEqAt_std_inner_noEqEffect {Γ : Ctx sig} {k : sig.LTy}
    {L : LTyR (thr 𝔸).parts Γ k} {r r' : CTm (thr 𝔸) Γ k .reg} {P : CAssn (thr 𝔸) Γ}
    (h : CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) CRule.NoEqEffect (.eqReg false L r r' P)) :
    CValidReg L r P ∧ CValidReg L r' P ∧ PoolEqAt r r' P :=
  CEq.poolEqAt_std_inner_proved (fun h => (CRule.NoEqEffect.not_or h).elim) h

/-- (T2) on the equation of `Std/EqExample.lean`: both programs are valid, and their pools show
the same at each part of `obs(⊤, ∅)`. -/
theorem prog3_pool_proved :
    CValidReg lty7 (prog3 (𝔸 := 𝔸)) (Ref.obsA (thr 𝔸) [] ⊤ ∅) ∧
      CValidReg lty7 (exit7 (𝔸 := 𝔸)) (Ref.obsA (thr 𝔸) [] ⊤ ∅) ∧
      PoolEqAt (prog3 (𝔸 := 𝔸)) exit7 (Ref.obsA (thr 𝔸) [] ⊤ ∅) :=
  CEq.poolEqAt_std_inner_noEqEffect (prog3_eq false)

/-! ## With the laws of threads and locks -/

/-- The equality of pools of the standard model satisfies every law, from the laws of threads and
locks. -/
theorem sat_poolEq_of_thr (hThr : PoolThreadLaws (thr 𝔸) (effSem 𝔸) (eff 𝔸)) :
    (poolEq 𝔸).Sat (effSem 𝔸) (eff 𝔸) (ax 𝔸) true :=
  sat_ofPool_of_thr equivariant noInvent Heap.w1 localAct w2
    (fun h hv hv' => poolEqAt_ax h hv hv') hThr

/-- (T2) at the standard model, from the laws of threads and locks: a derived equation holds of
the equality of pools. -/
theorem CEq.sound_std_of_thr {R : CRule → Prop}
    (hK : R .eqEffectReg ∨ R .eqEffectLab → (poolEq 𝔸).KeepsEff (effSem 𝔸))
    (hThr : PoolThreadLaws (thr 𝔸) (effSem 𝔸) (eff 𝔸)) {j : CEqJ (thr 𝔸)}
    (h : CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) R (j.judg true)) : j.Holds (poolEq 𝔸) :=
  CDerOn.eq_sound_of equivariant noInvent Heap.w1 w2 localAct specs_valid
    (EffGens.std equivariant noInvent Heap.w1 localAct specs_valid (eff 𝔸)) (poolEq 𝔸)
    (sat_poolEq_of_thr hThr) hK h

/-- A derived equation between regions of the standard model: both sides are valid, and their
pools show the same at each part of the precondition, from the laws of threads and locks. -/
theorem CEq.poolEqAt_std_of_thr {R : CRule → Prop}
    (hK : R .eqEffectReg ∨ R .eqEffectLab → (poolEq 𝔸).KeepsEff (effSem 𝔸))
    (hThr : PoolThreadLaws (thr 𝔸) (effSem 𝔸) (eff 𝔸)) {Γ : Ctx sig} {k : sig.LTy}
    {L : LTyR (thr 𝔸).parts Γ k} {r r' : CTm (thr 𝔸) Γ k .reg} {P : CAssn (thr 𝔸) Γ}
    (h : CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) R (.eqReg true L r r' P)) :
    CValidReg L r P ∧ CValidReg L r' P ∧ PoolEqAt r r' P :=
  (ceqReg_pool_iff equivariant noInvent Heap.w1 localAct).1
    (CEq.sound_std_of_thr hK hThr (j := .reg L r r' P) h)

end Std

end SSA
