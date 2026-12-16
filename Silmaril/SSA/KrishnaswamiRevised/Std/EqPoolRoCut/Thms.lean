module

public import Silmaril.SSA.Krishnaswami.Std.EqPoolRoCut.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Std.EqPool.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Std.EqExample.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.EqPoolRoCutLaw.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.EqSound.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/EqPoolRoCut.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Std

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- The bridge at the standard model. -/
theorem poolBridge_stdRev : PoolBridgeRev (thr 𝔸) := poolBridgeRev (thr 𝔸) equivariant noInvent Heap.w1

/-- The congruence for loops at the standard model. -/
theorem poolDaggerLe_stdRev : PoolDaggerLeRev (thr 𝔸) :=
  poolDaggerLeRev (thr 𝔸) equivariant noInvent Heap.w1 localAct

/-- `discard`, `duplicate` and `commute-ro` at the standard model. -/
theorem poolRoLaws_provedRev : PoolRoLawsRev (thr 𝔸) (effSem 𝔸) (effRev 𝔸) :=
  poolRoLawsRev equivariant noInvent Heap.w1 localAct

/-- **The equality of pools of the standard model satisfies the laws that are not laws of threads
and locks**, with the heap equations as its axioms. -/
theorem sat_poolEq_inner_provedRev : (poolEqRev 𝔸).Sat (effSem 𝔸) (effRev 𝔸) (ax 𝔸) false :=
  sat_ofPool_innerRev equivariant noInvent Heap.w1 localAct w2 fun h hv hv' => poolEqAt_axRev h hv hv'

/-- **(T2) at the standard model**, for an equation derived with no law of threads and locks: it
holds of the equality of pools.  If the derivation uses `eq-effect`, the equality of pools is asked
to keep the predicates of effects; if it uses `det`, or `fix-unif`, to have what the rule asks. -/
theorem CEqRev.sound_std_inner_proved {R : CRuleRev → Prop}
    (hK : R .eqEffectReg ∨ R .eqEffectLab → (poolEqRev 𝔸).KeepsEff (effSem 𝔸))
    (hDet : R .det → (poolEqRev 𝔸).DetSound (effSem 𝔸)) (hU : R .fixUnif → (poolEqRev 𝔸).Unif)
    {j : CEqJ (thr 𝔸)} (h : CDerOnRev (specs 𝔸) (effRev 𝔸) (ax 𝔸) R (j.judgRev false)) :
    j.HoldsRev (poolEqRev 𝔸) :=
  CDerOnRev.eq_sound_of equivariant noInvent Heap.w1 w2 localAct specs_valid
    (EffGensRev.std equivariant noInvent Heap.w1 localAct specs_valid (effRev 𝔸)) (poolEqRev 𝔸)
    sat_poolEq_inner_provedRev hK hDet hU h

/-- An equation between regions of the standard model derived with no law of threads and locks:
both sides are valid, and their pools show the same at each part of the precondition. -/
theorem CEqRev.poolEqAt_std_inner_proved {R : CRuleRev → Prop}
    (hK : R .eqEffectReg ∨ R .eqEffectLab → (poolEqRev 𝔸).KeepsEff (effSem 𝔸))
    (hDet : R .det → (poolEqRev 𝔸).DetSound (effSem 𝔸)) (hU : R .fixUnif → (poolEqRev 𝔸).Unif)
    {Γ : Ctx sig} {k : sig.LTy} {L : LTyR (thr 𝔸).parts Γ k} {r r' : CTm (thr 𝔸) Γ k .reg}
    {P : CAssn (thr 𝔸) Γ} (h : CDerOnRev (specs 𝔸) (effRev 𝔸) (ax 𝔸) R (.eqReg false L r r' P)) :
    CValidRegRev L r P ∧ CValidRegRev L r' P ∧ PoolEqAt r r' P :=
  (ceqReg_pool_iffRev equivariant noInvent Heap.w1 localAct).1
    (CEqRev.sound_std_inner_proved hK hDet hU (j := .reg L r r' P) h)

/-- **(T2) at the standard model**, for an equation derived with no law of threads and locks and
without `eq-effect`, `det` and `fix-unif`: it holds of the equality of pools. -/
theorem CEqRev.sound_std_inner_noEqEffect {j : CEqJ (thr 𝔸)}
    (h : CDerOnRev (specs 𝔸) (effRev 𝔸) (ax 𝔸) CRuleRev.NoDet (j.judgRev false)) :
    j.HoldsRev (poolEqRev 𝔸) :=
  CEqRev.sound_std_inner_proved (fun h => h.elim (fun h => (h.1.1 rfl).elim) fun h => (h.1.2 rfl).elim)
    (fun h => absurd rfl h.2.1) (fun h => absurd rfl h.2.2) h

/-- An equation between regions of the standard model derived with no law of threads and locks
and without `eq-effect`, `det` and `fix-unif`: both sides are valid, and their pools show the same
at each part of the precondition. -/
theorem CEqRev.poolEqAt_std_inner_noEqEffect {Γ : Ctx sig} {k : sig.LTy}
    {L : LTyR (thr 𝔸).parts Γ k} {r r' : CTm (thr 𝔸) Γ k .reg} {P : CAssn (thr 𝔸) Γ}
    (h : CDerOnRev (specs 𝔸) (effRev 𝔸) (ax 𝔸) CRuleRev.NoDet (.eqReg false L r r' P)) :
    CValidRegRev L r P ∧ CValidRegRev L r' P ∧ PoolEqAt r r' P :=
  CEqRev.poolEqAt_std_inner_proved
    (fun h => h.elim (fun h => (h.1.1 rfl).elim) fun h => (h.1.2 rfl).elim)
    (fun h => absurd rfl h.2.1) (fun h => absurd rfl h.2.2) h

/-- (T2) on the equation of `Std/EqExample.lean`: both programs are valid, and their pools show
the same at each part of `obs(⊤, ∅)`. -/
theorem prog3_pool_provedRev :
    CValidRegRev lty7 (prog3 (𝔸 := 𝔸)) (Ref.obsA (thr 𝔸) [] ⊤ ∅) ∧
      CValidRegRev lty7 (exit7 (𝔸 := 𝔸)) (Ref.obsA (thr 𝔸) [] ⊤ ∅) ∧
      PoolEqAt (prog3 (𝔸 := 𝔸)) exit7 (Ref.obsA (thr 𝔸) [] ⊤ ∅) :=
  CEqRev.poolEqAt_std_inner_noEqEffect (prog3_eqRev false)

/-! ## With the laws of threads and locks -/

/-- The equality of pools of the standard model satisfies every law, from the laws of threads and
locks. -/
theorem sat_poolEq_of_thrRev (hThr : PoolThreadLawsRev (thr 𝔸) (effSem 𝔸) (effRev 𝔸)) :
    (poolEqRev 𝔸).Sat (effSem 𝔸) (effRev 𝔸) (ax 𝔸) true :=
  sat_ofPool_of_thrRev equivariant noInvent Heap.w1 localAct w2
    (fun h hv hv' => poolEqAt_axRev h hv hv') hThr

/-- (T2) at the standard model, from the laws of threads and locks: a derived equation holds of
the equality of pools. -/
theorem CEqRev.sound_std_of_thr {R : CRuleRev → Prop}
    (hK : R .eqEffectReg ∨ R .eqEffectLab → (poolEqRev 𝔸).KeepsEff (effSem 𝔸))
    (hDet : R .det → (poolEqRev 𝔸).DetSound (effSem 𝔸)) (hU : R .fixUnif → (poolEqRev 𝔸).Unif)
    (hThr : PoolThreadLawsRev (thr 𝔸) (effSem 𝔸) (effRev 𝔸)) {j : CEqJ (thr 𝔸)}
    (h : CDerOnRev (specs 𝔸) (effRev 𝔸) (ax 𝔸) R (j.judgRev true)) : j.HoldsRev (poolEqRev 𝔸) :=
  CDerOnRev.eq_sound_of equivariant noInvent Heap.w1 w2 localAct specs_valid
    (EffGensRev.std equivariant noInvent Heap.w1 localAct specs_valid (effRev 𝔸)) (poolEqRev 𝔸)
    (sat_poolEq_of_thrRev hThr) hK hDet hU h

/-- A derived equation between regions of the standard model: both sides are valid, and their
pools show the same at each part of the precondition, from the laws of threads and locks. -/
theorem CEqRev.poolEqAt_std_of_thr {R : CRuleRev → Prop}
    (hK : R .eqEffectReg ∨ R .eqEffectLab → (poolEqRev 𝔸).KeepsEff (effSem 𝔸))
    (hDet : R .det → (poolEqRev 𝔸).DetSound (effSem 𝔸)) (hU : R .fixUnif → (poolEqRev 𝔸).Unif)
    (hThr : PoolThreadLawsRev (thr 𝔸) (effSem 𝔸) (effRev 𝔸)) {Γ : Ctx sig} {k : sig.LTy}
    {L : LTyR (thr 𝔸).parts Γ k} {r r' : CTm (thr 𝔸) Γ k .reg} {P : CAssn (thr 𝔸) Γ}
    (h : CDerOnRev (specs 𝔸) (effRev 𝔸) (ax 𝔸) R (.eqReg true L r r' P)) :
    CValidRegRev L r P ∧ CValidRegRev L r' P ∧ PoolEqAt r r' P :=
  (ceqReg_pool_iffRev equivariant noInvent Heap.w1 localAct).1
    (CEqRev.sound_std_of_thr hK hDet hU hThr (j := .reg L r r' P) h)

end Std

end SSA
