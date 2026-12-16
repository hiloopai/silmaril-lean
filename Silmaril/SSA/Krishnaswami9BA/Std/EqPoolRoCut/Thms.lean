module

public import Silmaril.SSA.KrishnaswamiDec16.Std.EqPoolRoCut.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.EffStd.Thms
public import Silmaril.SSA.Krishnaswami9BA.Std.EqAx.Thms
public import Silmaril.SSA.Krishnaswami9BA.Thread.PoolLoopCong7.Thms
public import Silmaril.SSA.Krishnaswami9BA.Std.EqTEq.Thms
public import Silmaril.SSA.Krishnaswami9BA.Std.EqExample.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.EqPoolRoCutLaw.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.EqTEqSound.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/EqPoolRoCut.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Std

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- `discard`, `duplicate` and `commute-ro` at the standard model. -/
theorem poolRoLaws_proved9BA : PoolRoLaws9BA (thrD16 𝔸) (effSemD16 𝔸) (eff9BA 𝔸) :=
  poolRoLaws9BA equivariantD16 noInventD16 Heap.w1 localActD16

/-- **The equality of pools of the standard model satisfies the laws that are not laws of threads
and locks**, with the heap equations as its axioms. -/
theorem sat_poolEq_inner_proved9BA : (poolEqD16 𝔸).Sat9BA (effSemD16 𝔸) (eff9BA 𝔸) (ax9BA 𝔸) false :=
  sat_ofPool_inner9BA equivariantD16 noInventD16 Heap.w1 localActD16 fun h hv hv' => poolEqAt_ax9BA h hv hv'

/-- **(T2) at the standard model, for pools**, for an equation derived with no law of threads and
locks, with any rules, `eq-effect`, `det` and `fix-unif` too: it holds of the equality of pools.
There is no hypothesis. -/
theorem CEq9BA.sound_std_inner {R : Bool → CRuleD16 → Prop} {j : CEqJ9BA (thrD16 𝔸)}
    (h : CDerOn9BA (specsD16 𝔸) (eff9BA 𝔸) (ax9BA 𝔸) R (j.judg false)) : j.Holds (poolEqD16 𝔸) :=
  CDerOn9BA.eq_sound_pool_inner equivariantD16 noInventD16 Heap.w1 localActD16 specs_validD16
    (fun h hv hv' => teqAt_ax9BA h hv hv') h

/-- An equation between regions of the standard model derived with no law of threads and locks,
with any rules: both sides are valid, and their pools show the same at each part of the
precondition. -/
theorem CEq9BA.poolEqAt_std_inner {R : Bool → CRuleD16 → Prop} {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy}
    {L : LTyRD16 (thrD16 𝔸).parts Γ k} {r r' : CTm9BA (thrD16 𝔸) Γ ξ k .reg} {P : CAssnD16 (thrD16 𝔸) Γ}
    (h : CDerOn9BA (specsD16 𝔸) (eff9BA 𝔸) (ax9BA 𝔸) R (.eqReg false L r r' P)) :
    CValidReg9BA L r P ∧ CValidReg9BA L r' P ∧ PoolEqAt9BA r r' P :=
  CDerOn9BA.poolEqAt_inner equivariantD16 noInventD16 Heap.w1 localActD16 specs_validD16
    (fun h hv hv' => teqAt_ax9BA h hv hv') h

/-- (T2) on the equation of `Std/EqExample.lean`: both programs are valid, and their pools show
the same at each part of `obs(⊤, ∅)`. -/
theorem prog3_pool_proved9BA :
    CValidReg9BA lty7D16 (prog39BA (𝔸 := 𝔸)) (Ref.obsAD16 (thrD16 𝔸) [] ⊤ ∅) ∧
      CValidReg9BA lty7D16 (exit79BA (𝔸 := 𝔸)) (Ref.obsAD16 (thrD16 𝔸) [] ⊤ ∅) ∧
      PoolEqAt9BA (prog39BA (𝔸 := 𝔸)) exit79BA (Ref.obsAD16 (thrD16 𝔸) [] ⊤ ∅) :=
  CEq9BA.poolEqAt_std_inner (prog3_eq9BA false)

/-! ## With the laws of threads and locks -/

/-- The equality of pools of the standard model satisfies every law, from the laws of threads and
locks. -/
theorem sat_poolEq_of_thr9BA (hThr : PoolThreadLaws9BA (thrD16 𝔸) (effSemD16 𝔸) (eff9BA 𝔸)) :
    (poolEqD16 𝔸).Sat9BA (effSemD16 𝔸) (eff9BA 𝔸) (ax9BA 𝔸) true :=
  sat_ofPool_of_thr9BA equivariantD16 noInventD16 Heap.w1 localActD16
    (fun h hv hv' => poolEqAt_ax9BA h hv hv') hThr

/-- **(T2) at the standard model, for pools, from the laws of threads and locks**: an equation
derived with the rules `R` holds of the equality of pools.  The derivation may use the rules
`eq-effect`: their equation has no law of threads.  If `R true` has the rule `det`, or `fix-unif`,
the equality of pools is to have what the rule asks; nothing is asked for the rules of `R false`,
nor for `fix-unif` for names. -/
theorem CEq9BA.sound_std_of_thr {R : Bool → CRuleD16 → Prop}
    (hDet : R true .det → (poolEqD16 𝔸).DetSound9BA (effSemD16 𝔸)) (hU : R true .fixUnif → (poolEqD16 𝔸).Unif)
    (hThr : PoolThreadLaws9BA (thrD16 𝔸) (effSemD16 𝔸) (eff9BA 𝔸)) {j : CEqJ9BA (thrD16 𝔸)}
    (h : CDerOn9BA (specsD16 𝔸) (eff9BA 𝔸) (ax9BA 𝔸) R (j.judg true)) : j.Holds (poolEqD16 𝔸) :=
  CDerOn9BA.eq_sound_pool_thr equivariantD16 noInventD16 Heap.w1 localActD16 specs_validD16
    (fun h hv hv' => teqAt_ax9BA h hv hv') (fun _ => sat_poolEq_of_thr9BA hThr) hDet hU h

/-- A derived equation between regions of the standard model: both sides are valid, and their
pools show the same at each part of the precondition, from the laws of threads and locks. -/
theorem CEq9BA.poolEqAt_std_of_thr {R : Bool → CRuleD16 → Prop}
    (hDet : R true .det → (poolEqD16 𝔸).DetSound9BA (effSemD16 𝔸)) (hU : R true .fixUnif → (poolEqD16 𝔸).Unif)
    (hThr : PoolThreadLaws9BA (thrD16 𝔸) (effSemD16 𝔸) (eff9BA 𝔸)) {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy}
    {L : LTyRD16 (thrD16 𝔸).parts Γ k} {r r' : CTm9BA (thrD16 𝔸) Γ ξ k .reg} {P : CAssnD16 (thrD16 𝔸) Γ}
    (h : CDerOn9BA (specsD16 𝔸) (eff9BA 𝔸) (ax9BA 𝔸) R (.eqReg true L r r' P)) :
    CValidReg9BA L r P ∧ CValidReg9BA L r' P ∧ PoolEqAt9BA r r' P :=
  (ceqReg_pool_iff9BA equivariantD16 noInventD16 Heap.w1 localActD16).1
    (CEq9BA.sound_std_of_thr hDet hU hThr (j := .reg L r r' P) h)

end Std

end SSA
