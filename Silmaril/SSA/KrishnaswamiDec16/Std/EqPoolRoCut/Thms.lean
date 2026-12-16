module

public import Silmaril.SSA.KrishnaswamiRevised.Std.EqPoolRoCut.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Std.EqPool.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Std.EqTEq.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Std.EqExample.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqPoolRoCutLaw.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqTEqSound.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/EqPoolRoCut.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Std

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- The bridge at the standard model. -/
theorem poolBridge_stdD16 : PoolBridgeD16 (thrD16 𝔸) := poolBridgeD16 (thrD16 𝔸) equivariantD16 noInventD16 Heap.w1

/-- The congruence for loops at the standard model. -/
theorem poolDaggerLe_stdD16 : PoolDaggerLeD16 (thrD16 𝔸) :=
  poolDaggerLeD16 (thrD16 𝔸) equivariantD16 noInventD16 Heap.w1 localActD16

/-- `discard`, `duplicate` and `commute-ro` at the standard model. -/
theorem poolRoLaws_provedD16 : PoolRoLawsD16 (thrD16 𝔸) (effSemD16 𝔸) (effD16 𝔸) :=
  poolRoLawsD16 equivariantD16 noInventD16 Heap.w1 localActD16

/-- **The equality of pools of the standard model satisfies the laws that are not laws of threads
and locks**, with the heap equations as its axioms. -/
theorem sat_poolEq_inner_provedD16 : (poolEqD16 𝔸).Sat (effSemD16 𝔸) (effD16 𝔸) (axD16 𝔸) false :=
  sat_ofPool_innerD16 equivariantD16 noInventD16 Heap.w1 localActD16 fun h hv hv' => poolEqAt_axD16 h hv hv'

/-- **(T2) at the standard model, for pools**, for an equation derived with no law of threads and
locks, with any rules, `eq-effect`, `det` and `fix-unif` too: it holds of the equality of pools.
There is no hypothesis. -/
theorem CEqD16.sound_std_inner {R : Bool → CRuleD16 → Prop} {j : CEqJD16 (thrD16 𝔸)}
    (h : CDerOnD16 (specsD16 𝔸) (effD16 𝔸) (axD16 𝔸) R (j.judg false)) : j.Holds (poolEqD16 𝔸) :=
  CDerOnD16.eq_sound_pool_inner equivariantD16 noInventD16 Heap.w1 localActD16 specs_validD16
    (fun h hv hv' => teqAt_axD16 h hv hv') h

/-- An equation between regions of the standard model derived with no law of threads and locks,
with any rules: both sides are valid, and their pools show the same at each part of the
precondition. -/
theorem CEqD16.poolEqAt_std_inner {R : Bool → CRuleD16 → Prop} {Γ : Ctx sigD16} {k : sigD16.LTy}
    {L : LTyRD16 (thrD16 𝔸).parts Γ k} {r r' : CTmD16 (thrD16 𝔸) Γ k .reg} {P : CAssnD16 (thrD16 𝔸) Γ}
    (h : CDerOnD16 (specsD16 𝔸) (effD16 𝔸) (axD16 𝔸) R (.eqReg false L r r' P)) :
    CValidRegD16 L r P ∧ CValidRegD16 L r' P ∧ PoolEqAtD16 r r' P :=
  CDerOnD16.poolEqAt_inner equivariantD16 noInventD16 Heap.w1 localActD16 specs_validD16
    (fun h hv hv' => teqAt_axD16 h hv hv') h

/-- (T2) on the equation of `Std/EqExample.lean`: both programs are valid, and their pools show
the same at each part of `obs(⊤, ∅)`. -/
theorem prog3_pool_provedD16 :
    CValidRegD16 lty7D16 (prog3D16 (𝔸 := 𝔸)) (Ref.obsAD16 (thrD16 𝔸) [] ⊤ ∅) ∧
      CValidRegD16 lty7D16 (exit7D16 (𝔸 := 𝔸)) (Ref.obsAD16 (thrD16 𝔸) [] ⊤ ∅) ∧
      PoolEqAtD16 (prog3D16 (𝔸 := 𝔸)) exit7D16 (Ref.obsAD16 (thrD16 𝔸) [] ⊤ ∅) :=
  CEqD16.poolEqAt_std_inner (prog3_eqD16 false)

/-! ## With the laws of threads and locks -/

/-- The equality of pools of the standard model satisfies every law, from the laws of threads and
locks. -/
theorem sat_poolEq_of_thrD16 (hThr : PoolThreadLawsD16 (thrD16 𝔸) (effSemD16 𝔸) (effD16 𝔸)) :
    (poolEqD16 𝔸).Sat (effSemD16 𝔸) (effD16 𝔸) (axD16 𝔸) true :=
  sat_ofPool_of_thrD16 equivariantD16 noInventD16 Heap.w1 localActD16
    (fun h hv hv' => poolEqAt_axD16 h hv hv') hThr

/-- **(T2) at the standard model, for pools, from the laws of threads and locks**: an equation
derived with the rules `R` holds of the equality of pools.  The derivation may use the rules
`eq-effect`: their equation has no law of threads.  If `R true` has the rule `det`, or `fix-unif`,
the equality of pools is to have what the rule asks; nothing is asked for the rules of `R false`,
nor for `fix-unif` for names. -/
theorem CEqD16.sound_std_of_thr {R : Bool → CRuleD16 → Prop}
    (hDet : R true .det → (poolEqD16 𝔸).DetSound (effSemD16 𝔸)) (hU : R true .fixUnif → (poolEqD16 𝔸).Unif)
    (hThr : PoolThreadLawsD16 (thrD16 𝔸) (effSemD16 𝔸) (effD16 𝔸)) {j : CEqJD16 (thrD16 𝔸)}
    (h : CDerOnD16 (specsD16 𝔸) (effD16 𝔸) (axD16 𝔸) R (j.judg true)) : j.Holds (poolEqD16 𝔸) :=
  CDerOnD16.eq_sound_pool_thr equivariantD16 noInventD16 Heap.w1 localActD16 specs_validD16
    (fun h hv hv' => teqAt_axD16 h hv hv') (fun _ => sat_poolEq_of_thrD16 hThr) hDet hU h

/-- A derived equation between regions of the standard model: both sides are valid, and their
pools show the same at each part of the precondition, from the laws of threads and locks. -/
theorem CEqD16.poolEqAt_std_of_thr {R : Bool → CRuleD16 → Prop}
    (hDet : R true .det → (poolEqD16 𝔸).DetSound (effSemD16 𝔸)) (hU : R true .fixUnif → (poolEqD16 𝔸).Unif)
    (hThr : PoolThreadLawsD16 (thrD16 𝔸) (effSemD16 𝔸) (effD16 𝔸)) {Γ : Ctx sigD16} {k : sigD16.LTy}
    {L : LTyRD16 (thrD16 𝔸).parts Γ k} {r r' : CTmD16 (thrD16 𝔸) Γ k .reg} {P : CAssnD16 (thrD16 𝔸) Γ}
    (h : CDerOnD16 (specsD16 𝔸) (effD16 𝔸) (axD16 𝔸) R (.eqReg true L r r' P)) :
    CValidRegD16 L r P ∧ CValidRegD16 L r' P ∧ PoolEqAtD16 r r' P :=
  (ceqReg_pool_iffD16 equivariantD16 noInventD16 Heap.w1 localActD16).1
    (CEqD16.sound_std_of_thr hDet hU hThr (j := .reg L r r' P) h)

end Std

end SSA
