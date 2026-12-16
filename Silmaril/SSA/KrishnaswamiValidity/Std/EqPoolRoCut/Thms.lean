module

public import Silmaril.SSA.Krishnaswami9BA.Std.EqPoolRoCut.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.EqPoolRoCutLaw.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.EqTEqSound.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Std.EqExample.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Std.EqTEq.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/EqPoolRoCut.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Std

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- `discard`, `duplicate` and `commute-ro` at the standard model. -/
theorem Graded.poolRoLaws_proved : Graded.PoolRoLaws (thrD16 𝔸) (effSemD16 𝔸) (Graded.eff 𝔸) :=
  Graded.poolRoLaws equivariantD16 noInventD16 Heap.w1 localActD16

/-- **The equality of pools of the standard model satisfies the laws that are not laws of threads
and locks**, with the heap equations as its axioms. -/
theorem Graded.sat_poolEq_inner_proved : (poolEqD16 𝔸).SatGraded (effSemD16 𝔸) (Graded.eff 𝔸) (ax9BA 𝔸) false :=
  Graded.sat_ofPool_inner equivariantD16 noInventD16 Heap.w1 localActD16 fun h hv hv' => poolEqAt_ax9BA h hv hv'

/-- **(T2) at the standard model, for pools**, for an equation derived with no law of threads and
locks, with any rules, `eq-effect`, `det` and `fix-unif` too: it holds of the equality of pools.
There is no hypothesis. -/
theorem Graded.CEq.sound_std_inner {R : Bool → CRuleD16 → Prop} {j : CEqJ9BA (thrD16 𝔸)}
    (h : Graded.CDerOn (specsD16 𝔸) (Graded.eff 𝔸) (ax9BA 𝔸) R (j.judgGraded false)) : j.Holds (poolEqD16 𝔸) :=
  Graded.CDerOn.eq_sound_pool_inner equivariantD16 noInventD16 Heap.w1 localActD16 specs_validD16 (Graded.eff_actValid 𝔸)
    (fun h hv hv' => teqAt_ax9BA h hv hv') h

/-- An equation between regions of the standard model derived with no law of threads and locks,
with any rules: both sides are valid, and their pools show the same at each part of the
precondition. -/
theorem Graded.CEq.poolEqAt_std_inner {R : Bool → CRuleD16 → Prop} {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy}
    {L : LTyRD16 (thrD16 𝔸).parts Γ k} {r r' : CTm9BA (thrD16 𝔸) Γ ξ k .reg} {P : CAssnD16 (thrD16 𝔸) Γ}
    (h : Graded.CDerOn (specsD16 𝔸) (Graded.eff 𝔸) (ax9BA 𝔸) R (.eqReg false L r r' P)) :
    CValidReg9BA L r P ∧ CValidReg9BA L r' P ∧ PoolEqAt9BA r r' P :=
  Graded.CDerOn.poolEqAt_inner equivariantD16 noInventD16 Heap.w1 localActD16 specs_validD16 (Graded.eff_actValid 𝔸)
    (fun h hv hv' => teqAt_ax9BA h hv hv') h

/-! ## With the laws of threads and locks -/

/-- The equality of pools of the standard model satisfies every law, from the laws of threads and
locks. -/
theorem Graded.sat_poolEq_of_thr (hThr : Graded.PoolThreadLaws (thrD16 𝔸) (effSemD16 𝔸) (Graded.eff 𝔸)) :
    (poolEqD16 𝔸).SatGraded (effSemD16 𝔸) (Graded.eff 𝔸) (ax9BA 𝔸) true :=
  Graded.sat_ofPool_of_thr equivariantD16 noInventD16 Heap.w1 localActD16
    (fun h hv hv' => poolEqAt_ax9BA h hv hv') hThr

/-- **(T2) at the standard model, for pools, from the laws of threads and locks**: an equation
derived with the rules `R` holds of the equality of pools.  The derivation may use the rules
`eq-effect`: their equation has no law of threads.  If `R true` has the rule `det`, or `fix-unif`,
the equality of pools is to have what the rule asks; nothing is asked for the rules of `R false`,
nor for `fix-unif` for names. -/
theorem Graded.CEq.sound_std_of_thr {R : Bool → CRuleD16 → Prop}
    (hDet : R true .det → (poolEqD16 𝔸).DetSound9BA (effSemD16 𝔸)) (hU : R true .fixUnif → (poolEqD16 𝔸).Unif)
    (hThr : Graded.PoolThreadLaws (thrD16 𝔸) (effSemD16 𝔸) (Graded.eff 𝔸)) {j : CEqJ9BA (thrD16 𝔸)}
    (h : Graded.CDerOn (specsD16 𝔸) (Graded.eff 𝔸) (ax9BA 𝔸) R (j.judgGraded true)) : j.Holds (poolEqD16 𝔸) :=
  Graded.CDerOn.eq_sound_pool_thr equivariantD16 noInventD16 Heap.w1 localActD16 specs_validD16 (Graded.eff_actValid 𝔸)
    (fun h hv hv' => teqAt_ax9BA h hv hv') (fun _ => Graded.sat_poolEq_of_thr hThr) hDet hU h

/-- A derived equation between regions of the standard model: both sides are valid, and their
pools show the same at each part of the precondition, from the laws of threads and locks. -/
theorem Graded.CEq.poolEqAt_std_of_thr {R : Bool → CRuleD16 → Prop}
    (hDet : R true .det → (poolEqD16 𝔸).DetSound9BA (effSemD16 𝔸)) (hU : R true .fixUnif → (poolEqD16 𝔸).Unif)
    (hThr : Graded.PoolThreadLaws (thrD16 𝔸) (effSemD16 𝔸) (Graded.eff 𝔸)) {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy}
    {L : LTyRD16 (thrD16 𝔸).parts Γ k} {r r' : CTm9BA (thrD16 𝔸) Γ ξ k .reg} {P : CAssnD16 (thrD16 𝔸) Γ}
    (h : Graded.CDerOn (specsD16 𝔸) (Graded.eff 𝔸) (ax9BA 𝔸) R (.eqReg true L r r' P)) :
    CValidReg9BA L r P ∧ CValidReg9BA L r' P ∧ PoolEqAt9BA r r' P :=
  (ceqReg_pool_iff9BA equivariantD16 noInventD16 Heap.w1 localActD16).1
    (Graded.CEq.sound_std_of_thr hDet hU hThr (j := .reg L r r' P) h)

end Std

end SSA
