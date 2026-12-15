module

public import Silmaril.SSA.Krishnaswami.Std.EqTEq.Thms
public import Silmaril.SSA.Krishnaswami.Std.EqExample.Thms
public import Silmaril.SSA.Krishnaswami.Conc.EqTEqEff.Thms
public import Silmaril.SSA.Krishnaswami.Conc.EqSound.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/EqTEqEff.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The equations of the standard model with no law of threads hold of equality at a type
(notes/concurrent/theorems.md (T2), (T4), (G6); (D12))

At the standard model, with its specifications `specs 𝔸`, its algebra of effects `eff 𝔸`, its
predicates of effects `effSem 𝔸` and the heap equations `ax 𝔸`, an equation derived with no law
of threads and locks holds of `≈_T`: this is the premise of (G6), and the inner half of (D12).
The derivation may use any rule, `eq-effect` too: equality at a type keeps the predicates of
effects (`Conc/EqTEqEff.lean`), which is what (T2) asks for `eq-effect`.  There is no hypothesis.

* `keepsEffAt_teqEq_ro`, `keepsEffAt_teqEq_det`, `keepsEffAt_teqEq_nb`: equality at a type of the
  standard model keeps `ro`, `det` and `nb`.
* `keepsEff_teqEq`: **(T4) (b)**: it keeps the predicates of effects.
* `CEq.sound_std_teq`: **(T2)** for the equations derived with no law of threads and locks, at
  equality at a type.
* `CEq.teqAt_std_inner`: for such an equation between regions, the denotations of the two sides
  are equal at the type, at each part of the precondition.
* `prog3_teq`: the example of `Std/EqExample.lean`.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Std

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- Equality at a type of the standard model keeps `ro`. -/
theorem keepsEffAt_teqEq_ro : (teqEq 𝔸).KeepsEffAt (effSem 𝔸) .ro :=
  keepsEffAt_ofTEq_ro equivariant noInvent Heap.w1 localAct
    (locksPrecise_of_precise thr_precise)

/-- Equality at a type of the standard model keeps `det`. -/
theorem keepsEffAt_teqEq_det : (teqEq 𝔸).KeepsEffAt (effSem 𝔸) .det :=
  keepsEffAt_ofTEq_det equivariant noInvent Heap.w1 localAct
    (locksPrecise_of_precise thr_precise)

/-- Equality at a type of the standard model keeps `nb`. -/
theorem keepsEffAt_teqEq_nb : (teqEq 𝔸).KeepsEffAt (effSem 𝔸) .nb :=
  keepsEffAt_ofTEq_nb equivariant noInvent Heap.w1 localAct
    (locksPrecise_of_precise thr_precise)

/-- **(T4) (b) at the standard model**: equality at a type keeps the predicates of effects. -/
theorem keepsEff_teqEq : (teqEq 𝔸).KeepsEff (effSem 𝔸) :=
  keepsEff_ofTEq equivariant noInvent Heap.w1 localAct (locksPrecise_of_precise thr_precise)

/-- **(T2) at the standard model**, for an equation derived with no law of threads and locks, with
any rules: it holds of equality at a type. -/
theorem CEq.sound_std_teq {R : CRule → Prop} {j : CEqJ (thr 𝔸)}
    (h : CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) R (j.judg false)) : j.Holds (teqEq 𝔸) :=
  CDerOn.eq_sound_of equivariant noInvent Heap.w1 w2 localAct specs_valid
    (EffGens.std equivariant noInvent Heap.w1 localAct specs_valid (eff 𝔸)) (teqEq 𝔸)
    sat_teqEq_inner (fun _ => keepsEff_teqEq) h

/-- **An equation between regions of the standard model derived with no law of threads and
locks**, with any rules: the denotations of its two sides are equal at the type, at each part of
the precondition.  So both sides are valid (`TEqAt.valid_left`, `TEqAt.valid_right`). -/
theorem CEq.teqAt_std_inner {R : CRule → Prop} {Γ : Ctx sig} {k : sig.LTy}
    {L : LTyR (thr 𝔸).parts Γ k} {r r' : CTm (thr 𝔸) Γ k .reg} {P : CAssn (thr 𝔸) Γ}
    (h : CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) R (.eqReg false L r r' P)) : TEqAt L r r' P :=
  (ceqReg_ofTEq_iff_teqAt equivariant noInvent Heap.w1
    (locksPrecise_of_precise thr_precise)).1 (CEq.sound_std_teq (j := .reg L r r' P) h)

/-- (T2) on the equation of `Std/EqExample.lean`: the two programs are equal at the type, at each
part of `obs(⊤, ∅)`. -/
theorem prog3_teq : TEqAt lty7 (prog3 (𝔸 := 𝔸)) exit7 (Ref.obsA (thr 𝔸) [] ⊤ ∅) :=
  CEq.teqAt_std_inner (prog3_eq false)

end Std

end SSA
