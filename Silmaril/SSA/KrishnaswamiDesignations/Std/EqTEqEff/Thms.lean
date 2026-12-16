module

public import Silmaril.SSA.KrishnaswamiValidity.Std.EqTEqEff.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqSound.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqTEqDetLe.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqTEqEff.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqTEqUnif.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Std.EqExample.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Std.EqTEq.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.Std.EqTEqEff

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/EqTEqEff.lean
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

/-- Equality at a type of the standard model keeps `ro`. -/
theorem keepsEffAt_teqEq_ro : (teqEq 𝔸).KeepsEffAt (effSem 𝔸) .ro :=
  keepsEffAt_ofTEq_ro equivariantD16 noInventD16 Heap.w1 localActD16

/-- Equality at a type of the standard model keeps `det`. -/
theorem keepsEffAt_teqEq_det : (teqEq 𝔸).KeepsEffAt (effSem 𝔸) .det :=
  keepsEffAt_ofTEq_det equivariantD16 noInventD16 Heap.w1 localActD16

/-- Equality at a type of the standard model keeps `nb`. -/
theorem keepsEffAt_teqEq_nb : (teqEq 𝔸).KeepsEffAt (effSem 𝔸) .nb :=
  keepsEffAt_ofTEq_nb equivariantD16 noInventD16 Heap.w1 localActD16

/-- **(T4) (b) at the standard model**: equality at a type keeps the predicates of effects. -/
theorem keepsEff_teqEq : (teqEq 𝔸).KeepsEff (effSem 𝔸) :=
  proof_keepsEff_teqEq

/-- Equality at a type of the standard model has what the rule `det` asks. -/
theorem detSound_teqEq : (teqEq 𝔸).DetSound (effSem 𝔸) :=
  proof_detSound_teqEq

/-- Equality at a type of the standard model has uniformity. -/
theorem unif_teqEq : (teqEq 𝔸).Unif :=
  proof_unif_teqEq

/-- **(T2) at the standard model**, for an equation derived with no law of threads and locks, with
any rules: it holds of equality at a type. -/
theorem CEq.sound_std_teq {R : Bool → CRuleD16 → Prop} {j : CEqJ (thr 𝔸)}
    (h : CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) R (j.judg false)) : j.Holds (teqEq 𝔸) :=
  CEq.proof_sound_std_teq h

/-- **An equation between regions of the standard model derived with no law of threads and
locks**, with any rules: the denotations of its two sides are equal at the type, at each part of
the precondition.  So both sides are valid (`TEqAt.valid_left`, `TEqAt.valid_right`). -/
theorem CEq.teqAt_std_inner {R : Bool → CRuleD16 → Prop} {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy}
    {L : LTyR (thr 𝔸).parts Γ k} {r r' : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ}
    (h : CDerOn (specs 𝔸) (eff 𝔸) (ax 𝔸) R (.eqReg false L r r' P)) : TEqAt L r r' P :=
  (Ref.ceqReg_ofTEq_iff_teqAt equivariantD16 noInventD16 Heap.w1).1 (CEq.sound_std_teq (j := .reg L r r' P) h)

/-- (T2) on the equation of `SC/Std/EqExample.lean`: the two programs are equal at the type, at each
part of `obs(⊤, ∅)`. -/
theorem prog3_teq : TEqAt lty7 (prog3 (𝔸 := 𝔸)) exit7 (Ref.obsA (thr 𝔸) [] ⊤ ∅) :=
  CEq.teqAt_std_inner (prog3_eq false)

end SC.Std

end SSA.Designated
