module

public import Silmaril.SSA.Krishnaswami.Std.EqTEqEff.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Std.EqTEq.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Std.EqExample.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.EqTEqEff.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.EqSound.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.EqTEqDetLe.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.EqTEqUnif.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/EqTEqEff.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Std

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- Equality at a type of the standard model keeps `ro`. -/
theorem keepsEffAt_teqEq_roRev : (teqEqRev 𝔸).KeepsEffAt (effSem 𝔸) .ro :=
  keepsEffAt_ofTEq_roRev equivariant noInvent Heap.w1 localAct

/-- Equality at a type of the standard model keeps `det`. -/
theorem keepsEffAt_teqEq_detRev : (teqEqRev 𝔸).KeepsEffAt (effSem 𝔸) .det :=
  keepsEffAt_ofTEq_detRev equivariant noInvent Heap.w1 localAct

/-- Equality at a type of the standard model keeps `nb`. -/
theorem keepsEffAt_teqEq_nbRev : (teqEqRev 𝔸).KeepsEffAt (effSem 𝔸) .nb :=
  keepsEffAt_ofTEq_nbRev equivariant noInvent Heap.w1 localAct

/-- **(T4) (b) at the standard model**: equality at a type keeps the predicates of effects. -/
theorem keepsEff_teqEqRev : (teqEqRev 𝔸).KeepsEff (effSem 𝔸) :=
  keepsEff_ofTEqRev equivariant noInvent Heap.w1 localAct

/-- Equality at a type of the standard model has what the rule `det` asks. -/
theorem detSound_teqEq : (teqEqRev 𝔸).DetSound (effSem 𝔸) :=
  EqSemRev.ofTEq_detSound equivariant noInvent Heap.w1 localAct

/-- Equality at a type of the standard model has uniformity. -/
theorem unif_teqEq : (teqEqRev 𝔸).Unif := EqSemRev.ofTEq_unif equivariant noInvent Heap.w1

/-- **(T2) at the standard model**, for an equation derived with no law of threads and locks, with
any rules: it holds of equality at a type. -/
theorem CEqRev.sound_std_teq {R : CRuleRev → Prop} {j : CEqJ (thr 𝔸)}
    (h : CDerOnRev (specs 𝔸) (effRev 𝔸) (ax 𝔸) R (j.judgRev false)) : j.HoldsRev (teqEqRev 𝔸) :=
  CDerOnRev.eq_sound_of equivariant noInvent Heap.w1 w2 localAct specs_valid
    (EffGensRev.std equivariant noInvent Heap.w1 localAct specs_valid (effRev 𝔸)) (teqEqRev 𝔸)
    sat_teqEq_innerRev (fun _ => keepsEff_teqEqRev) (fun _ => detSound_teqEq) (fun _ => unif_teqEq) h

/-- **An equation between regions of the standard model derived with no law of threads and
locks**, with any rules: the denotations of its two sides are equal at the type, at each part of
the precondition.  So both sides are valid (`TEqAt.valid_left`, `TEqAt.valid_right`). -/
theorem CEqRev.teqAt_std_inner {R : CRuleRev → Prop} {Γ : Ctx sig} {k : sig.LTy}
    {L : LTyR (thr 𝔸).parts Γ k} {r r' : CTm (thr 𝔸) Γ k .reg} {P : CAssn (thr 𝔸) Γ}
    (h : CDerOnRev (specs 𝔸) (effRev 𝔸) (ax 𝔸) R (.eqReg false L r r' P)) : TEqAtRev L r r' P :=
  (ceqReg_ofTEq_iff_teqAtRev equivariant noInvent Heap.w1).1 (CEqRev.sound_std_teq (j := .reg L r r' P) h)

/-- (T2) on the equation of `Std/EqExample.lean`: the two programs are equal at the type, at each
part of `obs(⊤, ∅)`. -/
theorem prog3_teqRev : TEqAtRev lty7 (prog3 (𝔸 := 𝔸)) exit7 (Ref.obsA (thr 𝔸) [] ⊤ ∅) :=
  CEqRev.teqAt_std_inner (prog3_eqRev false)

end Std

end SSA
