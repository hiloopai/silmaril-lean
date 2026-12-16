module

public import Silmaril.SSA.KrishnaswamiRevised.Std.EqTEqEff.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Std.EqTEq.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Std.EqExample.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqTEqEff.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqSound.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqTEqDetLe.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqTEqUnif.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Std.EqTEqEff

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/EqTEqEff.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Std

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- Equality at a type of the standard model keeps `ro`. -/
theorem keepsEffAt_teqEq_roD16 : (teqEqD16 𝔸).KeepsEffAt (effSemD16 𝔸) .ro :=
  keepsEffAt_ofTEq_roD16 equivariantD16 noInventD16 Heap.w1 localActD16

/-- Equality at a type of the standard model keeps `det`. -/
theorem keepsEffAt_teqEq_detD16 : (teqEqD16 𝔸).KeepsEffAt (effSemD16 𝔸) .det :=
  keepsEffAt_ofTEq_detD16 equivariantD16 noInventD16 Heap.w1 localActD16

/-- Equality at a type of the standard model keeps `nb`. -/
theorem keepsEffAt_teqEq_nbD16 : (teqEqD16 𝔸).KeepsEffAt (effSemD16 𝔸) .nb :=
  keepsEffAt_ofTEq_nbD16 equivariantD16 noInventD16 Heap.w1 localActD16

/-- **(T4) (b) at the standard model**: equality at a type keeps the predicates of effects. -/
theorem keepsEff_teqEqD16 : (teqEqD16 𝔸).KeepsEff (effSemD16 𝔸) :=
  proof_keepsEff_teqEqD16

/-- Equality at a type of the standard model has what the rule `det` asks. -/
theorem detSound_teqEqD16 : (teqEqD16 𝔸).DetSound (effSemD16 𝔸) :=
  proof_detSound_teqEqD16

/-- Equality at a type of the standard model has uniformity. -/
theorem unif_teqEqD16 : (teqEqD16 𝔸).Unif :=
  proof_unif_teqEqD16

/-- **(T2) at the standard model**, for an equation derived with no law of threads and locks, with
any rules: it holds of equality at a type. -/
theorem CEqD16.sound_std_teq {R : Bool → CRuleD16 → Prop} {j : CEqJD16 (thrD16 𝔸)}
    (h : CDerOnD16 (specsD16 𝔸) (effD16 𝔸) (axD16 𝔸) R (j.judg false)) : j.Holds (teqEqD16 𝔸) :=
  CEqD16.proof_sound_std_teq h

/-- **An equation between regions of the standard model derived with no law of threads and
locks**, with any rules: the denotations of its two sides are equal at the type, at each part of
the precondition.  So both sides are valid (`TEqAt.valid_left`, `TEqAt.valid_right`). -/
theorem CEqD16.teqAt_std_inner {R : Bool → CRuleD16 → Prop} {Γ : Ctx sigD16} {k : sigD16.LTy}
    {L : LTyRD16 (thrD16 𝔸).parts Γ k} {r r' : CTmD16 (thrD16 𝔸) Γ k .reg} {P : CAssnD16 (thrD16 𝔸) Γ}
    (h : CDerOnD16 (specsD16 𝔸) (effD16 𝔸) (axD16 𝔸) R (.eqReg false L r r' P)) : TEqAtD16 L r r' P :=
  (ceqReg_ofTEq_iff_teqAtD16 equivariantD16 noInventD16 Heap.w1).1 (CEqD16.sound_std_teq (j := .reg L r r' P) h)

/-- (T2) on the equation of `Std/EqExample.lean`: the two programs are equal at the type, at each
part of `obs(⊤, ∅)`. -/
theorem prog3_teqD16 : TEqAtD16 lty7D16 (prog3D16 (𝔸 := 𝔸)) exit7D16 (Ref.obsAD16 (thrD16 𝔸) [] ⊤ ∅) :=
  CEqD16.teqAt_std_inner (prog3_eqD16 false)

end Std

end SSA
