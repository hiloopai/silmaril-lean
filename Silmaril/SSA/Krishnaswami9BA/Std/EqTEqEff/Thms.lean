module

public import Silmaril.SSA.KrishnaswamiDec16.Std.EqTEqEff.Thms
public import Silmaril.SSA.Krishnaswami9BA.Std.EqTEq.Thms
public import Silmaril.SSA.Krishnaswami9BA.Std.EqExample.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.EqTEqEff.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.EqSound.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.EqTEqDetLe.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.EqTEq.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.EqUnif.Thms
import Silmaril.Proofs.SSA.Krishnaswami9BA.Std.EqTEqEff

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/EqTEqEff.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Std

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- Equality at a type of the standard model has what the rule `det` asks. -/
theorem detSound_teqEq9BA : (teqEqD16 𝔸).DetSound9BA (effSemD16 𝔸) :=
  proof_detSound_teqEq9BA

/-- **(T2) at the standard model**, for an equation derived with no law of threads and locks, with
any rules: it holds of equality at a type. -/
theorem CEq9BA.sound_std_teq {R : Bool → CRuleD16 → Prop} {j : CEqJ9BA (thrD16 𝔸)}
    (h : CDerOn9BA (specsD16 𝔸) (eff9BA 𝔸) (ax9BA 𝔸) R (j.judg false)) : j.Holds (teqEqD16 𝔸) :=
  CEq9BA.proof_sound_std_teq h

/-- **An equation between regions of the standard model derived with no law of threads and
locks**, with any rules: the denotations of its two sides are equal at the type, at each part of
the precondition.  So both sides are valid (`TEqAt.valid_left`, `TEqAt.valid_right`). -/
theorem CEq9BA.teqAt_std_inner {R : Bool → CRuleD16 → Prop} {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy}
    {L : LTyRD16 (thrD16 𝔸).parts Γ k} {r r' : CTm9BA (thrD16 𝔸) Γ ξ k .reg} {P : CAssnD16 (thrD16 𝔸) Γ}
    (h : CDerOn9BA (specsD16 𝔸) (eff9BA 𝔸) (ax9BA 𝔸) R (.eqReg false L r r' P)) : TEqAt9BA L r r' P :=
  (ceqReg_ofTEq_iff_teqAt9BA equivariantD16 noInventD16 Heap.w1).1 (CEq9BA.sound_std_teq (j := .reg L r r' P) h)

/-- (T2) on the equation of `Std/EqExample.lean`: the two programs are equal at the type, at each
part of `obs(⊤, ∅)`. -/
theorem prog3_teq9BA : TEqAt9BA lty7D16 (prog39BA (𝔸 := 𝔸)) exit79BA (Ref.obsAD16 (thrD16 𝔸) [] ⊤ ∅) :=
  CEq9BA.teqAt_std_inner (prog3_eq9BA false)

end Std

end SSA
