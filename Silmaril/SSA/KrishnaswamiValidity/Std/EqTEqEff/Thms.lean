module

public import Silmaril.SSA.Krishnaswami9BA.Std.EqTEqEff.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.EqSound.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Std.EqExample.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Std.EqTEq.Thms
import Silmaril.Proofs.SSA.KrishnaswamiValidity.Std.EqTEqEff

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/EqTEqEff.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Std

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- **(T2) at the standard model**, for an equation derived with no law of threads and locks, with
any rules: it holds of equality at a type. -/
theorem Graded.CEq.sound_std_teq {R : Bool → CRuleD16 → Prop} {j : CEqJ9BA (thrD16 𝔸)}
    (h : Graded.CDerOn (specsD16 𝔸) (Graded.eff 𝔸) (ax9BA 𝔸) R (j.judgGraded false)) : j.Holds (teqEqD16 𝔸) :=
  Graded.CEq.proof_sound_std_teq h

/-- **An equation between regions of the standard model derived with no law of threads and
locks**, with any rules: the denotations of its two sides are equal at the type, at each part of
the precondition.  So both sides are valid (`TEqAt.valid_left`, `TEqAt.valid_right`). -/
theorem Graded.CEq.teqAt_std_inner {R : Bool → CRuleD16 → Prop} {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy}
    {L : LTyRD16 (thrD16 𝔸).parts Γ k} {r r' : CTm9BA (thrD16 𝔸) Γ ξ k .reg} {P : CAssnD16 (thrD16 𝔸) Γ}
    (h : Graded.CDerOn (specsD16 𝔸) (Graded.eff 𝔸) (ax9BA 𝔸) R (.eqReg false L r r' P)) : TEqAt9BA L r r' P :=
  (ceqReg_ofTEq_iff_teqAt9BA equivariantD16 noInventD16 Heap.w1).1 (Graded.CEq.sound_std_teq (j := .reg L r r' P) h)

end Std

end SSA
