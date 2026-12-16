module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.Thread.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.Valid.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.SafetyNode.Thms
import Silmaril.Proofs.SSA.Krishnaswami9BA.Conc.Thread

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/Thread.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ : Ctx S} {ξ : Comp Γ}

section Rules

variable (hW1 : NomSepAlg.W1 𝔸 W)

include hW1

/-- The clause of `fork`, in the partial mode.  The part of `P` goes to the child, which ends with
a part of `Q`; the parent keeps the frame and gets the handle. -/
theorem scPart_fork : (scPart T).Fork :=
  proof_scPart_fork hW1

/-- The clause of `join`, in the partial mode.  The handle is given up, and the part that the
child ended with arrives. -/
theorem scPart_join : (scPart T).Join :=
  proof_scPart_join hW1

/-- The clause of `detach`.  The handle of a thread that ends with nothing is given up. -/
theorem scPart_detach : (scPart T).Detach :=
  proof_scPart_detach hW1

/-- The clause of `newlock`.  The part of `R` goes into the lock, and the thread gets the whole of
the lock. -/
theorem scPart_newlock {tot : Prop} : (scPart T).Newlock tot :=
  proof_scPart_newlock hW1

/-- The clause of `acquire`.  The fraction of the thread becomes a `held`, and the part of the
lock arrives.  The lockset of the `obs` gets the level of `R`. -/
theorem scPart_acquire {tot : Prop} : (scPart T).Acquire tot :=
  proof_scPart_acquire hW1

/-- The clause of `release`.  The part of `R` goes back, and the `held` becomes a fraction again.
The lockset of the `obs` loses the level of `R`. -/
theorem scPart_release {tot : Prop} : (scPart T).Release tot :=
  proof_scPart_release hW1

/-- The clause of `destroy`.  A thread that has the whole lock, not held, takes what is in
it. -/
theorem scPart_destroy : (scPart T).Destroy :=
  proof_scPart_destroy hW1

end Rules

end Ref

end SSA
