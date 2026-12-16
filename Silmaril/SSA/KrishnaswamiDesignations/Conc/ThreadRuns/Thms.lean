module

public import Silmaril.SSA.KrishnaswamiRunSafety.Conc.ThreadRuns.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.StepRuns.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.Thread.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.Conc.ThreadRuns

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/ThreadRuns.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ}

section Rules

variable (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) (hI : I.mach.NoInvent)
  (hL : ∀ a, I.mach.LocalAct a)

include hE hW1 hI hL

/-- The clause of `fork`, in the partial mode.  The part of `P` goes to the child, which ends with
a part of `Q`; the parent keeps the frame and gets the handle. -/
theorem scRuns_fork : (scRuns T).Fork :=
  proof_scRuns_fork hE hW1 hI hL

/-- The clause of `join`, in the partial mode.  The handle is given up, and the part that the
child ended with arrives. -/
theorem scRuns_join : (scRuns T).Join :=
  proof_scRuns_join hE hW1 hI hL

/-- The clause of `detach`.  The handle of a thread that ends with nothing is given up. -/
theorem scRuns_detach : (scRuns T).Detach :=
  proof_scRuns_detach hE hW1 hI hL

/-- The clause of `newlock`.  The part of `R` goes into the lock, and the thread gets the whole of
the lock. -/
theorem scRuns_newlock {tot : Prop} : (scRuns T).Newlock tot :=
  proof_scRuns_newlock hE hW1 hI hL

/-- The clause of `acquire`.  The fraction of the thread becomes a `held`, and the part of the
lock arrives.  The lockset of the `obs` gets the level of `R`. -/
theorem scRuns_acquire {tot : Prop} : (scRuns T).Acquire tot :=
  proof_scRuns_acquire hE hW1 hI hL

/-- The clause of `release`.  The part of `R` goes back, and the `held` becomes a fraction again.
The lockset of the `obs` loses the level of `R`. -/
theorem scRuns_release {tot : Prop} : (scRuns T).Release tot :=
  proof_scRuns_release hE hW1 hI hL

/-- The clause of `destroy`.  A thread that has the whole lock, not held, takes what is in
it. -/
theorem scRuns_destroy : (scRuns T).Destroy :=
  proof_scRuns_destroy hE hW1 hI hL

end Rules

end Ref

end SSA.Designated
