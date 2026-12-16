module

public import Silmaril.SSA.Krishnaswami9BA.Conc.ThreadTot.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.Thread.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.ValidTot.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.Conc.ThreadTot

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/ThreadTot.lean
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
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {l : S.LTy}

/-- The postcondition of a tree whose part has an `obs` does not depend on the lockset at the
start. -/
theorem postPT_obs (Post : PostL T l) (m : WithTop ℕ) (O₁ O₂ O O' O'' : Finset ℕ) :
    postPT Post (Obs.obs m O₁) O O'' ⊆ postPT Post (Obs.obs m O₂) O' O'' :=
  proof_postPT_obs Post m O₁ O₂ O O' O''

variable (hW1 : NomSepAlg.W1 𝔸 W)

include hW1

/-- The clause of `fork`, in the total mode.  The part of `P` goes to the child, and has no held
cell.  The child starts at the level of `Q` with no lock, and ends with a part of `Q` and no lock.
The parent keeps the frame and gets the handle. -/
theorem scTot_fork : (scTot T).ForkT :=
  proof_scTot_fork hW1

/-- The clause of `join`, in the total mode.  The handle is given up, and the part that the child
ended with arrives.  The level of `Q` is below the level of the thread and below its lockset. -/
theorem scTot_join : (scTot T).JoinT :=
  proof_scTot_join hW1

/-- The clause of `detach`.  The handle of a thread that ends with nothing is given up. -/
theorem scTot_detach : (scTot T).Detach :=
  proof_scTot_detach hW1

/-- The clause of `newlock`.  The part of `R` goes into the lock, and has no held cell.  The
thread gets the whole of the lock. -/
theorem scTot_newlock {tot : Prop} (ht : tot) : (scTot T).Newlock tot :=
  proof_scTot_newlock hW1 ht

/-- The clause of `acquire`.  The level of `R` is below the level of the thread and below its
lockset. -/
theorem scTot_acquire {tot : Prop} (ht : tot) : (scTot T).Acquire tot :=
  proof_scTot_acquire hW1 ht

/-- The clause of `release`.  The part of `R` goes back, and has no held cell. -/
theorem scTot_release {tot : Prop} (ht : tot) : (scTot T).Release tot :=
  proof_scTot_release hW1 ht

/-- The clause of `destroy`.  A thread that has the whole lock, not held, takes what is in
it. -/
theorem scTot_destroy : (scTot T).Destroy :=
  proof_scTot_destroy hW1

end Ref

end SSA.Designated
