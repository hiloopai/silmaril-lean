module

public import Silmaril.SSA.KrishnaswamiDesignations.RA.SafetyThread.Thms
public import Silmaril.SSA.KrishnaswamiErasure.RA.SafetyRel.Thms
public import Silmaril.SSA.KrishnaswamiErasure.RA.SafetyXThread.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/SafetyThread.lean
   Revision 38a3f6c3eb04c11840c4aebe570a09fdc1219ede. See docs/ssa/ssa-v2/krishnaswami-erasure.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {Mem : Type} [NomSepAlg 𝔸 Mem] {R : RAV.Over I.Mt Mem}
  {T : ThrModel I.toInterpretation 𝒩}

section Rules

/-- The clause of `fork`, in the partial mode.  The part of `P` goes to the child, at the view of
the parent; the child ends with a part of `Q` at the view at which it stops.  The parent keeps the
frame and gets the handle. -/
theorem raPart_fork_via_xPart : (raPart R T).Fork := by
  rw [raPart_eq_xPart]
  exact xPart_fork

/-- The clause of `join`, in the partial mode.  The handle is given up, and the part that the
child ended with arrives, at the view at which it stopped: the thread goes on at the join of the
two views. -/
theorem raPart_join_via_xPart : (raPart R T).Join := by
  rw [raPart_eq_xPart]
  exact xPart_join

/-- The clause of `detach`.  The handle of a thread that ends with nothing is given up. -/
theorem raPart_detach_via_xPart : (raPart R T).Detach := by
  rw [raPart_eq_xPart]
  exact xPart_detach

/-- The clause of `newlock`.  The part of `R` goes into the lock, at the view of the thread, and
the thread gets the whole of the lock. -/
theorem raPart_newlock_via_xPart {tot : Prop} : (raPart R T).Newlock tot := by
  rw [raPart_eq_xPart]
  exact xPart_newlock

/-- The clause of `acquire`.  The fraction of the thread becomes a `held`, and the part of the
lock arrives, at the view at which it was released: the thread goes on at the join of the two
views.  The lockset of the `obs` gets the level of `R`. -/
theorem raPart_acquire_via_xPart {tot : Prop} : (raPart R T).Acquire tot := by
  rw [raPart_eq_xPart]
  exact xPart_acquire

/-- The clause of `release`.  The part of `R` goes back, at the view of the thread, and the `held`
becomes a fraction again.  The lockset of the `obs` loses the level of `R`. -/
theorem raPart_release_via_xPart {tot : Prop} : (raPart R T).Release tot := by
  rw [raPart_eq_xPart]
  exact xPart_release

/-- The clause of `destroy`.  A thread that has the whole lock, not held, takes what is in it, at
the view at which it was released. -/
theorem raPart_destroy_via_xPart : (raPart R T).Destroy := by
  rw [raPart_eq_xPart]
  exact xPart_destroy

end Rules

end Ref

end SSA.Designated
