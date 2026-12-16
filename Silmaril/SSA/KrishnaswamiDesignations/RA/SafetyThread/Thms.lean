module

public import Silmaril.SSA.KrishnaswamiCAS.RA.SafetyThread.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.RA.SafetyRel.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.RA.SafetyThread

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/SafetyThread.lean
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
  {I : Model 𝔸 𝒟 W} {Mem : Type} [NomSepAlg 𝔸 Mem] {R : RAV.Over I.Mt Mem}
  {T : ThrModel I.toInterpretation 𝒩}

section Rules

/-- (W1) for RA parts: the names of a join. -/
theorem rpsupp (R : RAV.Over I.Mt Mem) {a b c : Part 𝔸 Mem T.Fml} (h : Join a b c) :
    supp (𝔸 := 𝔸) c = supp a ∪ supp b :=
  proof_rpsupp R h

/-- A cell of an RA part has the same names held or not. -/
theorem supp_rcell_setHeld (ℓ : 𝔸) (cl : LCell T.Fml) (b : Bool) :
    supp (𝔸 := 𝔸) (cell Mem ℓ (cl.setHeld b)) = supp (cell Mem ℓ cl) :=
  proof_supp_rcell_setHeld ℓ cl b

/-- A known part whose erasure is a product is a product of two parts over the factors.  The view
is current for each, and the names of each are known. -/
theorem Kn.split {V : RA.View 𝔸} {D : Finset 𝔸} {r : Part 𝔸 Mem T.Fml} {h₁ h₂ : Part 𝔸 W T.Fml}
    (hc : R.Cur V r.1) (hr : supp (𝔸 := 𝔸) r ⊆ D) (hj : Join h₁ h₂ (R.eraseP r)) :
    ∃ r₁ r₂ : Part 𝔸 Mem T.Fml, Join r₁ r₂ r ∧ R.eraseP r₁ = h₁ ∧ R.eraseP r₂ = h₂ ∧
      R.Cur V r₁.1 ∧ R.Cur V r₂.1 ∧ supp (𝔸 := 𝔸) r₁ ⊆ D ∧ supp (𝔸 := 𝔸) r₂ ⊆ D :=
  Kn.proof_split hc hr hj

/-- The clause of `fork`, in the partial mode.  The part of `P` goes to the child, at the view of
the parent; the child ends with a part of `Q` at the view at which it stops.  The parent keeps the
frame and gets the handle. -/
theorem raPart_fork : (raPart R T).Fork :=
  proof_raPart_fork

/-- The clause of `join`, in the partial mode.  The handle is given up, and the part that the
child ended with arrives, at the view at which it stopped: the thread goes on at the join of the
two views. -/
theorem raPart_join : (raPart R T).Join :=
  proof_raPart_join

/-- The clause of `detach`.  The handle of a thread that ends with nothing is given up. -/
theorem raPart_detach : (raPart R T).Detach :=
  proof_raPart_detach

/-- The clause of `newlock`.  The part of `R` goes into the lock, at the view of the thread, and
the thread gets the whole of the lock. -/
theorem raPart_newlock {tot : Prop} : (raPart R T).Newlock tot :=
  proof_raPart_newlock

/-- The clause of `acquire`.  The fraction of the thread becomes a `held`, and the part of the
lock arrives, at the view at which it was released: the thread goes on at the join of the two
views.  The lockset of the `obs` gets the level of `R`. -/
theorem raPart_acquire {tot : Prop} : (raPart R T).Acquire tot :=
  proof_raPart_acquire

/-- The clause of `release`.  The part of `R` goes back, at the view of the thread, and the `held`
becomes a fraction again.  The lockset of the `obs` loses the level of `R`. -/
theorem raPart_release {tot : Prop} : (raPart R T).Release tot :=
  proof_raPart_release

/-- The clause of `destroy`.  A thread that has the whole lock, not held, takes what is in it, at
the view at which it was released. -/
theorem raPart_destroy : (raPart R T).Destroy :=
  proof_raPart_destroy

end Rules

end Ref

end SSA.Designated
