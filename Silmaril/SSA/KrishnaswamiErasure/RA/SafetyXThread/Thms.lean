module

public import Silmaril.SSA.KrishnaswamiErasure.RA.SafetyX.Thms
public import Silmaril.SSA.KrishnaswamiCAS.RA.Atomic.SafeNodes.Thms
import Silmaril.Proofs.SSA.KrishnaswamiErasure.RA.SafetyXThread

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/SafetyXThread.lean
   Revision 38a3f6c3eb04c11840c4aebe570a09fdc1219ede. See docs/ssa/ssa-v2/krishnaswami-erasure.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W] {I : Interpretation 𝔸 𝒟 W} {Mem : Type} [NomSepAlg 𝔸 Mem]
  {T : ThrModel I 𝒩} {Er : RAV.Erasure 𝔸 W Mem} {MR : Machine 𝔸 (I.sig.withView 𝔸) Mem}
  {E : RAV.XFam 𝔸 I.sig Mem T.Fml}

section Rules

/-- A part with no state, no token and the obligation token `o`, beside a part with no obligation
token. -/
theorem joinL_obs (p : Part 𝔸 W T.Fml) (o : Obs) :
    Join ((emp, o) : LPart 𝔸 W T.Fml) (p, Obs.none) (p, o) :=
  proof_joinL_obs p o

/-- Two parts with no obligation token, beside each other. -/
theorem joinL_none {p p' pp : Part 𝔸 W T.Fml} (h : Join p p' pp) (o : Obs) :
    Join ((p, Obs.none) : LPart 𝔸 W T.Fml) (p', o) (pp, o) :=
  proof_joinL_none h o

/-- (W1) for RA parts: the names of a join. -/
theorem rpsupp_erasure (Er : RAV.Erasure 𝔸 W Mem) {a b c : Part 𝔸 Mem T.Fml} (h : Join a b c) :
    supp (𝔸 := 𝔸) c = supp a ∪ supp b :=
  proof_rpsupp_erasure Er h

/-- A cell of an RA part has the same names held or not. -/
theorem supp_rcell_setHeld_erasure (ℓ : 𝔸) (cl : LCell T.Fml) (b : Bool) :
    supp (𝔸 := 𝔸) (cell Mem ℓ (cl.setHeld b)) = supp (cell Mem ℓ cl) :=
  proof_supp_rcell_setHeld_erasure ℓ cl b

/-- A known part whose erasure is a product is a product of two parts over the factors.  The view
is current for each, and the names of each are known. -/
theorem Kn.split_erasure {V : RA.View 𝔸} {D : Finset 𝔸} {r : Part 𝔸 Mem T.Fml} {h₁ h₂ : Part 𝔸 W T.Fml}
    (hc : Er.Cur V r.1) (hr : supp (𝔸 := 𝔸) r ⊆ D) (hj : Join h₁ h₂ (Er.eraseP r)) :
    ∃ r₁ r₂ : Part 𝔸 Mem T.Fml, Join r₁ r₂ r ∧ Er.eraseP r₁ = h₁ ∧ Er.eraseP r₂ = h₂ ∧
      Er.Cur V r₁.1 ∧ Er.Cur V r₂.1 ∧ supp (𝔸 := 𝔸) r₁ ⊆ D ∧ supp (𝔸 := 𝔸) r₂ ⊆ D :=
  Kn.proof_split_erasure hc hr hj

/-- The clause of `fork`, in the partial mode.  The part of `P` goes to the child, at the view of
the parent; the child ends with a part of `Q` at the view at which it stops.  The parent keeps the
frame and gets the handle. -/
theorem xPart_fork : (xPart Er MR T E).Fork :=
  proof_xPart_fork

/-- The clause of `join`, in the partial mode.  The handle is given up, and the part that the
child ended with arrives, at the view at which it stopped: the thread goes on at the join of the
two views. -/
theorem xPart_join : (xPart Er MR T E).Join :=
  proof_xPart_join

/-- The clause of `detach`.  The handle of a thread that ends with nothing is given up. -/
theorem xPart_detach : (xPart Er MR T E).Detach :=
  proof_xPart_detach

/-- The clause of `newlock`.  The part of `R` goes into the lock, at the view of the thread, and
the thread gets the whole of the lock. -/
theorem xPart_newlock {tot : Prop} : (xPart Er MR T E).Newlock tot :=
  proof_xPart_newlock

/-- The clause of `acquire`.  The fraction of the thread becomes a `held`, and the part of the
lock arrives, at the view at which it was released: the thread goes on at the join of the two
views.  The lockset of the `obs` gets the level of `R`. -/
theorem xPart_acquire {tot : Prop} : (xPart Er MR T E).Acquire tot :=
  proof_xPart_acquire

/-- The clause of `release`.  The part of `R` goes back, at the view of the thread, and the `held`
becomes a fraction again.  The lockset of the `obs` loses the level of `R`. -/
theorem xPart_release {tot : Prop} : (xPart Er MR T E).Release tot :=
  proof_xPart_release

/-- The clause of `destroy`.  A thread that has the whole lock, not held, takes what is in it, at
the view at which it was released. -/
theorem xPart_destroy : (xPart Er MR T E).Destroy :=
  proof_xPart_destroy

end Rules

end Ref

end SSA.Designated
