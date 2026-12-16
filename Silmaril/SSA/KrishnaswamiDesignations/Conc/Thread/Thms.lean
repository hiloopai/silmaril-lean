module

public import Silmaril.SSA.Krishnaswami9BA.Conc.Thread.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.SafetyNode.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.Valid.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.Conc.Thread

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/Thread.lean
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

/-- A part with no state, no token and the obligation token `o`, beside a part with no obligation
token. -/
theorem join_obs (p : Part 𝔸 W T.Fml) (o : Obs) :
    Join ((emp, o) : LPart 𝔸 W T.Fml) (p, Obs.none) (p, o) :=
  proof_join_obs p o

/-- Two parts with no obligation token, beside each other. -/
theorem join_none {p p' pp : Part 𝔸 W T.Fml} (h : Join p p' pp) (o : Obs) :
    Join ((p, Obs.none) : LPart 𝔸 W T.Fml) (p', o) (pp, o) :=
  proof_join_none h o

/-- (W1) for parts: the names of a join. -/
theorem psupp (hW1 : NomSepAlg.W1 𝔸 W) {a b c : Part 𝔸 W T.Fml} (h : Join a b c) :
    supp (𝔸 := 𝔸) c = supp a ∪ supp b :=
  proof_psupp hW1 h

/-- A cell has the same names held or not. -/
theorem supp_cell_setHeld (ℓ : 𝔸) (cl : LCell T.Fml) (b : Bool) :
    supp (𝔸 := 𝔸) (cell W ℓ (cl.setHeld b)) = supp (cell W ℓ cl) :=
  proof_supp_cell_setHeld ℓ cl b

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

end SSA.Designated
