module

public import Silmaril.SSA.KrishnaswamiDesignations.Std.Stuck.Thms
public import Silmaril.SSA.KrishnaswamiStageOps.Std.UnitPred.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Std.EqPoolR.Thms
public import Silmaril.SSA.KrishnaswamiPoolLawsR.Conc.Sound.Thms
import Silmaril.Proofs.SSA.KrishnaswamiPoolLawsR.Std.Stuck

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/Stuck.lean
   Revision 3548d4609196fb85f5663512b73679f7edd3fe5a. See docs/ssa/ssa-v2/krishnaswami-pool-laws-r.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Designated.SC

open Nom SepAlg _root_.SSA.Designated.Ref

open scoped Pointwise ProdAlg

namespace SC.Std

open _root_.SSA.Std

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- **(N1) with the fifth clause, at one part** (refinement.md 4.3).  At each environment the
precondition `obs(1, ∅) ∗ lock_½(ℓ, x ↦ −)` has a part at which the clause fails of
`acquire ℓ; release ℓ; exit ()` and `exit ()`, whatever names are known: beside the environment
that holds the lock and does not move, the first is stuck and the second is not. -/
theorem n1_not_showsStuckS_part (γ : (model 𝔸).env [Ty.base SBase.lck, Ty.base SBase.loc]) :
    ∃ q ∈ (n1Pre (𝔸 := 𝔸)).sat γ, ∀ D : Finset 𝔸,
      ¬ Pool.ShowsStuckS (model 𝔸).Mt (thr 𝔸).sem (fun _ => ∅) D (n1L.den γ) (n1R.den γ) q.1 :=
  proof_n1_not_showsStuckS_part γ

/-- **The equation of (N1) does not hold of the equality of pools on runs** (refinement.md 4.3,
4.14).  At the half of a lock, `(acquire ℓ; release ℓ; exit ()) ⊕ exit () = exit ()`, which is
`acquire ℓ; release ℓ; exit () ≤ exit ()`, is false on runs: the left side is stuck beside an
environment that holds the lock, and `exit ()` is not.  It holds of the order of four clauses
(`Std.n1_le`). -/
theorem n1_not_leR : ¬ CEqReg (poolEqR 𝔸) n1Ty (CTm.choice n1L n1R) n1R n1Pre :=
  proof_n1_not_leR

end

end SC.Std

end SSA.Designated
