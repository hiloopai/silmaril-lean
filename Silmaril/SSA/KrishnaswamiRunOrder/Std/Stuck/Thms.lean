module

public import Silmaril.SSA.KrishnaswamiPoolLawsR.Std.Stuck.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Std.UnitPred.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRunOrder.Std.Stuck

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/Stuck.lean
   Revision aec6fb553e800aebde68380dab7b86ef6da49fba. See docs/ssa/ssa-v2/krishnaswami-run-order.md. -/

@[expose] public section

namespace SSA.RunOrder

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Designated.SC

open Nom SepAlg _root_.SSA.RunOrder.Ref

open scoped Pointwise ProdAlg

namespace SC.Std

open _root_.SSA.Designated.SC.Std

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- **The equation of (N1) does not hold of the equality of pools of the standard model**, which is
on runs (refinement.md 4.3, 4.14).  At the half of a lock, `(acquire ℓ; release ℓ; exit ()) ⊕ exit () = exit ()`, which is
`acquire ℓ; release ℓ; exit () ≤ exit ()`, is false on runs: the left side is stuck beside an
environment that holds the lock, and `exit ()` is not.  It holds of the order of four clauses
(`Std.n1_le`). -/
theorem n1_not_leR : ¬ CEqReg (poolEq 𝔸) n1Ty (CTm.choice n1L n1R) n1R n1Pre :=
  proof_n1_not_leR

end

end SC.Std

end SSA.RunOrder
