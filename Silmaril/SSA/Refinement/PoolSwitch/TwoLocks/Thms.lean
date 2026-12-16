module

public import Silmaril.SSA.Refinement.PoolSwitch.TwoLocks.Defs
import Silmaril.Proofs.SSA.Refinement.PoolSwitch.TwoLocks

/-!
# The historical table is unsatisfiable for standard pool equality on runs

Independent consequence of Neel Krishnaswami's G4 and the typed two-share example.
-/

public section

namespace SSA.Designated.Ref.PoolSwitch.TwoLocks

open _root_.SSA.Designated.SC
open SC.Std (model thr poolEqR)

/-- The common validity domain contains the entire two-share precondition. -/
theorem valid : CValidReg post left pre ∧ CValidReg post right pre ∧ PoolEqAt left right pre :=
  Proofs.valid

/-- The fifth observation separates the regions. -/
theorem fails : ¬ PoolEqAtR left right pre :=
  Proofs.fails

/-- The obstacle persists for every effect semantics, algebra and axiom family. -/
theorem not_sat (Es : EffSem (model ℕ)) (𝓔 : CEffAlg (thr ℕ)) (Ax : CAx (thr ℕ)) :
    ¬ (poolEqR ℕ).Sat Es 𝓔 Ax true := fun h =>
  fails ((sat_poolR_iff _ _ _ _).1 h
    (show CLaw 𝓔 Ax (fun j => j.Valid Es) true post left right pre from
      CLaw.acquireAcquire _ _ _) valid.1 valid.2.1)

end SSA.Designated.Ref.PoolSwitch.TwoLocks
