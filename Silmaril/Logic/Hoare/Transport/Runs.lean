module

public import Silmaril.Logic.Hoare.Transport.Observations
import Silmaril.Proofs.Logic.Hoare.Transport.Runs

/-! # From maximal-run coverage to a typed refinement -/

@[expose] public section

namespace Silmaril.Logic.Hoare.Transport

open Typed Silmaril.Semantics.Operational

variable {C D A B S T E F X Y : Type*}
  (M : HasRuns (C × A) S E X) (N : HasRuns (D × B) T F Y)

/-- Compile code forwards and project concrete inputs and returns backwards.
Coverage compares *maximal* runs, including nonreturns. It can be
discharged by `RunCoverage.raw_le_completed` on a common entry interface.
Coverage alone neither supplies a concrete entry nor excludes concrete UB. -/
def ofRuns (compile : C → D) (project : B → A) (ret : Y → X)
    (entry : ∀ c b, (∃ s, M.initial (c, project b) s) → ∃ t, N.initial (compile c, b) t)
    (ub : ∀ c b, N.toHasOpSem.UBReachable (compile c, b) →
      M.toHasOpSem.UBReachable (c, project b))
    (cover : ∀ c b, N.raw (terminalView ret) (compile c, b) ⊆
      M.completed (terminalView id) (c, project b)) : Refinement (Runs.logic M) (Runs.logic N) :=
  (pullback (Runs.model M) (Runs.model N) id id compile project (Set.preimage ret)
    (fun h => Set.preimage_mono h)).ofWP
    (fun c _ b h => by exact Proofs.liberal (entry c b) (ub c b) (cover c b) h)
    (fun c _ b h => by exact Proofs.total (entry c b) (ub c b) (cover c b) h)

end Silmaril.Logic.Hoare.Transport
