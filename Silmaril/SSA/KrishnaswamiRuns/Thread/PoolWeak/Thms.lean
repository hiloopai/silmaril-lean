module

public import Silmaril.SSA.Krishnaswami.Thread.PoolWeak.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRuns.Thread.PoolWeak

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Thread/PoolWeak.lean
   Revision 5f29657e4c03b9bd407e591ba9a912bad3c82c35. See docs/ssa/ssa-v2/krishnaswami-runs.md. -/

@[expose] public section

namespace SSA

namespace Sys

variable {St St' : Type*}

namespace WSim

variable {U : Sys St} {V : Sys St'} {R : St → St' → Prop} {μ : St → Nat}

/-- A weak simulation under `R` is one under a relation that implies `R` and that a transition of
the first system keeps, whatever the second does. -/
theorem sub {R' : St → St' → Prop} (hS : WSim U V R μ) (hsub : ∀ u v, R' u v → R u v)
    (hkeep : ∀ u v u' v', R' u v → U.tr u u' → R u' v' → R' u' v') : WSim U V R' μ :=
  proof_sub hS hsub hkeep

end WSim

end Sys

end SSA
