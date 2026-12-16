module

public import Silmaril.SSA.LocalDivergence.Relay.Owned.Defs
public import Silmaril.SSA.LocalDivergence.Relay.Positive.Defs

/-!
# Workers ready to take the relay channel

The pool and its parts are from Neel Krishnaswami's calculus.
See NOTICES/KrishnaswamiSSA for attribution and source revision.
-/

@[expose] public section
namespace SSA.LocalDivergence.Relay

/-- The worker is waiting to acquire the channel and owns the resources for its task. -/
def ActorAt (σ : Config Unit) (t : ℤ) (w : Worker) (a : Task) : Prop :=
  ∃ p i, σ.pool.val t = some (work w (.take a), p) ∧ Owned w i (.take a) p

end SSA.LocalDivergence.Relay
