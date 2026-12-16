module

public import Silmaril.SSA.LocalDivergence.Relay.Program.Defs
public import Silmaril.SSA.LocalDivergence.Relay.Sem.Defs

/-!
# Parent resources in Neel Krishnaswami's pool calculus

See NOTICES/KrishnaswamiSSA for attribution and source revision.
-/

@[expose] public section
namespace SSA.LocalDivergence.Relay
open SepAlg
open scoped ProdAlg

/-- After `n` forks the parent owns an unheld share of the channel lock.
Its part may include other resources, such as handles of earlier workers. -/
def ParentAt (σ : Config Unit) (n : ℕ) (c : Code Unit) : Prop :=
  ∃ p, σ.pool.val seed = some (c, p) ∧ Sub (handling wire n false) p

end SSA.LocalDivergence.Relay
