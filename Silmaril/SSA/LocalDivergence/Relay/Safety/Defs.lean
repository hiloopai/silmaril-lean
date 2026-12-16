module

public import Silmaril.SSA.LocalDivergence.Relay.Program.Defs
public import Silmaril.SSA.LocalDivergence.Relay.Sem.Defs

/-!
# Loop invariants for the relay

The parent retains at least a `1 / 2 ^ i` unheld share of the channel
after `i` forks. Projection preserves the index exactly. Neither invariant
restricts the other resources of the parent or the names known to the pool.

The pool calculus is due to Neel Krishnaswami. See NOTICES/KrishnaswamiSSA.
-/

@[expose] public section
namespace SSA.LocalDivergence.Relay
open SepAlg
open scoped ProdAlg

/-- Invariant at entry to a source round. -/
def J (_ : Finset ℤ) : Set (Entry × PartR) :=
  {z | Sub (handling wire z.1.1.1 false) z.2}

/-- Invariant at entry to a target round. -/
def J' (_ : Finset ℤ) : Set (Tag × PartR) :=
  {z | Sub (handling wire z.1.1 false) z.2}

end SSA.LocalDivergence.Relay
