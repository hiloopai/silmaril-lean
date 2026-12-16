module

public import Silmaril.SSA.LocalDivergence.Relay.Program.Defs

/-!
# Replacing a worker's credential by a finite capacity

The worker protocol runs in Neel Krishnaswami's pool calculus.
See NOTICES/KrishnaswamiSSA for attribution and source revision.
-/

@[expose] public section
namespace SSA.LocalDivergence.Relay

/-- Keep both names and authorize levels strictly below `n`. -/
def capacity (w : Worker) (n : ℕ) : Worker := { w with credit := .inl n }

/-- A phase only demands a bound when it allocates a certificate. -/
def Within (n : ℕ) (k : Phase) : Prop :=
  ∀ a i next, k = .make a i next → i < n

end SSA.LocalDivergence.Relay
