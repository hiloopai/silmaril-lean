module

public import Silmaril.SSA.RestrictiveExits.Refill.Thms
public import Silmaril.SSA.RestrictiveExits.Outer.Thms

/-!
# Outer rules in the §4.8 response tests

New proofs about Neel Krishnaswami's *ssa-v2*. See `NOTICES/KrishnaswamiSSA`.
The selection includes every action and ghost rule and twelve of the
fifteen thread and lock laws.
-/

@[expose] public section
namespace SSA.HavocIndependence

open Silmaril.SSA.RestrictiveExits.Outer

/-- Allow all outer exchanges and cancellation of acquire and release
at a whole lock. The other three cancellations can introduce a fresh
thread or lock into terms containing neither. -/
def withoutCreation (c : Law) : Prop :=
  c ≠ .forkJoin ∧ c ≠ .forkFirst ∧ c ≠ .newlockDestroy

end SSA.HavocIndependence
