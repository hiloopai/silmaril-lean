module

public import Silmaril.SSA.LocalDivergence.Relay.Round.Defs
public import Silmaril.SSA.LocalDivergence.Relay.Reverse.Thms
import Silmaril.Proofs.SSA.LocalDivergence.Relay.Round.Order

/-!
# Equivalent projected rounds of the certificate relay

All four observations in Neel Krishnaswami's pool order are quantified over
arbitrary named environments. A different finite capacity can simulate
each observed run, including an infinite sequence of marked moves.
See NOTICES/KrishnaswamiSSA for attribution and source revision.
-/

public section
namespace SSA.LocalDivergence.Relay
open Nom Pool

variable {D : Finset ℤ} {e : Entry} {p : PartR}

/-- Any observation of the source round after projection is a target observation. -/
theorem forward_round (hs : params ⊆ D) (he : Supports (↑D : Set ℤ) (Tree.ret e : Code Entry))
    (hp : (e, p) ∈ J D) :
    Le engine sem D (Tree.bind (source e) (Tree.rmap project)) (target (project e)) p :=
  Proofs.Round.forward_round hs he hp

/-- Equality in both directions at every supported invariant entry. -/
theorem round_equiv (hs : params ⊆ D) (he : Supports (↑D : Set ℤ) (Tree.ret e : Code Entry))
    (hp : (e, p) ∈ J D) :
    Pool.Equiv engine sem D (Tree.bind (source e) (Tree.rmap project)) (target (project e)) p :=
  ⟨forward_round hs he hp, reverse_round hs he hp⟩

end SSA.LocalDivergence.Relay
