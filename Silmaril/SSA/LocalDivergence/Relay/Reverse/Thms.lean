module

public import Silmaril.SSA.LocalDivergence.Relay.Safety.Thms
import Silmaril.SSA.PoolTraces.Comparison.Thms
import Silmaril.Proofs.SSA.LocalDivergence.Relay.Reverse

/-!
# Reverse comparison of the relay

A target choice of capacity `n` is a source choice of index `n + 1` with
the same fresh key. After projection the continuations coincide. Neel
Krishnaswami's reverse uniformity theorem requires no name retention.
See NOTICES/KrishnaswamiSSA for attribution and source revision.
-/

public section
namespace SSA.LocalDivergence.Relay
open Nom Pool

variable {D : Finset ℤ} {e : Entry} {p : PartR}

/-- The projected source round admits every observation of the target round. -/
theorem reverse_round (hs : params ⊆ D) (he : Supports (↑D : Set ℤ) (Tree.ret e : Code Entry))
    (hp : (e, p) ∈ J D) :
    Le engine sem D (target (project e)) (Tree.bind (source e) (Tree.rmap project)) p :=
  Proofs.Reverse.reverse_round hs he hp

/-- The source loop admits every observation of the target loop. -/
theorem reverse_loop (hs : params ⊆ D) (he : Supports (↑D : Set ℤ) (Tree.ret e : Code Entry))
    (hp : (e, p) ∈ J D) :
    Le engine sem D (Tree.dagger target (project e)) (Tree.dagger source e) p :=
  Le.unif' unif (fun _ _ _ => reverse_round) hs he hp

end SSA.LocalDivergence.Relay
