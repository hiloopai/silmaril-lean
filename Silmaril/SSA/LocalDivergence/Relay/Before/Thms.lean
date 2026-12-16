module

public import Silmaril.SSA.LocalDivergence.Relay.Round.Defs
import Silmaril.Proofs.SSA.LocalDivergence.Relay.Before

/-!
# Matching the creation of a relay worker

A target round can pick any finite capacity while retaining the names
chosen for the key, credential and worker in the source round. The pool
calculus is due to Neel Krishnaswami. See NOTICES/KrishnaswamiSSA for
attribution and source revision.
-/

public section
namespace SSA.LocalDivergence.Relay
open Nom Pool

variable {D B N : Finset ℤ} {σ σ' τ : Config Result} {t u : ℤ} {e : Entry}
  {m m' : Mark} {g z : PartR} {n : ℕ}

/-- Replay an ordinary parent step up to and including the fork. -/
theorem MarkEdge.before (he : MarkEdge t e m σ u B N m' σ')
    (pre : ∀ w s k l o, m ≠ .pair w s k l o)
    (hs : Step engine sem σ g u B N σ') (hf : FitsAt sem σ g z)
    (hd : Supports (↑D : Set ℤ) σ) (hg : supp g ⊆ D) (hb : Disjoint B D)
    (ha : Seats t e σ m) (hm : Matched t e n σ τ m) :
    ∃ N' τ', D ∪ N' = D ∪ N ∧ Step engine sem τ g u B N' τ' ∧ Matched t e n σ' τ' m' :=
  Proofs.MarkEdge.before he pre hs hf hd hg hb ha hm

end SSA.LocalDivergence.Relay
