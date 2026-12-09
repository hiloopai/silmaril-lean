module

public import Silmaril.Computability.Pds.Store.Defs
public import Silmaril.Computability.Pds.Saturation.Defs

/-! # Finite-universe caps for the prepared query's tables

The predicates the bounds in `Store.Bounds.Thms` are stated under. -/

@[expose] public section

namespace Silmaril.Computability.Pds.Store

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Encode
open Silmaril.Computability.Pds.Saturation

/-- A unary input-length cap for the canonical state and letter regions: at most `L` declarations,
at most `L` letters, and every encoded declaration and letter at most `L` tokens. -/
def CanonicalSizeCap (states : List (Nat ⊕ Nat)) (letters : List Nat) (L : Nat) : Prop :=
  states.length ≤ L ∧ letters.length ≤ L ∧
    (∀ q ∈ states, (encState q).length ≤ L) ∧
    (∀ γ ∈ letters, (encNat γ).length ≤ L)

/-- The finite-universe invariant of a prepared query's initial table: the region caps, a
duplicate-free table inside the candidate universe, and rules whose sources and popped letters
are declared. -/
def PreparedTableInvariant (states : List (Nat ⊕ Nat)) (letters : List Nat)
    (sys : System Nat Nat) (A : Automaton (Nat ⊕ Nat) Nat) (L : Nat) : Prop :=
  CanonicalSizeCap states letters L ∧
  A.edges.Nodup ∧
  (∀ e ∈ A.edges, e ∈ Saturation.candidateEdges states letters) ∧
  (∀ r ∈ sys.rules, (Sum.inl r.source : Nat ⊕ Nat) ∈ states) ∧
  (∀ r ∈ sys.rules, r.pop ∈ letters)

end Silmaril.Computability.Pds.Store

end
