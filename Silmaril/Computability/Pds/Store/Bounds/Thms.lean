module

public import Silmaril.Computability.Pds.Store.Thms
public import Silmaril.Computability.Pds.Store.Bounds.Defs
import Silmaril.Proofs.Computability.Pds.Store.Bounds

/-! # Finite-universe bounds on the prepared query's tables

Every table the saturation rounds reach lies inside the canonical candidate universe
`Saturation.candidateEdges states letters`, so its serialized store is bounded by the number of
candidate edges times one record and its separator. With a unary cap `L` on the declaration and
letter regions, one candidate record is at most `(L + 1) * (L + 2)` tokens, and this closes the
`TB` premise of `query_machine` for **every** round count.

The round charge `RD` and the word-and-acceptance charge `JW` are not discharged here, and no
complexity-class statement follows. -/

public section

namespace Silmaril.Computability.Pds.Store

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Encode
open Silmaril.Computability.Pds.Saturation

/-- One candidate edge's record: a source and a letter of at most `L` tokens each, a unary count
of at most `L + 1` tokens, and at most `L` targets of at most `L` tokens each. -/
theorem candidate_record_length_le (states : List (Nat ⊕ Nat)) (letters : List Nat) (L : Nat)
    (hcap : CanonicalSizeCap states letters L)
    {e : Edge (Nat ⊕ Nat) Nat}
    (he : e ∈ Saturation.candidateEdges states letters) :
    (encEdge e).length ≤ (L + 1) * (L + 2) :=
  Proofs.Computability.Pds.Store.candidate_record_length_le states letters L hcap he

/-- A duplicate-free table inside the candidate universe serializes to at most the candidate
count times one record and its separator. -/
theorem edgeStore_length_le_of_subset (states : List (Nat ⊕ Nat)) (letters : List Nat)
    (L : Nat) (hcap : CanonicalSizeCap states letters L)
    {es : List (Edge (Nat ⊕ Nat) Nat)}
    (hnd : es.Nodup)
    (hes : ∀ e ∈ es, e ∈ Saturation.candidateEdges states letters) :
    (edgeStore es).length ≤
      (states.length * (letters.length * 2 ^ states.length)) * ((L + 1) * (L + 2) + 1) :=
  Proofs.Computability.Pds.Store.edgeStore_length_le_of_subset states letters L hcap hnd hes

/-- One saturation round stays inside the candidate universe. -/
theorem satStep_subset_universe {states : List (Nat ⊕ Nat)} {letters : List Nat}
    {sys : System Nat Nat} {B : Automaton (Nat ⊕ Nat) Nat}
    (hB : ∀ e ∈ B.edges, e ∈ Saturation.candidateEdges states letters)
    (hsource : ∀ r ∈ sys.rules, (Sum.inl r.source : Nat ⊕ Nat) ∈ states)
    (hpop : ∀ r ∈ sys.rules, r.pop ∈ letters) :
    ∀ e ∈ (Saturation.satStep states sys B).edges,
      e ∈ Saturation.candidateEdges states letters :=
  Proofs.Computability.Pds.Store.satStep_subset_universe hB hsource hpop

/-- Every table saturation reaches, after any number of rounds, satisfies the same bound. -/
theorem saturate_edgeStore_length_le (states : List (Nat ⊕ Nat)) (letters : List Nat)
    (sys : System Nat Nat) (A : Automaton (Nat ⊕ Nat) Nat) (L n : Nat)
    (hcap : CanonicalSizeCap states letters L)
    (hnd : A.edges.Nodup)
    (huniv : ∀ e ∈ A.edges, e ∈ Saturation.candidateEdges states letters)
    (hsource : ∀ r ∈ sys.rules, (Sum.inl r.source : Nat ⊕ Nat) ∈ states)
    (hpop : ∀ r ∈ sys.rules, r.pop ∈ letters) :
    (edgeStore (Saturation.saturate states sys A n).edges).length ≤
      (states.length * (letters.length * 2 ^ states.length)) * ((L + 1) * (L + 2) + 1) :=
  Proofs.Computability.Pds.Store.saturate_edgeStore_length_le states letters sys A L n hcap hnd
    huniv hsource hpop

/-- The table cap `TB` of `query_machine`, from the finite canonical universe. -/
theorem prepared_table_cap (states : List (Nat ⊕ Nat)) (letters : List Nat)
    (sys : System Nat Nat) (A : Automaton (Nat ⊕ Nat) Nat) (L : Nat)
    (h : PreparedTableInvariant states letters sys A L) :
    ∀ n, (edgeStore (Saturation.saturate states sys A n).edges).length ≤
      (states.length * (letters.length * 2 ^ states.length)) * ((L + 1) * (L + 2) + 1) :=
  Proofs.Computability.Pds.Store.prepared_table_cap states letters sys A L h

end Silmaril.Computability.Pds.Store

end
