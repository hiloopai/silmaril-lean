module

public import Silmaril.Computability.Pds.Store.Bounds.Defs
public import Silmaril.Computability.Pds.Encode.Thms
public import Silmaril.Computability.Pds.Saturation.Thms
import Silmaril.Proofs.Computability.Pds.Store

public section

namespace Silmaril.Proofs.Computability.Pds.Store

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Encode
open Silmaril.Computability.Pds.Saturation
open Silmaril.Computability.Pds.Store

/-- A sum of per-element lengths, each at most `L`. -/
theorem sum_map_le_length_mul {α : Type} (T : List α) (L : Nat) {f : α → Nat}
    (h : ∀ a ∈ T, f a ≤ L) : (T.map f).sum ≤ T.length * L := by
  induction T with
  | nil => simp
  | cons a T ih =>
    have ha := h a (List.mem_cons_self ..)
    have hT := ih fun x hx => h x (List.mem_cons_of_mem a hx)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

/-- Every canonical candidate edge has a record of at most `(L + 1) * (L + 2)` tokens: a source
and a letter of at most `L` tokens each, a unary count of at most `L + 1` tokens, and at most `L`
targets of at most `L` tokens each. -/
theorem candidate_record_length_le (states : List (Nat ⊕ Nat)) (letters : List Nat) (L : Nat)
    (hcap : CanonicalSizeCap states letters L)
    {e : Edge (Nat ⊕ Nat) Nat}
    (he : e ∈ Saturation.candidateEdges states letters) :
    (encEdge e).length ≤ (L + 1) * (L + 2) := by
  obtain ⟨hstates, -, hq, hγ⟩ := hcap
  simp only [Saturation.candidateEdges, List.mem_flatMap, List.mem_map,
    List.mem_sublists] at he
  obtain ⟨q, hqmem, γ, hγmem, T, hT, rfl⟩ := he
  have hsum : (T.map fun a => (encState a).length).sum ≤ T.length * L :=
    sum_map_le_length_mul T L fun a ha => hq a (hT.subset ha)
  have hTlen : T.length ≤ L := hT.length_le.trans hstates
  have h1 := hq q hqmem
  have h2 := hγ γ hγmem
  have h3 : T.length * L ≤ L * L := Nat.mul_le_mul_right _ hTlen
  have h4 : (L + 1) * (L + 2) = L * L + 3 * L + 2 := by
    simp only [Nat.add_mul, Nat.mul_add]
    omega
  simp only [encEdge, List.length_append, length_encListWith]
  omega

/-- The serialized table length is bounded by the number of canonical edges times one
record and its separator. -/
theorem edgeStore_length_le_of_subset (states : List (Nat ⊕ Nat)) (letters : List Nat)
    (L : Nat) (hcap : CanonicalSizeCap states letters L)
    {es : List (Edge (Nat ⊕ Nat) Nat)}
    (hnd : es.Nodup)
    (hes : ∀ e ∈ es, e ∈ Saturation.candidateEdges states letters) :
    (edgeStore es).length ≤
      (states.length * (letters.length * 2 ^ states.length)) * ((L + 1) * (L + 2) + 1) := by
  have hcount : es.length ≤ states.length * (letters.length * 2 ^ states.length) :=
    Saturation.length_edges_le (A := ⟨es, []⟩) hnd hes
  have hstore := storeSyms_length_le ((L + 1) * (L + 2)) (es.map encEdge) (by
    intro r hr
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hr
    exact candidate_record_length_le states letters L hcap (hes e he))
  rw [← edgeStore_eq, List.length_map] at hstore
  exact hstore.trans (Nat.mul_le_mul_right _ hcount)

/-- One round stays inside the candidate universe, through the public saturation interface. -/
theorem satStep_subset_universe {states : List (Nat ⊕ Nat)} {letters : List Nat}
    {sys : System Nat Nat} {B : Automaton (Nat ⊕ Nat) Nat}
    (hB : ∀ e ∈ B.edges, e ∈ Saturation.candidateEdges states letters)
    (hsource : ∀ r ∈ sys.rules, (Sum.inl r.source : Nat ⊕ Nat) ∈ states)
    (hpop : ∀ r ∈ sys.rules, r.pop ∈ letters) :
    ∀ e ∈ (Saturation.satStep states sys B).edges,
      e ∈ Saturation.candidateEdges states letters := by
  intro e he
  rcases List.mem_union_iff.1 he with he | he
  · obtain ⟨r, hr, parts, -, rfl⟩ := Saturation.mem_satCandidates_iff.1 he
    exact Saturation.mem_candidateEdges (hsource r hr) (hpop r hr) Saturation.canon_sublist
  · exact hB e he

/-- Every round count stays inside the candidate universe. -/
theorem saturate_subset_universe {states : List (Nat ⊕ Nat)} {letters : List Nat}
    {sys : System Nat Nat} {A : Automaton (Nat ⊕ Nat) Nat}
    (hA : ∀ e ∈ A.edges, e ∈ Saturation.candidateEdges states letters)
    (hsource : ∀ r ∈ sys.rules, (Sum.inl r.source : Nat ⊕ Nat) ∈ states)
    (hpop : ∀ r ∈ sys.rules, r.pop ∈ letters) :
    ∀ n, ∀ e ∈ (Saturation.saturate states sys A n).edges,
      e ∈ Saturation.candidateEdges states letters
  | 0 => hA
  | n + 1 => satStep_subset_universe (saturate_subset_universe hA hsource hpop n) hsource hpop

/-- The canonical universe bounds every table reached by saturation, including the table
length that must be carried into a round or the word-and-acceptance phase. -/
theorem saturate_edgeStore_length_le (states : List (Nat ⊕ Nat)) (letters : List Nat)
    (sys : System Nat Nat) (A : Automaton (Nat ⊕ Nat) Nat) (L n : Nat)
    (hcap : CanonicalSizeCap states letters L)
    (hnd : A.edges.Nodup)
    (huniv : ∀ e ∈ A.edges, e ∈ Saturation.candidateEdges states letters)
    (hsource : ∀ r ∈ sys.rules, (Sum.inl r.source : Nat ⊕ Nat) ∈ states)
    (hpop : ∀ r ∈ sys.rules, r.pop ∈ letters) :
    (edgeStore (Saturation.saturate states sys A n).edges).length ≤
      (states.length * (letters.length * 2 ^ states.length)) * ((L + 1) * (L + 2) + 1) :=
  edgeStore_length_le_of_subset states letters L hcap (Saturation.saturate_nodup hnd n)
    (saturate_subset_universe huniv hsource hpop n)

/-- The table cap required by `query_machine` follows from the finite canonical universe, for
every round count. -/
theorem prepared_table_cap (states : List (Nat ⊕ Nat)) (letters : List Nat)
    (sys : System Nat Nat) (A : Automaton (Nat ⊕ Nat) Nat) (L : Nat)
    (h : PreparedTableInvariant states letters sys A L) :
    ∀ n, (edgeStore (Saturation.saturate states sys A n).edges).length ≤
      (states.length * (letters.length * 2 ^ states.length)) * ((L + 1) * (L + 2) + 1) :=
  fun n => saturate_edgeStore_length_le states letters sys A L n h.1 h.2.1 h.2.2.1 h.2.2.2.1
    h.2.2.2.2

end Silmaril.Proofs.Computability.Pds.Store

end
