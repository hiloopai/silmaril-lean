module

public import Silmaril.Computability.Pds.Store.Uniform.Defs
public import Silmaril.Computability.Pds.Saturation.Thms
import Silmaril.Proofs.Computability.Pds.Store.Query
import Silmaril.Proofs.Computability.Pds.Store.Iter
import Silmaril.Proofs.Computability.Pds.Store.Bounds
import Mathlib.Tactic.GCongr

public section

namespace Silmaril.Proofs.Computability.Pds.Store

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Encode
open Silmaril.Computability.Pds.Saturation
open Silmaril.Computability.Pds.Machine
open Silmaril.Computability.Pds.Stage
open Silmaril.Computability.Pds.Store
open Turing

/-! ## Sized interfaces

`roundRuns_of_satRound` and `ruleRuns_of_fits` take their candidate-size premises for **every**
list with the right members. A list with duplicates has the same members and any length, so those
premises cannot be discharged by a finite charge. The variants below read the sizes off the
machine's own candidates instead: one rule's serializer writes at most `2 ^ |states|` records,
and the driver's store is at most one rule's store per rule. -/

theorem length_le_edgeStore (es : List (Edge (Nat ⊕ Nat) Nat)) :
    es.length ≤ (edgeStore es).length := by
  induction es with
  | nil => simp
  | cons e es ih =>
    rw [edgeStore_eq] at ih ⊢
    rw [List.map_cons, storeSyms_cons, List.length_append, recSyms_length, List.length_cons]
    omega

/-- A flattened list whose pieces are each at most `c` long. -/
theorem length_flatMap_le {α β : Type} (l : List α) (f : α → List β) (c : Nat)
    (h : ∀ a ∈ l, (f a).length ≤ c) : (l.flatMap f).length ≤ l.length * c := by
  rw [List.length_flatMap]
  exact sum_map_le_length_mul l c h

/-- A store whose records are each at most `W` tokens and whose count is at most `N`. -/
theorem storeSyms_le {rs : List (List Tok)} {W N : Nat} (hW : ∀ r ∈ rs, r.length ≤ W)
    (hN : rs.length ≤ N) : (storeSyms rs).length ≤ N * (W + 1) :=
  (storeSyms_length_le W rs hW).trans (Nat.mul_le_mul_right _ hN)

/-- **One rule's run, sized by the machine.** As `ruleRuns_of_fits`, but the candidate store's
charge is `2 ^ |states|` records of at most `W0` tokens each — the serializer's own output bound —
rather than a premise over every member-equal list. -/
theorem ruleRuns_of_fits_sized (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat)
    (NT ST SS KQ WG STL ME SLM SQ K LT SP SW LEN LOC LS W0 RB : Nat) (r : Rule Nat Nat)
    (hW : ∀ rec ∈ A.edges.map encEdge, rec.length ≤ WG)
    (hKQ : ∀ p ∈ states, (encState p).length ≤ KQ)
    (hSPcap : states.length * (2 ^ states.length * (states.length + 1) + 1) ≤ SP)
    (hnd : states.Nodup) (hLOCKQ : LOC ≤ KQ)
    (hfit : ruleFits states A NT ST SS KQ WG STL ME SLM SQ K LT SW LEN LOC LS r)
    (hcW : ∀ T, (encEdge ⟨Sum.inl r.source, r.pop, Saturation.canon states T⟩).length ≤ W0)
    (hRB : r.targets.length * targetIterBound states.length NT ST (stateStore states).length SS
              KQ WG (A.edges.map encEdge).length (edgeStore A.edges).length STL ME LT SLM SQ SP
              (2 ^ states.length) K SW LEN
              (((encNat r.source ++ encNat r.pop).map WSym.tok).length
                + (r.targets.length + 1) + LOC)
              (((encNat r.source ++ encNat r.pop).map WSym.tok).length
                + (r.targets.length + 1))
              LOC LS (2 ^ states.length * (states.length + 1))
          + targetLoopDigBound (stateStore states).length (edgeStore A.edges).length
              (((encNat r.source ++ encNat r.pop).map WSym.tok).length
                + (r.targets.length + 1))
          + (1 + candBound (stateStore states).length (edgeStore A.edges).length states.length
              (candPrefix r.source r.pop).length (2 ^ states.length * (W0 + 1))
              (2 ^ states.length)) ≤ RB) :
    ruleRuns states A RB (2 ^ states.length * (W0 + 1)) r := by
  intro trailer w hne htr
  obtain ⟨j, w', cands, hj, hrun, hmem, hlen, hcan⟩ :=
    ruleCandidates_machine states A NT ST SS KQ WG STL ME SLM SQ K LT SP SW LEN LOC LS r
      trailer w hne htr hW hKQ hSPcap hnd hLOCKQ hfit
  have hsz : (edgeStore cands).length ≤ 2 ^ states.length * (W0 + 1) := by
    rw [edgeStore_eq]
    refine storeSyms_le ?_ (by rw [List.length_map]; exact hlen)
    intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    obtain ⟨hs, hl, T, hT⟩ := hcan e he
    obtain ⟨src, l, tg⟩ := e
    simp only at hs hl hT
    subst hs hl hT
    exact hcW T
  refine ⟨j, w', cands, ?_, hrun, hmem, hsz, hcan⟩
  rw [targetLoopBound, Nat.add_sub_cancel] at hj
  have hmono : candBound (stateStore states).length (edgeStore A.edges).length states.length
        (candPrefix r.source r.pop).length (edgeStore cands).length (2 ^ states.length)
      ≤ candBound (stateStore states).length (edgeStore A.edges).length states.length
        (candPrefix r.source r.pop).length (2 ^ states.length * (W0 + 1)) (2 ^ states.length) := by
    simp only [candBound, candFinishBound]
    omega
  omega

/-- **One whole round, with the driver's store sized.** `satRound_machine` with one more
conclusion: the candidate list the union consumes is at most `|rules| * SC` long. -/
theorem satRound_machine_sized (states : List (Nat ⊕ Nat)) (A : Automaton (Nat ⊕ Nat) Nat)
    (sys : System Nat Nat) (RB SC HD W : Nat) (trailer : List WSym) (w : WSt)
    (hrule : ∀ r ∈ sys.rules, ruleRuns states A RB SC r)
    (hHD : ∀ r ∈ sys.rules, ((encNat r.source ++ encNat r.pop).map WSym.tok).length ≤ HD)
    (hes : ∀ x ∈ A.edges, (encEdge x).length ≤ W)
    (hcs : ∀ r ∈ sys.rules, ∀ T ∈ Obligation.ruleSets states A r,
      (encEdge ⟨Sum.inl r.source, r.pop, T⟩).length ≤ W)
    (hstates : ∀ e ∈ A.edges, ∀ q ∈ e.targets, q ∈ states)
    (hroots : ∀ r ∈ sys.rules, ∀ tg ∈ r.targets,
      (Sum.inl tg.location : Nat ⊕ Nat) ∈ states) :
    ∃ (j : Nat) (w' : WSt) (cands : List (Edge (Nat ⊕ Nat) Nat)),
      j ≤ satRoundBound (stateStore states).length (edgeStore A.edges).length
            ((sys.rules.flatMap encRule).map WSym.tok).length sys.rules.length SC HD
            (sys.rules.length * SC) RB sys.rules.length
            ((encListWith encRule sys.rules).map WSym.tok).length W A.edges.length
            cands.length ∧
      RunsTo wProgram j
        (wcfg .dv0 w (wska [] [] [] []
          (stateStore states ++ WSym.ssep :: (edgeStore A.edges ++ WSym.ssep
            :: ((encListWith encRule sys.rules).map WSym.tok
              ++ (WSym.ssep :: WSym.xmark :: trailer)))) [] [] [] [] []))
        (wcfg .over w' (wsk [] [] (edgeStore (insertAll cands A.edges)) []
          (WSym.imark :: (stateStore states ++ WSym.ssep
            :: ((encListWith encRule sys.rules).map WSym.tok
              ++ WSym.ssep :: WSym.xmark :: trailer))) [])) ∧
      (∀ e, e ∈ cands ↔ e ∈ Saturation.satCandidates states sys A) ∧
      cands.length ≤ sys.rules.length * SC := by
  obtain ⟨j1, w1, cands, hj1, h1, hmem, -, hsz⟩ :=
    ruleList_prefix states A sys RB SC HD WSym.xmark trailer w hrule hHD
  have hmemsat : ∀ e, e ∈ cands ↔ e ∈ Saturation.satCandidates states sys A :=
    fun e => by rw [hmem, mem_satCandidates_iff states sys A hstates hroots]
  obtain ⟨j2, w2, hj2, h2⟩ := roundTransfer_run states A (edgeStore cands)
    ((encListWith encRule sys.rules).map WSym.tok) trailer w1
    (map_tok_ne_mark _ WSym.ssep (by intro t hc; exact absurd hc (by simp)))
  obtain ⟨j3, w3, hj3, h3⟩ := union_edges_tail W cands A.edges
    (WSym.imark :: (stateStore states ++ WSym.ssep
      :: ((encListWith encRule sys.rules).map WSym.tok
        ++ WSym.ssep :: WSym.xmark :: trailer))) w2 hes
    (by
      intro x hx
      obtain ⟨r, hr, T, hT, hxe⟩ := hmem x |>.1 hx
      rw [hxe]
      exact hcs r hr T hT)
  refine ⟨j1 + (j2 + j3), w3, cands, ?_, ?_, hmemsat,
    (length_le_edgeStore cands).trans hsz⟩
  · have hmono : roundTransferBound (stateStore states).length (edgeStore A.edges).length
          (edgeStore cands).length ((encListWith encRule sys.rules).map WSym.tok).length
        ≤ roundTransferBound (stateStore states).length (edgeStore A.edges).length
            (sys.rules.length * SC) ((encListWith encRule sys.rules).map WSym.tok).length := by
      simp only [roundTransferBound]
      omega
    simp only [satRoundBound]
    omega
  · refine RunsTo.trans h1 (RunsTo.trans h2 ?_)
    simpa only [wsk] using h3

/-- **One round's run, sized by the machine.** As `roundRuns_of_satRound`, with the round charged
at `|rules| * SC` candidates — the driver's own output bound — and the table bound asked only of
duplicate-free lists inside the round's edge set. -/
theorem roundRuns_sized (states : List (Nat ⊕ Nat)) (sys : System Nat Nat)
    (B : Automaton (Nat ⊕ Nat) Nat) (RB SC HD W RD TB : Nat) (trailer : List WSym)
    (hrule : ∀ r ∈ sys.rules, ruleRuns states B RB SC r)
    (hHD : ∀ r ∈ sys.rules, ((encNat r.source ++ encNat r.pop).map WSym.tok).length ≤ HD)
    (hesW : ∀ x ∈ B.edges, (encEdge x).length ≤ W)
    (hcs : ∀ r ∈ sys.rules, ∀ T ∈ Obligation.ruleSets states B r,
      (encEdge ⟨Sum.inl r.source, r.pop, T⟩).length ≤ W)
    (hstates : ∀ e ∈ B.edges, ∀ q ∈ e.targets, q ∈ states)
    (hroots : ∀ r ∈ sys.rules, ∀ tg ∈ r.targets,
      (Sum.inl tg.location : Nat ⊕ Nat) ∈ states)
    (hnd : B.edges.Nodup)
    (hRD : satRoundBound (stateStore states).length (edgeStore B.edges).length
          ((sys.rules.flatMap encRule).map WSym.tok).length sys.rules.length SC HD
          (sys.rules.length * SC) RB sys.rules.length
          ((encListWith encRule sys.rules).map WSym.tok).length W B.edges.length
          (sys.rules.length * SC) ≤ RD)
    (hTB : ∀ es : List (Edge (Nat ⊕ Nat) Nat), es.Nodup →
      (∀ x ∈ es, x ∈ (Saturation.satStep states sys B).edges) → (edgeStore es).length ≤ TB) :
    roundRuns states sys RD TB trailer B := by
  intro fuel w
  obtain ⟨j, w', cands, hj, hrun, hmemc, hlen⟩ :=
    satRound_machine_sized states B sys RB SC HD W (fuel ++ WSym.ssep :: trailer) w hrule hHD
      hesW hcs hstates hroots
  have hmem : ∀ x, x ∈ insertAll cands B.edges ↔ x ∈ (Saturation.satStep states sys B).edges :=
    driver_insertAll_satStep states sys B cands hmemc
  have hndes : (insertAll cands B.edges).Nodup := insertAll_nodup _ hnd
  have hmono : satRoundBound (stateStore states).length (edgeStore B.edges).length
          ((sys.rules.flatMap encRule).map WSym.tok).length sys.rules.length SC HD
          (sys.rules.length * SC) RB sys.rules.length
          ((encListWith encRule sys.rules).map WSym.tok).length W B.edges.length cands.length
      ≤ satRoundBound (stateStore states).length (edgeStore B.edges).length
          ((sys.rules.flatMap encRule).map WSym.tok).length sys.rules.length SC HD
          (sys.rules.length * SC) RB sys.rules.length
          ((encListWith encRule sys.rules).map WSym.tok).length W B.edges.length
          (sys.rules.length * SC) := by
    simp only [satRoundBound, unionBound, stepBound, insertBound, findBound]
    gcongr
  refine ⟨j, w', insertAll cands B.edges, hj.trans (hmono.trans hRD), ?_, hmem, hndes,
    hTB _ hndes fun x hx => (hmem x).1 hx⟩
  rw [iterEntry, iterFrame, wsk]
  exact hrun

/-! ## Caps on a reachable table -/

/-- A canonical obligation set over duplicate-free declarations is its own canonical form. -/
theorem canon_eq_of_sublist {states T : List (Nat ⊕ Nat)} (hnd : states.Nodup)
    (hT : T.Sublist states) : Saturation.canon states T = T := by
  induction hT with
  | slnil => rfl
  | @cons l₁ l₂ a h ih =>
    have hnd' := List.nodup_cons.1 hnd
    have ha : a ∉ l₁ := fun h' => hnd'.1 (h.subset h')
    rw [Saturation.canon, List.filter_cons]
    split
    · next hc => exact absurd (by simpa using hc) ha
    · exact ih hnd'.2
  | @cons_cons l₁ l₂ a h ih =>
    have hnd' := List.nodup_cons.1 hnd
    rw [Saturation.canon, List.filter_cons]
    split
    · rw [Saturation.canon] at ih
      refine congrArg (a :: ·) ((List.filter_congr ?_).trans (ih hnd'.2))
      intro x hx
      have hxa : x ≠ a := fun hc => hnd'.1 (hc ▸ hx)
      simp [hxa]
    · next hc => exact absurd (by simp) hc

/-- The edge count of a reachable table. -/
theorem reachable_length_le {states : List (Nat ⊕ Nat)} {letters : List Nat} {L : Nat}
    {B : Automaton (Nat ⊕ Nat) Nat} (hsL : states.length ≤ L) (hlL : letters.length ≤ L)
    (hnd : B.edges.Nodup) (hu : ∀ e ∈ B.edges, e ∈ Saturation.candidateEdges states letters) :
    B.edges.length ≤ edgeCapU L := by
  have h := Saturation.length_edges_le hnd hu
  have h2 : 2 ^ states.length ≤ 2 ^ L := Nat.pow_le_pow_right (by omega) hsL
  refine h.trans ?_
  simp only [edgeCapU]
  exact Nat.mul_le_mul hsL (Nat.mul_le_mul hlL h2)

/-- The targets of a candidate edge are a sublist of the declarations. -/
theorem targets_sublist_of_candidate {states : List (Nat ⊕ Nat)} {letters : List Nat}
    {e : Edge (Nat ⊕ Nat) Nat} (he : e ∈ Saturation.candidateEdges states letters) :
    e.targets.Sublist states := by
  simp only [Saturation.candidateEdges, List.mem_flatMap, List.mem_map,
    List.mem_sublists] at he
  obtain ⟨q, -, γ, -, T, hT, rfl⟩ := he
  exact hT

/-- The size facts the caps below are derived from. -/
structure TableFacts (states : List (Nat ⊕ Nat)) (letters : List Nat)
    (B : Automaton (Nat ⊕ Nat) Nat) (L : Nat) : Prop where
  states_len : states.length ≤ L
  letters_len : letters.length ≤ L
  state : ∀ q ∈ states, (encState q).length ≤ L
  letter : ∀ γ ∈ letters, (encNat γ).length ≤ L
  nodup : states.Nodup
  edges_nodup : B.edges.Nodup
  univ : ∀ e ∈ B.edges, e ∈ Saturation.candidateEdges states letters

theorem TableFacts.cap {states : List (Nat ⊕ Nat)} {letters : List Nat}
    {B : Automaton (Nat ⊕ Nat) Nat} {L : Nat} (h : TableFacts states letters B L) :
    CanonicalSizeCap states letters L :=
  ⟨h.states_len, h.letters_len, h.state, h.letter⟩

theorem TableFacts.record {states : List (Nat ⊕ Nat)} {letters : List Nat}
    {B : Automaton (Nat ⊕ Nat) Nat} {L : Nat} (h : TableFacts states letters B L) :
    ∀ x ∈ B.edges, (encEdge x).length ≤ recCapU L :=
  fun x hx => candidate_record_length_le states letters L h.cap (h.univ x hx)

theorem TableFacts.count {states : List (Nat ⊕ Nat)} {letters : List Nat}
    {B : Automaton (Nat ⊕ Nat) Nat} {L : Nat} (h : TableFacts states letters B L) :
    B.edges.length ≤ edgeCapU L :=
  reachable_length_le h.states_len h.letters_len h.edges_nodup h.univ

theorem TableFacts.table {states : List (Nat ⊕ Nat)} {letters : List Nat}
    {B : Automaton (Nat ⊕ Nat) Nat} {L : Nat} (h : TableFacts states letters B L) :
    (edgeStore B.edges).length ≤ tableCapU L := by
  rw [edgeStore_eq]
  refine storeSyms_le ?_ (by rw [List.length_map]; exact h.count)
  intro x hx
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
  exact h.record e he

theorem TableFacts.targets {states : List (Nat ⊕ Nat)} {letters : List Nat}
    {B : Automaton (Nat ⊕ Nat) Nat} {L : Nat} (h : TableFacts states letters B L)
    {e : Edge (Nat ⊕ Nat) Nat} (he : e ∈ B.edges) : e.targets.Sublist states :=
  targets_sublist_of_candidate (h.univ e he)

theorem mem_of_edgesFrom {B : Automaton (Nat ⊕ Nat) Nat} {q : Nat ⊕ Nat} {γ : Nat}
    {e : Edge (Nat ⊕ Nat) Nat} (he : e ∈ Obligation.edgesFrom B q γ) : e ∈ B.edges := by
  simp only [Obligation.edgesFrom] at he
  exact (List.mem_filter.1 he).1

theorem length_edgesFrom_le (B : Automaton (Nat ⊕ Nat) Nat) (q : Nat ⊕ Nat) (γ : Nat) :
    (Obligation.edgesFrom B q γ).length ≤ B.edges.length := by
  simp only [Obligation.edgesFrom]
  exact List.length_filter_le _ _

/-- **Every per-letter cap the layer machinery is charged against**, for a reachable table and a
letter of at most `L` tokens. -/
theorem letter_caps {states : List (Nat ⊕ Nat)} {letters : List Nat}
    {B : Automaton (Nat ⊕ Nat) Nat} {L : Nat} (h : TableFacts states letters B L)
    (γ : Nat) (hγ : (encNat γ).length ≤ L) :
    (encNat γ).length ≤ L
      ∧ (∀ q ∈ states, (edgeHead q γ).length ≤ recCapU L ∧ (encState q).length ≤ L
          ∧ (storeSyms (genRecs (edgeHead q γ) [] (B.edges.map encEdge)).reverse).length
              ≤ tableCapU L
          ∧ (Obligation.edgesFrom B q γ).length ≤ edgeCapU L
          ∧ (storeSyms ((edgeMasks states B q γ).map maskToks)).length ≤ maskStoreCapU L
          ∧ (∀ e ∈ Obligation.edgesFrom B q γ, e.targets.length ≤ L
              ∧ (encListWith encState e.targets).length ≤ L + 1 + L * L
              ∧ (stateStore e.targets).length ≤ L * (L + 1)))
      ∧ (maskSeqSyms (states.map fun q => edgeMasks states B q γ)).length ≤ maskSeqCapU L
      ∧ (∀ q ∈ states, ∀ e ∈ Obligation.edgesFrom B q γ,
          e.targets = Saturation.canon states e.targets)
      ∧ (∀ q ∈ states, (Obligation.edgesFrom B q γ).length ≤ edgeCapU L) := by
  have hfrom : ∀ q, (Obligation.edgesFrom B q γ).length ≤ edgeCapU L :=
    fun q => (length_edgesFrom_le B q γ).trans h.count
  have hmask : ∀ q, (storeSyms ((edgeMasks states B q γ).map maskToks)).length
      ≤ maskStoreCapU L := by
    intro q
    refine storeSyms_le (W := L) ?_ (by simp only [List.length_map, edgeMasks]; exact hfrom q)
    intro x hx
    simp only [edgeMasks, List.map_map, List.mem_map] at hx
    obtain ⟨e, -, rfl⟩ := hx
    simp only [Function.comp, maskToks, maskFor, List.length_map]
    exact h.states_len
  have hL : L ≤ recCapU L := by
    simp only [recCapU, Nat.add_mul, Nat.mul_add]
    omega
  refine ⟨hγ, ?_, ?_, ?_, fun q => fun _ => hfrom q⟩
  · intro q hq
    have hqL := h.state q hq
    refine ⟨?_, hqL, ?_, hfrom q, hmask q, ?_⟩
    · simp only [edgeHead, List.length_append]
      simp only [recCapU, Nat.add_mul, Nat.mul_add]
      omega
    · refine storeSyms_le (W := recCapU L) ?_ ?_
      · intro x hx
        rw [List.mem_reverse] at hx
        simp only [genRecs, List.mem_map, List.mem_filter] at hx
        obtain ⟨r, ⟨⟨e, he, rfl⟩, -⟩, rfl⟩ := hx
        simp only [List.nil_append, List.length_drop]
        exact (Nat.sub_le _ _).trans (h.record e he)
      · simp only [List.length_reverse, genRecs, List.length_map]
        refine (List.length_filter_le _ _).trans ?_
        rw [List.length_map]
        exact h.count
    · intro e he
      have hsub := h.targets (mem_of_edgesFrom he)
      have hlen : e.targets.length ≤ L := hsub.length_le.trans h.states_len
      have hsum : (e.targets.map fun a => (encState a).length).sum ≤ e.targets.length * L :=
        sum_map_le_length_mul _ L fun a ha => h.state a (hsub.subset ha)
      have h3 : e.targets.length * L ≤ L * L := Nat.mul_le_mul_right _ hlen
      refine ⟨hlen, ?_, ?_⟩
      · rw [length_encListWith]
        omega
      · simp only [stateStore]
        refine storeSyms_le (W := L) ?_ (by rw [List.length_map]; exact hlen)
        intro x hx
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
        exact h.state a (hsub.subset ha)
  · simp only [maskSeqSyms, maskSeqCapU]
    refine (length_flatMap_le _ _ (maskStoreCapU L + 2) ?_).trans ?_
    · intro ms hms
      obtain ⟨q, -, rfl⟩ := List.mem_map.1 hms
      rw [List.length_append]
      have := hmask q
      simp only [List.length_cons, List.length_nil]
      omega
    · rw [List.length_map]
      exact Nat.mul_le_mul_right _ h.states_len
  · intro q _ e he
    exact (canon_eq_of_sublist h.nodup (h.targets (mem_of_edgesFrom he))).symm

/-! ## One rule, one round, the word run -/

/-- Unfold every phase bound of the store machine to its arithmetic, so that `gcongr` can
compare two instances argument by argument. -/
macro "unfold_bounds" : tactic => `(tactic| simp only [recCost, findBound, insertBound, stepBound, unionBound, genBound, genMoveBound, roundBound, pairCost, innerCost, joinBound, joinStepBound, foldStepBound, joinAllBound, gatherBound, gatherJoinBound, entryStepBound, entryBound, splitBound, bitBound, maskBound, tailMaskBound, slotStepBound, slotBound, seqStepBound, seqFinishBound, seqHaltBound, seqHandoffBound, seqBound, layerStepBound, layerBound, letterBound, targetJoinBound, targetRouteBound, targetJoinAccBound, ruleSliceBound, wordPrepBound, baseStepBound, baseBound, wordStepBound, wordFinishBound, wordPreBound, wordBound, ruleSliceAccBound, targetLoopStepBound, targetLoopHaltBound, targetLoopDigBound, targetIterBound, targetLoopBound, candSetupBound, candStepBound, candFinishBound, candBound, ruleListStepBound, ruleListSetupBound, ruleListDigBound, ruleListHaltBound, ruleListFinishBound, ruleListLoopBound, ruleListBound, roundTransferBound, satRoundBound, iterDigBound, iterStepBound, iterStopBound, satIterBound, fuelDigBound, fuelDoubleBound, fuelMulBound, fuelFrameBound, fuelGenBound, coupleSelBound, acceptStepBound, acceptBound, coupleMoveBound, coupleBound, satRoundsBound, queryMoveBound, queryBound, genStep])

/-- Compare two unfolded bound instances: the phase bounds are sums and products, so they are
monotone in every argument. -/
macro "bound_mono" : tactic =>
  `(tactic| (unfold_bounds; gcongr <;> first | assumption | omega | exact pow_le_pow_two (by assumption)))



theorem pow_le_pow_two {n L : Nat} (h : n ≤ L) : 2 ^ n ≤ 2 ^ L :=
  Nat.pow_le_pow_right (by omega) h

theorem ruleFits_uniform {states : List (Nat ⊕ Nat)} {letters : List Nat}
    {sys : System Nat Nat} {A B : Automaton (Nat ⊕ Nat) Nat} {q0 : Nat ⊕ Nat} {word : List Nat}
    {L : Nat} (C : PreparedCaps states letters sys A q0 word L)
    (V : PreparedValid states letters sys A q0) (h : TableFacts states letters B L)
    {r : Rule Nat Nat} (hr : r ∈ sys.rules) :
    ruleFits states B L (L + 1 + L * L) (L * (L + 1)) L (recCapU L) (tableCapU L) (edgeCapU L)
      (maskStoreCapU L) (maskSeqCapU L) (edgeCapU L) L (L * (L + 1)) L L (L * L) r := by
  intro tg htg
  have hpush := C.push_len r hr tg htg
  have hpl := C.push_letter r hr tg htg
  refine ⟨V.roots r hr tg htg, C.location r hr tg htg, hpush, ?_, ?_,
    fun γ hγ => letter_caps h γ (hpl γ hγ)⟩
  · rw [List.length_map]
    refine (length_flatMap_le _ _ L hpl).trans ?_
    exact Nat.mul_le_mul_right _ hpush
  · simp only [letterStore]
    refine storeSyms_le (W := L) ?_ (by simpa using hpush)
    intro x hx
    obtain ⟨γ, hγ, rfl⟩ := List.mem_map.1 hx
    exact hpl γ (List.mem_reverse.1 hγ)

/-- The source and popped letter of a declared rule, as the driver reads them. -/
theorem head_len {states : List (Nat ⊕ Nat)} {letters : List Nat}
    {sys : System Nat Nat} {A : Automaton (Nat ⊕ Nat) Nat} {q0 : Nat ⊕ Nat} {word : List Nat}
    {L : Nat} (C : PreparedCaps states letters sys A q0 word L)
    {r : Rule Nat Nat} (hr : r ∈ sys.rules) :
    ((encNat r.source ++ encNat r.pop).map WSym.tok).length ≤ 2 * L := by
  have := C.source r hr
  have := C.pop r hr
  simp only [List.length_map, List.length_append]
  omega

/-- A candidate record of a declared rule. -/
theorem cand_rec_len {states : List (Nat ⊕ Nat)} {letters : List Nat}
    {sys : System Nat Nat} {A : Automaton (Nat ⊕ Nat) Nat} {q0 : Nat ⊕ Nat} {word : List Nat}
    {L : Nat} (C : PreparedCaps states letters sys A q0 word L)
    (V : PreparedValid states letters sys A q0) {r : Rule Nat Nat} (hr : r ∈ sys.rules)
    (T : List (Nat ⊕ Nat)) :
    (encEdge ⟨Sum.inl r.source, r.pop, Saturation.canon states T⟩).length ≤ recCapU L :=
  candidate_record_length_le states letters L
    ⟨C.states_len, C.letters_len, C.state, C.letter⟩
    (Saturation.mem_candidateEdges (V.source_mem r hr) (V.pop_mem r hr) Saturation.canon_sublist)

/-- **One rule's charge, uniformly**: every declared rule runs against every reachable table
within `ruleCostU L` transitions, writing at most `2 ^ |states|` records. -/
theorem ruleRuns_uniform {states : List (Nat ⊕ Nat)} {letters : List Nat}
    {sys : System Nat Nat} {A B : Automaton (Nat ⊕ Nat) Nat} {q0 : Nat ⊕ Nat} {word : List Nat}
    {L : Nat} (C : PreparedCaps states letters sys A q0 word L)
    (V : PreparedValid states letters sys A q0) (h : TableFacts states letters B L)
    {r : Rule Nat Nat} (hr : r ∈ sys.rules) :
    ruleRuns states B (ruleCostU L) (2 ^ states.length * (recCapU L + 1)) r := by
  have hsL := C.states_len
  have hSM := C.stateStore_len
  have hNE : (B.edges.map encEdge).length ≤ edgeCapU L := by
    rw [List.length_map]
    exact h.count
  have hSL := h.table
  have hHD := head_len C hr
  have htg := C.targets_len r hr
  have hPF : (candPrefix r.source r.pop).length ≤ 2 * L := by
    have h1 := C.state _ (V.source_mem r hr)
    have h2 := C.pop r hr
    simp only [candPrefix, List.length_map, List.length_append]
    omega
  refine ruleRuns_of_fits_sized states B L (L + 1 + L * L) (L * (L + 1)) L (recCapU L)
    (tableCapU L) (edgeCapU L) (maskStoreCapU L) (maskSeqCapU L) (edgeCapU L) L
    (layerCapU L) (L * (L + 1)) L L (L * L) (recCapU L) (ruleCostU L) r
    (fun x hx => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
      exact h.record e he)
    C.state ?_ V.nodup (Nat.le_refl _) (ruleFits_uniform C V h hr)
    (cand_rec_len C V hr) ?_
  · simp only [layerCapU]
    gcongr
    omega
  · simp only [ruleCostU, ruleStoreCapU]
    bound_mono

/-- The rules' records, without the count, as the driver's entry reads them. -/
theorem rules_len {states : List (Nat ⊕ Nat)} {letters : List Nat}
    {sys : System Nat Nat} {A : Automaton (Nat ⊕ Nat) Nat} {q0 : Nat ⊕ Nat} {word : List Nat}
    {L : Nat} (C : PreparedCaps states letters sys A q0 word L) :
    ((sys.rules.flatMap encRule).map WSym.tok).length ≤ L := by
  have h := C.ruleList_len
  simp only [encListWith, List.map_append, List.length_append, List.length_map] at h ⊢
  omega

/-- A duplicate-free list inside one round's edge set fits the table cap. -/
theorem round_table_le {states : List (Nat ⊕ Nat)} {letters : List Nat}
    {sys : System Nat Nat} {A B : Automaton (Nat ⊕ Nat) Nat} {q0 : Nat ⊕ Nat} {word : List Nat}
    {L : Nat} (C : PreparedCaps states letters sys A q0 word L)
    (V : PreparedValid states letters sys A q0) (h : TableFacts states letters B L)
    (es : List (Edge (Nat ⊕ Nat) Nat)) (hnd : es.Nodup)
    (hes : ∀ x ∈ es, x ∈ (Saturation.satStep states sys B).edges) :
    (edgeStore es).length ≤ tableCapU L := by
  have hsub : ∀ x ∈ es, x ∈ Saturation.candidateEdges states letters := fun x hx =>
    satStep_subset_universe h.univ V.source_mem V.pop_mem x (hes x hx)
  refine (edgeStore_length_le_of_subset states letters L h.cap hnd hsub).trans ?_
  simp only [tableCapU, edgeCapU, recCapU]
  have := pow_le_pow_two C.states_len
  gcongr
  · exact C.states_len
  · exact C.letters_len

/-- **One round's charge, uniformly**: every reachable table runs one whole round within
`roundCostU L` transitions and leaves a table within `tableCapU L` symbols. -/
theorem roundRuns_uniform {states : List (Nat ⊕ Nat)} {letters : List Nat}
    {sys : System Nat Nat} {A B : Automaton (Nat ⊕ Nat) Nat} {q0 : Nat ⊕ Nat} {word : List Nat}
    {L : Nat} (C : PreparedCaps states letters sys A q0 word L)
    (V : PreparedValid states letters sys A q0) (h : TableFacts states letters B L)
    (trailer : List WSym) :
    roundRuns states sys (roundCostU L) (tableCapU L) trailer B := by
  have hstates : ∀ e ∈ B.edges, ∀ q ∈ e.targets, q ∈ states :=
    fun e he q hq => (h.targets he).subset hq
  have hsL := C.states_len
  have hSM := C.stateStore_len
  have hSL := h.table
  have hRS := rules_len C
  have hCT := C.rules_len
  have hCP := C.ruleList_len
  have hNE := h.count
  refine roundRuns_sized states sys B (ruleCostU L) (2 ^ states.length * (recCapU L + 1))
    (2 * L) (recCapU L) (roundCostU L) (tableCapU L) trailer
    (fun r hr => ruleRuns_uniform C V h hr) (fun r hr => head_len C hr) h.record ?_ hstates
    V.roots h.edges_nodup ?_ (round_table_le C V h)
  · intro r hr T hT
    have hmem := (mem_satCandidates_iff states sys B hstates V.roots
      ⟨Sum.inl r.source, r.pop, T⟩).1 ⟨r, hr, T, hT, rfl⟩
    exact candidate_record_length_le states letters L h.cap
      (satStep_subset_universe h.univ V.source_mem V.pop_mem _ (List.mem_union_left hmem _))
  · simp only [roundCostU, ruleStoreCapU]
    bound_mono

/-- **The word run's charge, uniformly**: against every reachable table with the query's own
final states, the word-and-acceptance run finishes within `wordCostU L` transitions. -/
theorem wordAccepts_uniform {states : List (Nat ⊕ Nat)} {letters : List Nat}
    {sys : System Nat Nat} {A B : Automaton (Nat ⊕ Nat) Nat} {q0 : Nat ⊕ Nat} {word : List Nat}
    {L : Nat} (C : PreparedCaps states letters sys A q0 word L)
    (V : PreparedValid states letters sys A q0) (h : TableFacts states letters B L)
    (hfin : B.final = A.final) (trailer : List WSym) :
    wordAccepts states q0 word trailer (wordCostU L) B := by
  have hstates : ∀ e ∈ B.edges, ∀ q ∈ e.targets, q ∈ states :=
    fun e he q hq => (h.targets he).subset hq
  have hsL := C.states_len
  have hSM := C.stateStore_len
  have hSL := h.table
  have hNE : (B.edges.map encEdge).length ≤ edgeCapU L := by
    rw [List.length_map]
    exact h.count
  have hWL := C.word_len
  have hTG := C.tag_len
  have hFN : (stateStore B.final).length ≤ L := hfin ▸ C.finalStore_len
  have hFL : B.final.length ≤ L := hfin ▸ C.final_len
  have hSW : (letterStore word.reverse).length ≤ L * (L + 1) := by
    simp only [letterStore]
    refine storeSyms_le (W := L) ?_ (by simpa using hWL)
    intro x hx
    obtain ⟨γ, hγ, rfl⟩ := List.mem_map.1 hx
    exact C.word_letter γ (List.mem_reverse.1 hγ)
  refine wordAccepts_of_caps states B q0 L (L + 1 + L * L) (L * (L + 1)) L (recCapU L)
    (tableCapU L) (edgeCapU L) (maskStoreCapU L) (maskSeqCapU L) (edgeCapU L) L (layerCapU L)
    (L * (L + 1)) (wordCostU L) word trailer V.nodup V.q0_mem hstates
    (fun x hx => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
      exact h.record e he)
    C.state ?_ hSW C.word_letter (fun γ hγ => letter_caps h γ (C.word_letter γ hγ)) ?_
  · simp only [layerCapU]
    gcongr
    omega
  · simp only [wordCostU]
    bound_mono

/-! ## The whole prepared query -/

theorem tableFacts_initial {states : List (Nat ⊕ Nat)} {letters : List Nat}
    {sys : System Nat Nat} {A : Automaton (Nat ⊕ Nat) Nat} {q0 : Nat ⊕ Nat} {word : List Nat}
    {L : Nat} (C : PreparedCaps states letters sys A q0 word L)
    (V : PreparedValid states letters sys A q0) : TableFacts states letters A L :=
  ⟨C.states_len, C.letters_len, C.state, C.letter, V.nodup, V.edges_nodup, V.univ⟩

theorem tableFacts_saturate {states : List (Nat ⊕ Nat)} {letters : List Nat}
    {sys : System Nat Nat} {A : Automaton (Nat ⊕ Nat) Nat} {q0 : Nat ⊕ Nat} {word : List Nat}
    {L : Nat} (C : PreparedCaps states letters sys A q0 word L)
    (V : PreparedValid states letters sys A q0) (n : Nat) (es : List (Edge (Nat ⊕ Nat) Nat))
    (hmem : ∀ x, x ∈ es ↔ x ∈ (Saturation.saturate states sys A n).edges) (hnd : es.Nodup) :
    TableFacts states letters ⟨es, A.final⟩ L :=
  ⟨C.states_len, C.letters_len, C.state, C.letter, V.nodup, hnd, fun x hx =>
    saturate_subset_universe V.univ V.source_mem V.pop_mem n x ((hmem x).1 hx)⟩

/-- **The prepared query with both charges discharged.** From the prepared frame to the halt, in
one bounded run of at most `queryCostU L` transitions, with the exact Boolean acceptance of the
saturated automaton. No round charge, word charge or table cap is assumed: each is derived from
the prepared regions' caps. -/
theorem query_machine_uniform (states : List (Nat ⊕ Nat)) (letters : List Nat)
    (sys : System Nat Nat) (A : Automaton (Nat ⊕ Nat) Nat) (q0 : Nat ⊕ Nat) (word : List Nat)
    (L : Nat) (trailer : List WSym) (w : WSt)
    (C : PreparedCaps states letters sys A q0 word L) (V : PreparedValid states letters sys A q0) :
    ∃ (j : Nat) (w' : WSt),
      j ≤ queryCostU L ∧
      RunsTo wProgram j
        (wcfg .fg0 w (wska [] [] [] []
          (queryFrame states sys A letters q0 word trailer) [] [] [] [] []))
        (whlt w' (wska [bitSym (Saturation.acceptsCheck (Saturation.saturate states sys A
            (states.length * (letters.length * 2 ^ states.length))) q0 word)] []
          (stateStore A.final) [] trailer [] [] [] [] [])) ∧
      Saturation.SatClosed sys (Saturation.saturate states sys A
        (states.length * (letters.length * 2 ^ states.length))) := by
  have hA := tableFacts_initial C V
  obtain ⟨j, w', hj, hrun, hsat⟩ := query_machine states letters sys A q0 word (roundCostU L)
    (tableCapU L) (wordCostU L) trailer w
    (fun B => TableFacts states letters B L ∧ B.final = A.final)
    (fun B hB => roundRuns_uniform C V hB.1 _)
    (fun B es hB hmem hnd _ => ⟨⟨C.states_len, C.letters_len, C.state, C.letter, V.nodup, hnd,
      fun x hx => satStep_subset_universe hB.1.univ V.source_mem V.pop_mem x ((hmem x).1 hx)⟩,
      hB.2⟩)
    ⟨hA, rfl⟩ V.edges_nodup hA.table V.univ V.source_mem V.pop_mem V.roots
    (fun es hmem hnd _ => wordAccepts_uniform C V (tableFacts_saturate C V _ es hmem hnd) rfl
      trailer)
  refine ⟨j, w', hj.trans ?_, hrun, hsat⟩
  have hsL := C.states_len
  have hSM := C.stateStore_len
  have hSL := hA.table
  have hCP := C.ruleList_len
  have hLS := C.letterStore_len
  have hlL := C.letters_len
  have hK : states.length * (letters.length * 2 ^ states.length) ≤ edgeCapU L := by
    simp only [edgeCapU]
    gcongr
    omega
  simp only [queryCostU]
  bound_mono

/-- **And the answer decides reachability**, with both charges discharged: the token the run
halts with is `s` exactly when the queried configuration is reachable. -/
theorem query_reaches_uniform (states : List (Nat ⊕ Nat)) (letters : List Nat)
    (sys : System Nat Nat) (A : Automaton (Nat ⊕ Nat) Nat) (tgt : Config Nat Nat → Prop)
    (c : Config Nat Nat) (L : Nat) (trailer : List WSym) (w : WSt)
    (C : PreparedCaps states letters sys A (Sum.inl c.location) c.stack L)
    (V : PreparedValid states letters sys A (Sum.inl c.location))
    (hroot : Saturation.NoRootTargets A)
    (hdenote : ∀ d, Saturation.configSet A d → tgt d)
    (hdenote' : ∀ d, tgt d → Saturation.configSet A d) :
    ∃ (j : Nat) (w' : WSt) (b : Bool),
      j ≤ queryCostU L ∧
      RunsTo wProgram j
        (wcfg .fg0 w (wska [] [] [] []
          (queryFrame states sys A letters (Sum.inl c.location) c.stack trailer)
          [] [] [] [] []))
        (whlt w' (wska [bitSym b] [] (stateStore A.final) [] trailer [] [] [] [] [])) ∧
      (b = true ↔ sys.Reaches tgt c) := by
  obtain ⟨j, w', hj, hrun, _⟩ :=
    query_machine_uniform states letters sys A (Sum.inl c.location) c.stack L trailer w C V
  refine ⟨j, w', _, hj, hrun, ?_⟩
  exact Saturation.reaches_iff_acceptsCheck (letters := letters) V.edges_nodup hroot hdenote
    hdenote' V.univ V.source_mem V.pop_mem V.roots (le_refl _)

/-! ## A single exponential

Every charge above is a sum of products of `L`, `2 ^ L` and numerals. Against any `y ≥ 2` that
dominates both atoms, such an expression is at most `y ^ D` for a degree `D` read off its shape:
a sum takes the larger degree plus one, a product adds them, a numeral `c` costs `c`. With
`y = 2 ^ (L + 1)` that is `2 ^ (D * (L + 1))`. -/

theorem pw_atom {a y : Nat} (h : a ≤ y) : a ≤ y ^ 1 := by
  rw [Nat.pow_one]
  exact h

theorem pw_add {a b y m n : Nat} (hy : 2 ≤ y) (ha : a ≤ y ^ m) (hb : b ≤ y ^ n) :
    a + b ≤ y ^ (max m n + 1) := by
  have hm : y ^ m ≤ y ^ max m n := Nat.pow_le_pow_right (by omega) (Nat.le_max_left m n)
  have hn : y ^ n ≤ y ^ max m n := Nat.pow_le_pow_right (by omega) (Nat.le_max_right m n)
  have h2 : y ^ max m n * 2 ≤ y ^ max m n * y := Nat.mul_le_mul_left _ hy
  rw [Nat.pow_succ]
  omega

theorem pw_mul {a b y m n : Nat} (ha : a ≤ y ^ m) (hb : b ≤ y ^ n) :
    a * b ≤ y ^ (m + n) := by
  rw [Nat.pow_add]
  exact Nat.mul_le_mul ha hb

theorem pw_lit {y : Nat} (hy : 2 ≤ y) (c : Nat) : c ≤ y ^ c :=
  (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hy c)

/-- Bound a sum-of-products expression by a power of `y`, from `2 ≤ y` named `hy` and a bound by
`y` on each atom in context. -/
syntax "pw_tac" : tactic
macro_rules
  | `(tactic| pw_tac) => `(tactic| first
      | (apply pw_add ‹2 ≤ _› <;> first | pw_tac | skip)
      | (apply pw_mul <;> first | pw_tac | skip)
      | exact pw_atom (by assumption)
      | exact pw_lit ‹2 ≤ _› _)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- The whole charge against any `y ≥ 2` dominating `L` and `2 ^ L`: degree `129`. -/
theorem queryCostU_le_pow_of (L y : Nat) (hy : 2 ≤ y) (h1 : L ≤ y) (h2 : 2 ^ L ≤ y) :
    queryCostU L ≤ y ^ 129 := by
  have key : ∃ D, D ≤ 129 ∧ queryCostU L ≤ y ^ D := by
    apply Exists.intro
    refine ⟨?_, ?_⟩
    rotate_left
    simp only [queryCostU, roundCostU, wordCostU, ruleCostU, edgeCapU, recCapU, tableCapU,
      ruleStoreCapU, layerCapU, maskStoreCapU, maskSeqCapU]
    unfold_bounds
    pw_tac
    decide
  obtain ⟨D, hD, hle⟩ := key
  exact hle.trans (Nat.pow_le_pow_right (by omega) hD)

/-- **The single exponential**: the prepared query's whole charge is at most
`2 ^ (129 * (L + 1))`. -/
theorem queryCostU_le (L : Nat) : queryCostU L ≤ 2 ^ (129 * (L + 1)) := by
  have hle : L + 1 < 2 ^ (L + 1) := Nat.lt_two_pow_self
  have hy : 2 ≤ 2 ^ (L + 1) := by
    have : 2 ^ 1 ≤ 2 ^ (L + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    simpa using this
  have h2 : 2 ^ L ≤ 2 ^ (L + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ L)
  have h := queryCostU_le_pow_of L (2 ^ (L + 1)) hy (by omega) h2
  rwa [← Nat.pow_mul, Nat.mul_comm] at h

/-! ## Reachable tables -/

theorem tableFacts_of_reachable {states : List (Nat ⊕ Nat)} {letters : List Nat}
    {sys : System Nat Nat} {A B : Automaton (Nat ⊕ Nat) Nat} {q0 : Nat ⊕ Nat} {word : List Nat}
    {L : Nat} (C : PreparedCaps states letters sys A q0 word L)
    (V : PreparedValid states letters sys A q0) (hB : Reachable states letters A B) :
    TableFacts states letters B L :=
  ⟨C.states_len, C.letters_len, C.state, C.letter, V.nodup, hB.1, hB.2.1⟩

theorem reachable_satStep {states : List (Nat ⊕ Nat)} {letters : List Nat}
    {sys : System Nat Nat} {A B : Automaton (Nat ⊕ Nat) Nat} {q0 : Nat ⊕ Nat}
    (V : PreparedValid states letters sys A q0) (hB : Reachable states letters A B)
    (es : List (Edge (Nat ⊕ Nat) Nat))
    (hmem : ∀ x, x ∈ es ↔ x ∈ (Saturation.satStep states sys B).edges) (hnd : es.Nodup) :
    Reachable states letters A ⟨es, B.final⟩ :=
  ⟨hnd, fun x hx => satStep_subset_universe hB.2.1 V.source_mem V.pop_mem x ((hmem x).1 hx),
    hB.2.2⟩

/-- **The prepared query in single-exponential time.** -/
theorem query_machine_exp (states : List (Nat ⊕ Nat)) (letters : List Nat)
    (sys : System Nat Nat) (A : Automaton (Nat ⊕ Nat) Nat) (q0 : Nat ⊕ Nat) (word : List Nat)
    (L : Nat) (trailer : List WSym) (w : WSt)
    (C : PreparedCaps states letters sys A q0 word L) (V : PreparedValid states letters sys A q0) :
    ∃ (j : Nat) (w' : WSt),
      j ≤ 2 ^ (129 * (L + 1)) ∧
      RunsTo wProgram j
        (wcfg .fg0 w (wska [] [] [] []
          (queryFrame states sys A letters q0 word trailer) [] [] [] [] []))
        (whlt w' (wska [bitSym (Saturation.acceptsCheck (Saturation.saturate states sys A
            (states.length * (letters.length * 2 ^ states.length))) q0 word)] []
          (stateStore A.final) [] trailer [] [] [] [] [])) ∧
      Saturation.SatClosed sys (Saturation.saturate states sys A
        (states.length * (letters.length * 2 ^ states.length))) := by
  obtain ⟨j, w', hj, hrun, hsat⟩ :=
    query_machine_uniform states letters sys A q0 word L trailer w C V
  exact ⟨j, w', hj.trans (queryCostU_le L), hrun, hsat⟩

/-! ## The caps from the prepared frame's own length -/

theorem length_le_flatMap {α β : Type} {f : α → List β} {l : List α} {x : α} (hx : x ∈ l) :
    (f x).length ≤ (l.flatMap f).length := by
  induction l with
  | nil => cases hx
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append]
    rcases List.mem_cons.1 hx with rfl | hx
    · omega
    · have := ih hx
      omega

theorem count_le_storeSyms (rs : List (List Tok)) : rs.length ≤ (storeSyms rs).length := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    rw [storeSyms_cons, List.length_append, recSyms_length, List.length_cons]
    omega

theorem rec_le_storeSyms {rs : List (List Tok)} {r : List Tok} (hr : r ∈ rs) :
    r.length ≤ (storeSyms rs).length := by
  have h := length_le_flatMap (f := recSyms) hr
  rw [recSyms_length] at h
  simp only [storeSyms]
  omega

theorem count_le_encListWith {α : Type} (f : α → List Tok) (l : List α) :
    l.length + 1 ≤ (encListWith f l).length := by
  rw [length_encListWith]
  omega

theorem elem_le_encListWith {α : Type} {f : α → List Tok} {l : List α} {x : α} (hx : x ∈ l) :
    (f x).length ≤ (encListWith f l).length := by
  have h := length_le_flatMap (f := f) hx
  rw [encListWith, List.length_append]
  omega

/-- **Every cap, from the prepared frame's length.** Each region of the frame, and each count and
element inside one, is at most the whole frame's length. -/
theorem preparedCaps_of_frame (states : List (Nat ⊕ Nat)) (letters : List Nat)
    (sys : System Nat Nat) (A : Automaton (Nat ⊕ Nat) Nat) (q0 : Nat ⊕ Nat) (word : List Nat)
    (trailer : List WSym) :
    PreparedCaps states letters sys A q0 word
      (queryFrame states sys A letters q0 word trailer).length := by
  have hF : (queryFrame states sys A letters q0 word trailer).length
      = (stateStore states).length + (edgeStore A.edges).length
        + ((encListWith encRule sys.rules).map WSym.tok).length + (letterStore letters).length
        + (wordSyms word).length + (stateStore [q0]).length + (stateStore A.final).length
        + trailer.length + 9 := by
    simp only [queryFrame, genFrame, List.length_append, List.length_cons]
    omega
  have hRL : (sys.rules.flatMap encRule).length
      ≤ ((encListWith encRule sys.rules).map WSym.tok).length := by
    rw [List.length_map, encListWith, List.length_append]
    omega
  have hrule : ∀ r ∈ sys.rules, (encRule r).length
      ≤ (queryFrame states sys A letters q0 word trailer).length := fun r hr => by
    have := length_le_flatMap (f := encRule) hr
    omega
  have hW : (encListWith encNat word).length ≤ (wordSyms word).length := by
    simp only [wordSyms, List.length_map, Nat.le_refl]
  have htg : ∀ r ∈ sys.rules, ∀ tg ∈ r.targets, (encTarget tg).length
      ≤ (queryFrame states sys A letters q0 word trailer).length := fun r hr tg htg => by
    have h1 := elem_le_encListWith (f := encTarget) htg
    have h2 := hrule r hr
    simp only [encRule, List.length_append] at h2
    omega
  have hss := count_le_storeSyms (states.map encState)
  have hls := count_le_storeSyms (letters.map encNat)
  have hfs := count_le_storeSyms (A.final.map encState)
  simp only [List.length_map] at hss hls hfs
  refine
    { states_len := ?_, letters_len := ?_, rules_len := ?_, word_len := ?_, final_len := ?_,
      state := ?_, letter := ?_, word_letter := ?_, source := ?_, pop := ?_,
      targets_len := ?_, location := ?_, push_len := ?_, push_letter := ?_,
      stateStore_len := ?_, ruleList_len := ?_, letterStore_len := ?_, tag_len := ?_,
      finalStore_len := ?_ }
  · simp only [stateStore] at hF
    omega
  · simp only [letterStore] at hF
    omega
  · have := count_le_encListWith encRule sys.rules
    rw [List.length_map] at hF
    omega
  · have := count_le_encListWith encNat word
    omega
  · simp only [stateStore] at hF
    omega
  · intro q hq
    have := rec_le_storeSyms (List.mem_map_of_mem (f := encState) hq)
    simp only [stateStore] at hF
    omega
  · intro γ hγ
    have := rec_le_storeSyms (List.mem_map_of_mem (f := encNat) hγ)
    simp only [letterStore] at hF
    omega
  · intro γ hγ
    have := elem_le_encListWith (f := encNat) hγ
    omega
  · intro r hr
    have := hrule r hr
    simp only [encRule, List.length_append] at this
    omega
  · intro r hr
    have := hrule r hr
    simp only [encRule, List.length_append] at this
    omega
  · intro r hr
    have h1 := hrule r hr
    have h2 := count_le_encListWith encTarget r.targets
    simp only [encRule, List.length_append] at h1
    omega
  · intro r hr tg htg'
    have := htg r hr tg htg'
    simp only [encTarget, List.length_append] at this
    omega
  · intro r hr tg htg'
    have h1 := htg r hr tg htg'
    have h2 := count_le_encListWith encNat tg.push
    simp only [encTarget, List.length_append] at h1
    omega
  · intro r hr tg htg' γ hγ
    have h1 := htg r hr tg htg'
    have h2 := elem_le_encListWith (f := encNat) hγ
    simp only [encTarget, List.length_append] at h1
    omega
  · omega
  · omega
  · omega
  · omega
  · omega

/-- **The prepared query in time single-exponential in its own input**: from a valid prepared
frame of `n` symbols, the machine halts with the exact answer within `2 ^ (129 * (n + 1))`
transitions. -/
theorem query_machine_frame_exp (states : List (Nat ⊕ Nat)) (letters : List Nat)
    (sys : System Nat Nat) (A : Automaton (Nat ⊕ Nat) Nat) (q0 : Nat ⊕ Nat) (word : List Nat)
    (trailer : List WSym) (w : WSt) (V : PreparedValid states letters sys A q0) :
    ∃ (j : Nat) (w' : WSt),
      j ≤ 2 ^ (129 * ((queryFrame states sys A letters q0 word trailer).length + 1)) ∧
      RunsTo wProgram j
        (wcfg .fg0 w (wska [] [] [] []
          (queryFrame states sys A letters q0 word trailer) [] [] [] [] []))
        (whlt w' (wska [bitSym (Saturation.acceptsCheck (Saturation.saturate states sys A
            (states.length * (letters.length * 2 ^ states.length))) q0 word)] []
          (stateStore A.final) [] trailer [] [] [] [] [])) ∧
      Saturation.SatClosed sys (Saturation.saturate states sys A
        (states.length * (letters.length * 2 ^ states.length))) :=
  query_machine_exp states letters sys A q0 word _ trailer w
    (preparedCaps_of_frame states letters sys A q0 word trailer) V

end Silmaril.Proofs.Computability.Pds.Store

end
