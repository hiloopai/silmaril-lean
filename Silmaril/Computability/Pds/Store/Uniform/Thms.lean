module

public import Silmaril.Computability.Pds.Store.Uniform.Defs
public import Silmaril.Computability.Pds.Store.Thms
import Silmaril.Proofs.Computability.Pds.Store.Uniform

/-! # The prepared query's charges, discharged

`query_machine` assumes a round charge `RD`, a table cap `TB` and a word-and-acceptance charge
`JW`, each uniformly over the tables the rounds can reach. Here all three are derived from unary
caps on the prepared regions (`PreparedCaps`) and the prepared query's validity
(`PreparedValid`), as the explicit polynomials of `Store.Uniform.Defs`, and the whole run is
bounded by `2 ^ (129 * (L + 1))`.

Two of the existing interfaces could not be discharged as stated: `roundRuns_of_satRound` and
`ruleRuns_of_fits` ask for their candidate-size premises over **every** list with the right
members, and a list with duplicates has any length. `roundRuns_sized` and
`ruleRuns_of_fits_sized` read those sizes off the machine's own candidates instead.

What this does **not** do: read or validate a raw query (`PreparedCaps` and `PreparedValid` are
hypotheses about already prepared regions), or state membership in any complexity class. -/

public section

namespace Silmaril.Computability.Pds.Store

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Encode
open Silmaril.Computability.Pds.Saturation
open Silmaril.Computability.Pds.Machine
open Silmaril.Computability.Pds.Stage

/-! ## Sized interfaces -/

/-- **One rule's run, sized by the machine**: the serializer writes at most `2 ^ |states|`
records, each at most `W0` tokens, so the candidate store is charged at
`2 ^ |states| * (W0 + 1)` with no premise over member-equal lists. -/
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
    ruleRuns states A RB (2 ^ states.length * (W0 + 1)) r :=
  Proofs.Computability.Pds.Store.ruleRuns_of_fits_sized states A NT ST SS KQ WG STL ME SLM SQ K
    LT SP SW LEN LOC LS W0 RB r hW hKQ hSPcap hnd hLOCKQ hfit hcW hRB

/-- **One round's run, sized by the machine**: the union is charged at `|rules| * SC`
candidates — the driver's own output bound — and the table cap is asked only of duplicate-free
lists inside the round's edge set. -/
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
    roundRuns states sys RD TB trailer B :=
  Proofs.Computability.Pds.Store.roundRuns_sized states sys B RB SC HD W RD TB trailer hrule hHD
    hesW hcs hstates hroots hnd hRD hTB

/-! ## Uniform charges over reachable tables -/

/-- Every round keeps a table reachable. -/
theorem reachable_satStep {states : List (Nat ⊕ Nat)} {letters : List Nat}
    {sys : System Nat Nat} {A B : Automaton (Nat ⊕ Nat) Nat} {q0 : Nat ⊕ Nat}
    (V : PreparedValid states letters sys A q0) (hB : Reachable states letters A B)
    (es : List (Edge (Nat ⊕ Nat) Nat))
    (hmem : ∀ x, x ∈ es ↔ x ∈ (Saturation.satStep states sys B).edges) (hnd : es.Nodup) :
    Reachable states letters A ⟨es, B.final⟩ :=
  Proofs.Computability.Pds.Store.reachable_satStep V hB es hmem hnd

/-- **One rule, uniformly**: against every reachable table, every declared rule runs within
`ruleCostU L` transitions and writes at most `2 ^ |states|` candidate records. -/
theorem ruleRuns_uniform {states : List (Nat ⊕ Nat)} {letters : List Nat}
    {sys : System Nat Nat} {A B : Automaton (Nat ⊕ Nat) Nat} {q0 : Nat ⊕ Nat} {word : List Nat}
    {L : Nat} (C : PreparedCaps states letters sys A q0 word L)
    (V : PreparedValid states letters sys A q0) (hB : Reachable states letters A B)
    {r : Rule Nat Nat} (hr : r ∈ sys.rules) :
    ruleRuns states B (ruleCostU L) (2 ^ states.length * (recCapU L + 1)) r :=
  Proofs.Computability.Pds.Store.ruleRuns_uniform C V
    (Proofs.Computability.Pds.Store.tableFacts_of_reachable C V hB) hr

/-- **One round, uniformly**: every reachable table runs one whole round within `roundCostU L`
transitions and leaves a table of at most `tableCapU L` symbols. This is `query_machine`'s `RD`
and `TB`. -/
theorem roundRuns_uniform {states : List (Nat ⊕ Nat)} {letters : List Nat}
    {sys : System Nat Nat} {A B : Automaton (Nat ⊕ Nat) Nat} {q0 : Nat ⊕ Nat} {word : List Nat}
    {L : Nat} (C : PreparedCaps states letters sys A q0 word L)
    (V : PreparedValid states letters sys A q0) (hB : Reachable states letters A B)
    (trailer : List WSym) :
    roundRuns states sys (roundCostU L) (tableCapU L) trailer B :=
  Proofs.Computability.Pds.Store.roundRuns_uniform C V
    (Proofs.Computability.Pds.Store.tableFacts_of_reachable C V hB) trailer

/-- **The word run, uniformly**: against every reachable table, the word-and-acceptance run
finishes within `wordCostU L` transitions. This is `query_machine`'s `JW`. -/
theorem wordAccepts_uniform {states : List (Nat ⊕ Nat)} {letters : List Nat}
    {sys : System Nat Nat} {A B : Automaton (Nat ⊕ Nat) Nat} {q0 : Nat ⊕ Nat} {word : List Nat}
    {L : Nat} (C : PreparedCaps states letters sys A q0 word L)
    (V : PreparedValid states letters sys A q0) (hB : Reachable states letters A B)
    (trailer : List WSym) :
    wordAccepts states q0 word trailer (wordCostU L) B :=
  Proofs.Computability.Pds.Store.wordAccepts_uniform C V
    (Proofs.Computability.Pds.Store.tableFacts_of_reachable C V hB) hB.2.2 trailer

/-! ## The whole prepared query -/

/-- **The prepared query with every charge discharged**: one bounded run of at most
`queryCostU L` transitions from the prepared frame to the halt, with the exact Boolean
acceptance of the saturated automaton. -/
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
        (states.length * (letters.length * 2 ^ states.length))) :=
  Proofs.Computability.Pds.Store.query_machine_uniform states letters sys A q0 word L trailer w
    C V

/-- **The single exponential**: the explicit charge is at most `2 ^ (129 * (L + 1))`. -/
theorem queryCostU_le (L : Nat) : queryCostU L ≤ 2 ^ (129 * (L + 1)) :=
  Proofs.Computability.Pds.Store.queryCostU_le L

/-- **The prepared query in single-exponential time**: at most `2 ^ (129 * (L + 1))` transitions
from the prepared frame to the exact answer. -/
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
        (states.length * (letters.length * 2 ^ states.length))) :=
  Proofs.Computability.Pds.Store.query_machine_exp states letters sys A q0 word L trailer w C V

/-- **And the answer decides reachability**, with every charge discharged. -/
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
      (b = true ↔ sys.Reaches tgt c) :=
  Proofs.Computability.Pds.Store.query_reaches_uniform states letters sys A tgt c L trailer w C V
    hroot hdenote hdenote'

/-! ## From the prepared frame's own length -/

/-- **Every cap, from the prepared frame's length**: each region of the frame, and each count and
encoded element inside one, is at most the whole frame's length. -/
theorem preparedCaps_of_frame (states : List (Nat ⊕ Nat)) (letters : List Nat)
    (sys : System Nat Nat) (A : Automaton (Nat ⊕ Nat) Nat) (q0 : Nat ⊕ Nat) (word : List Nat)
    (trailer : List WSym) :
    PreparedCaps states letters sys A q0 word
      (queryFrame states sys A letters q0 word trailer).length :=
  Proofs.Computability.Pds.Store.preparedCaps_of_frame states letters sys A q0 word trailer

/-- **The prepared query in time single-exponential in its own input**: from a valid prepared
frame of `n` symbols, the machine halts with the exact answer within `2 ^ (129 * (n + 1))`
transitions. Validity is a hypothesis about prepared regions; reading them out of a raw query is
not done here. -/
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
  Proofs.Computability.Pds.Store.query_machine_frame_exp states letters sys A q0 word trailer w V

end Silmaril.Computability.Pds.Store

end
