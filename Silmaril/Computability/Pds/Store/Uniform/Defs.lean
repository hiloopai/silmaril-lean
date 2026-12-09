module

public import Silmaril.Computability.Pds.Store.Bounds.Defs

/-! # Uniform charges for the prepared query, as explicit polynomials

`query_machine` charges a saturation round `RD` and the word-and-acceptance run `JW`, and asks for
both uniformly over every table the rounds can reach. This file names, for a unary input cap `L`,
one explicit cap for every size the machine's per-phase theorems are charged against — including
the **temporaries** that never appear in the saturated store — and composes them through the
machine's own bound functions into closed charges:

| cap | bounds | value |
| --- | --- | --- |
| `edgeCapU` | edges of any reachable table, edges out of one state, edge count `K` | `L * (L * 2 ^ L)` |
| `recCapU` | one edge record, one generated record, one edge head | `(L + 1) * (L + 2)` |
| `tableCapU` | any reachable table's store, one generation scan's records | `edgeCapU * (recCapU + 1)` |
| `ruleStoreCapU` | the candidate store one rule's serializer writes | `2 ^ L * (recCapU + 1)` |
| `layerCapU` | one serialized suffix layer of the word run (`SP`) | `L * (2 ^ L * (L + 1) + 1)` |
| `maskStoreCapU` | one state's edge-mask store (`SLM`) | `edgeCapU * (L + 1)` |
| `maskSeqCapU` | the per-letter mask sequence (`SQ`) | `L * (maskStoreCapU + 2)` |

A round's further temporaries are charged inside the machine's own bound functions: the rule-list
accumulator (`L * ruleStoreCapU`), the union loop's intermediate table (`unionBound` at
`(NE + NC) * (W + 1)`), the per-target suffix accumulator (`2 ^ L * (L + 1)`), and at most
`2 ^ L` masks per slot. -/

@[expose] public section

namespace Silmaril.Computability.Pds.Store

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Encode
open Silmaril.Computability.Pds.Saturation

/-! ## The prepared input's caps -/

/-- **Unary caps on a prepared query**: every count and every encoded element the machine reads
is at most `L`, and so is every region the bound functions are charged at. -/
structure PreparedCaps (states : List (Nat ⊕ Nat)) (letters : List Nat) (sys : System Nat Nat)
    (A : Automaton (Nat ⊕ Nat) Nat) (q0 : Nat ⊕ Nat) (word : List Nat) (L : Nat) : Prop where
  states_len : states.length ≤ L
  letters_len : letters.length ≤ L
  rules_len : sys.rules.length ≤ L
  word_len : word.length ≤ L
  final_len : A.final.length ≤ L
  state : ∀ q ∈ states, (encState q).length ≤ L
  letter : ∀ γ ∈ letters, (encNat γ).length ≤ L
  word_letter : ∀ γ ∈ word, (encNat γ).length ≤ L
  source : ∀ r ∈ sys.rules, (encNat r.source).length ≤ L
  pop : ∀ r ∈ sys.rules, (encNat r.pop).length ≤ L
  targets_len : ∀ r ∈ sys.rules, r.targets.length ≤ L
  location : ∀ r ∈ sys.rules, ∀ tg ∈ r.targets, (encNat tg.location).length ≤ L
  push_len : ∀ r ∈ sys.rules, ∀ tg ∈ r.targets, tg.push.length ≤ L
  push_letter : ∀ r ∈ sys.rules, ∀ tg ∈ r.targets, ∀ γ ∈ tg.push, (encNat γ).length ≤ L
  stateStore_len : (stateStore states).length ≤ L
  ruleList_len : ((encListWith encRule sys.rules).map WSym.tok).length ≤ L
  letterStore_len : (letterStore letters).length ≤ L
  tag_len : (stateStore [q0]).length ≤ L
  finalStore_len : (stateStore A.final).length ≤ L

/-- **What a prepared query must satisfy**, beyond its size: duplicate-free declarations, a
declared initial state, a duplicate-free initial table inside the candidate universe, and rules
whose sources, popped letters and target locations are declared. -/
structure PreparedValid (states : List (Nat ⊕ Nat)) (letters : List Nat) (sys : System Nat Nat)
    (A : Automaton (Nat ⊕ Nat) Nat) (q0 : Nat ⊕ Nat) : Prop where
  nodup : states.Nodup
  q0_mem : q0 ∈ states
  edges_nodup : A.edges.Nodup
  univ : ∀ e ∈ A.edges, e ∈ Saturation.candidateEdges states letters
  source_mem : ∀ r ∈ sys.rules, (Sum.inl r.source : Nat ⊕ Nat) ∈ states
  pop_mem : ∀ r ∈ sys.rules, r.pop ∈ letters
  roots : ∀ r ∈ sys.rules, ∀ tg ∈ r.targets, (Sum.inl tg.location : Nat ⊕ Nat) ∈ states

/-- **A table the rounds can reach**: duplicate-free, inside the candidate universe, with the
query's own final states. Every round preserves it. -/
def Reachable (states : List (Nat ⊕ Nat)) (letters : List Nat)
    (A : Automaton (Nat ⊕ Nat) Nat) (B : Automaton (Nat ⊕ Nat) Nat) : Prop :=
  B.edges.Nodup ∧ (∀ e ∈ B.edges, e ∈ Saturation.candidateEdges states letters) ∧
    B.final = A.final

/-! ## The caps, as polynomials in `L` and `2 ^ L` -/

/-- Edges of any reachable table. -/
def edgeCapU (L : Nat) : Nat := L * (L * 2 ^ L)

/-- One edge record. -/
def recCapU (L : Nat) : Nat := (L + 1) * (L + 2)

/-- Any reachable table's store. -/
def tableCapU (L : Nat) : Nat := edgeCapU L * (recCapU L + 1)

/-- The candidate store one rule writes. -/
def ruleStoreCapU (L : Nat) : Nat := 2 ^ L * (recCapU L + 1)

/-- One serialized suffix layer. -/
def layerCapU (L : Nat) : Nat := L * (2 ^ L * (L + 1) + 1)

/-- One state's edge-mask store. -/
def maskStoreCapU (L : Nat) : Nat := edgeCapU L * (L + 1)

/-- The per-letter mask sequence. -/
def maskSeqCapU (L : Nat) : Nat := L * (maskStoreCapU L + 2)

/-! ## The charges -/

/-- **One rule's run**: one target-loop iteration per target, the loop found spent, and the
candidate serializer. -/
def ruleCostU (L : Nat) : Nat :=
  L * targetIterBound L L (L + 1 + L * L) L (L * (L + 1)) L (recCapU L) (edgeCapU L)
      (tableCapU L) (tableCapU L) (edgeCapU L) L (maskStoreCapU L) (maskSeqCapU L)
      (layerCapU L) (2 ^ L) (edgeCapU L) (L * (L + 1)) L (2 * L + (L + 1) + L)
      (2 * L + (L + 1)) L (L * L) (2 ^ L * (L + 1))
    + targetLoopDigBound L (tableCapU L) (2 * L + (L + 1))
    + (1 + candBound L (tableCapU L) L (2 * L) (ruleStoreCapU L) (2 ^ L))

/-- **One saturation round**: the rule-list driver, the transfer and the union. -/
def roundCostU (L : Nat) : Nat :=
  satRoundBound L (tableCapU L) L L (ruleStoreCapU L) (2 * L) (L * ruleStoreCapU L)
    (ruleCostU L) L L (recCapU L) (edgeCapU L) (L * ruleStoreCapU L)

/-- **The word-and-acceptance run**: the word turned around, the base layer, one layer per
letter, and the coupling. -/
def wordCostU (L : Nat) : Nat :=
  wordPrepBound L (tableCapU L) L (L * (L + 1)) L
    + (baseBound L L L
      + (wordBound L L (L + 1 + L * L) L (L * (L + 1)) L (recCapU L) (edgeCapU L) (tableCapU L)
          (tableCapU L) (edgeCapU L) L (maskStoreCapU L) (maskSeqCapU L) (layerCapU L) (2 ^ L)
          (edgeCapU L) (L * (L + 1)) L
        + coupleBound L L (tableCapU L) L (layerCapU L) L L (2 ^ L) L))

/-- **The whole prepared query**: the fuel, every round, the handoff and the word run. -/
def queryCostU (L : Nat) : Nat :=
  queryBound L (tableCapU L) L L L L (tableCapU L) (roundCostU L) (edgeCapU L) (wordCostU L)

end Silmaril.Computability.Pds.Store

end
