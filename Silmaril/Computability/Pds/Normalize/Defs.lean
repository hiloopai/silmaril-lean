module

public import Silmaril.Computability.Pds.Checker.Defs
public import Silmaril.Computability.Pds.Store.Uniform.Defs

/-!
# Normalizing a valid query's declarations

`Checker.valid` allows the declared states to repeat. The prepared query machine's theorems
(`Store.query_machine_uniform` and `Store.wordAccepts_of_caps`, through `Store.PreparedValid`)
ask for `states.Nodup`. This module specifies the **pure** normalization that bridges the two.
It does not restrict the raw language: every valid query normalizes, and the normalized query
asks the same reachability question.

## The exact specification

1. **Declarations: keep first occurrences, in declaration order.** `declDedup` scans the
   declared states left to right and appends a state to the output exactly when it is not
   already there. This is the append-if-absent loop a machine runs over the declaration
   records:

   ```lean
   declDedup xs = xs.foldl (fun acc x => if x ∈ acc then acc else acc ++ [x]) []
   ```

2. **Obligations: re-filter against the deduplicated declarations.** Each edge keeps its source
   and letter, and its obligation list becomes `canon S e.targets = S.filter (· ∈ e.targets)`,
   where `S = declDedup q.states`. This is the declared states, in the deduplicated order, that
   occur in the obligation list.

3. **Nothing else changes**: letters, rules, final states, the queried state and the stack are
   kept as they are, and the edge list keeps its order. **No edge deduplication is needed.** On a
   valid query, step 2 is injective on the edges (`Thms.normEdge_injOn`), so `edges.Nodup`
   survives.

```lean
normQuery q = { q with states := declDedup q.states,
                       edges  := q.edges.map (normEdge (declDedup q.states)) }
```
-/

@[expose] public section

namespace Silmaril.Computability.Pds.Normalize

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Encode
open Silmaril.Computability.Pds.Saturation

variable {α : Type} [DecidableEq α]

/-- **Stable deduplication**: the first occurrence of each element, in order — append-if-absent,
left to right. -/
def declDedup (xs : List α) : List α :=
  xs.foldl (fun acc x => if x ∈ acc then acc else acc ++ [x]) []

/-- One edge, its obligations re-filtered against the declarations `S`. -/
def normEdge (S : List (Nat ⊕ Nat)) (e : Edge (Nat ⊕ Nat) Nat) : Edge (Nat ⊕ Nat) Nat :=
  ⟨e.source, e.letter, canon S e.targets⟩

/-- **The normalized query.** -/
def normQuery (q : Query) : Query :=
  { q with states := declDedup q.states, edges := q.edges.map (normEdge (declDedup q.states)) }

end Silmaril.Computability.Pds.Normalize

end
