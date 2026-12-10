# The obligation-set dynamic program

[`Saturation.leadSets`](../../../Silmaril/Computability/Pds/Saturation/Defs.lean) computes the
obligation sets a word leads to by recursing on the word and taking `List.sections` over an
edge's targets. That **materializes a recursive Cartesian product**: the same obligation set
reached by different choices appears once per choice, the intermediate lists carry
duplicates, and the work is governed by the product of the per-target counts rather than by
the number of distinct sets. The documentation of
[the decision bridge](apda-decision-bridge.md) named that as the thing to replace before any
runtime could be bounded.

This topic replaces it.

[`Obligation.Defs`](../../../Silmaril/Computability/Pds/Obligation/Defs.lean) ·
[`Thms`](../../../Silmaril/Computability/Pds/Obligation/Thms.lean) ·
[`Examples`](../../../Silmaril/Computability/Pds/Obligation/Examples.lean)

## The three changes

**One table per suffix, right to left.** `leadTable states A w` is a `List (S × List (List
S))`: one entry per state, for the whole suffix at once. `leadTable (γ :: w)` is `layer`
applied to `leadTable w`, and the recursive call occurs **once** in the definition, so a
suffix's obligation sets are computed once rather than once per occurrence of that suffix.
`leadSetsDp states A q w` is the entry of `q`.

**An incremental fold, never a Cartesian product.** `joinAll` folds a list of items one at a
time, maintaining an accumulator of partial unions:

```
acc₀ = { ∅ }        acc_j = dedup { canon (S ∪ T) | S ∈ acc_{j-1}, T ∈ opts (item j) }
```

No product over the items is ever built. `joinAll` is stated for an **arbitrary index type
and `opts` function**, so one lemma (`mem_joinAll_iff`) serves both uses: folding an edge's
targets against the previous suffix's table, and folding a rule's targets against the
per-word tables.

**Canonicalization and deduplication at every intermediate step.** `joinStep` canonicalizes
each union against the state list and deduplicates *before* the next item, not at the end.
This is what bounds the accumulator: see the cardinality section.

That the step-by-step canonicalization is harmless is the small algebraic fact
`canon_eq_of_mem_iff`: `canon states` is a `List.filter` over `states`, so two obligation
sets with the same members *inside* `states` canonicalize to the **literally same list**.
Hence `canon (canon l ++ m) = canon (l ++ m)`, and a fold that canonicalizes at each step
ends where a fold that canonicalizes once would.

## The semantics

```
theorem mem_leadSetsDp_iff (hstates : ∀ e ∈ A.edges, ∀ q ∈ e.targets, q ∈ states)
    (w : List Γ) (q : S) (hq : q ∈ states) (T : List S) :
    T ∈ leadSetsDp states A q w ↔ ∃ T', A.Leads q w T' ∧ T = canon states T'
```

The dynamic program computes **exactly** `Automaton.Leads`, up to the canonicalization of
the obligation set — which is the equality the rest of the development already works with,
since `Saturation.satCandidates` canonicalizes its obligation sets too and `SatClosed` asks
for its edge only up to obligation membership. The hypothesis is the standing invariant that
every edge's obligations lie in the state list, which
[the solver](apds-saturation.md) already carries (`targets_states_saturate`); the input
edges need no separate canonicalization.

For a state outside the list the entry is empty (`leadSetsDp_eq_nil_of_not_mem`), which is
why the invariant is needed rather than optional.

## Cardinality

Every accumulator and every table entry is a deduplicated list of **canonical** obligation
sets, so it is a nodup sublist-set of `states.sublists`:

- `length_le_two_pow` — a nodup list of canonical sets has at most `2 ^ |states|` elements;
- `joinStep_length_le` — **every intermediate fold step** stays within that bound;
- `joinAll_nodup_length_le` — so does the whole fold;
- `leadSetsDp_length_le`, `layer_entry_length_le` — so does every table entry.

This is precisely what the step-by-step deduplication buys. Without it the accumulator would
be bounded only by the product of the per-item counts, which is what `List.sections` builds.

## The cost recurrence

The costs are **definitions**, and the theorems are closed forms for them:

```
stepBound N      = N * N + N * N * (N * N)
joinStepCost     acc opts = |acc| * |opts| + (|acc| * |opts|) * (|acc| * |opts|)
joinAllCost      []       acc = 0
joinAllCost      (a :: as) acc = joinStepCost acc (opts a)
                                   + joinAllCost as (joinStep states acc (opts a))
layerCost        = Σ_{q ∈ states} ( Σ_{e ∈ edgesFrom A q γ} joinAllCost e.targets start
                                    + |entry q| * |entry q| )
leadTableCost [] = 0
leadTableCost (γ :: w) = layerCost (leadTable w) γ + leadTableCost w
```

`joinStepCost` charges one join per pair and one comparison per pair of results for the
deduplication; the layer charges each state's folds plus its entry's deduplication. The
proved bounds, with `N` any bound on `2 ^ |states|` and `D` any bound on an edge's
out-degree:

- `joinAllCost_le`: `joinAllCost as acc ≤ |as| · stepBound N` — one bounded step per item,
  because the cardinality bound keeps the accumulator at `≤ N` after every step. This is
  where the two previous sections are used together.
- `layerCost_le`: `layerCost ≤ |states| · (|edges| · D · stepBound N + N²)`.
- `leadTableCost_le`: `leadTableCost w ≤ |w| · |states| · (|edges| · D · stepBound N + N²)`
  — one bounded layer per letter.

So with `N = 2 ^ |states|`, the count is at most
`|w| · |states| · (|edges| · D · (N² + N⁴) + N²)`: an **explicit recurrence with a proved
closed form**, not an asymptotic claim.

## No complexity claim

**These are counts of a defined abstract operation.** `joinStepCost` is a definition saying
how many joins and comparisons a step is *charged*; nothing in the library relates it to any
machine, and the Lean functions are not executed under any cost semantics. In particular:

- the bounds count joins and comparisons, not bit operations, and no encoding of states,
  letters, edges or obligation sets into bits is fixed anywhere;
- `canon`, `dedup` and `tableLookup` are themselves list operations whose own costs are not
  charged — the model charges a *comparison* per dedup pair, which presumes a unit-cost set
  comparison;
- nothing connects any of this to `Silmaril.Computability.Complexity`, the clocked TM2
  programs of `UniformHaltingClock`, or any charged-machine semantics.

**No EXPTIME membership is claimed**, and none follows from these bounds. What would be
needed next: an encoding with a size measure, a cost semantics that charges the list
operations actually performed, and a simulation of the whole pipeline by a charged machine.

## The optimized round is wired in

`satCandidatesDp` and `satStepDp` apply the same incremental fold to a rule's targets, each
against the dynamic program for its own replacement word.

```
theorem mem_satCandidatesDp_iff_mem_satCandidates (hstates …) (hroots …) :
    e ∈ satCandidatesDp states s A ↔ e ∈ satCandidates states s A
```

and `mem_satStepDp_iff` for the round. The characterization `mem_satCandidatesDp_iff` proves
is **literally** the one `Saturation.mem_satCandidates_iff` gives, so the optimized round
proposes the same edges and everything proved about the original round transfers to it.
`final_satStepDp` records that the final states are untouched.

**The old enumeration is not called on this path**: `satCandidatesDp` goes through
`leadSetsDp`, and `leadSetsDp` through `leadTable`. There is no fallback to `leadSets`. The
original `Saturation.satStep` still exists and still uses `leadSets`, as the specification
every optimized result is proved against — but it is **no longer what runs**:
[the fast solver](pds-fast-solver.md) iterates `satStepDp` with an early stop, and
[the decision bridge](apda-decision-bridge.md) decides on that path, with the old
enumeration mechanically checked absent from the executable path's dependencies.

## Examples

[`Examples`](../../../Silmaril/Computability/Pds/Obligation/Examples.lean) is a computed
regression on a three-state automaton with edges `a --x--> {b}`, `a --x--> {b, b}` and
`a --x--> {b, c}`, and `b`, `c` leading to the empty obligation set. Checked by `decide`:

- the dynamic program gives **two** canonical sets where the old enumeration gives
  **three** — the duplicate target collapses and the two coinciding edges deduplicate;
- `[b, b]` *is* in `leadSets` and *is not* in `leadSetsDp`, and every entry of the latter is
  canonical;
- `leadSetsDp … b [x] = [[]]`: the empty obligation set, from an edge with no targets;
- at word length two the old enumeration still lists three while the dynamic program lists
  one, so the duplication compounds and the fold does not;
- the entries stay inside `2 ^ |states|`;
- on a one-rule system whose rule has a duplicate target, the optimized round and the
  original propose the same edges, in both directions.

## Kept separate

Conjunctive grammars, the synchronized correspondence and the pushdown-to-grammar reverse
stay in [conjunctive grammars](conjunctive-grammar.md) and
[the pushdown topic](pushdown.md). The pop-length and bottom-marker normalizations of
[the reduction](alternating-pushdown-systems.md) and the state-partitioned presentation of
[the alternating topic](pushdown-alternating.md) remain open and are untouched here.
