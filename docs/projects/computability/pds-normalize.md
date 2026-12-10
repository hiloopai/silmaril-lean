# Normalizing a valid query's declarations for the prepared machine

`Checker.valid` allows the declared states to repeat. The prepared query machine's theorems need
duplicate-free declarations: [#7944](pds-store.md)'s `query_machine_uniform` and
`wordAccepts_of_caps` take `states.Nodup` through `Store.PreparedValid`. This topic specifies a
pure normalization and proves that it bridges the gap for **every** valid query. The raw
language is not restricted, and the reachability question is unchanged.

[`Normalize.Defs`](../../../Silmaril/Computability/Pds/Normalize/Defs.lean) ·
[`Thms`](../../../Silmaril/Computability/Pds/Normalize/Thms.lean) ·
[`Examples`](../../../Silmaril/Computability/Pds/Normalize/Examples.lean)

## The specification

```lean
declDedup xs = xs.foldl (fun acc x => if x ∈ acc then acc else acc ++ [x]) []
normEdge S e = ⟨e.source, e.letter, canon S e.targets⟩          -- canon S T = S.filter (· ∈ T)
normQuery q = { q with states := declDedup q.states,
                       edges  := q.edges.map (normEdge (declDedup q.states)) }
```

1. **Declarations keep their first occurrences, in declaration order.** The machine realizes this
   with append-if-absent, scanning the declarations left to right.
2. **Obligations are re-filtered against the deduplicated declarations.** On a valid query this
   is the same as deduplicating each obligation list on its own (`canon_declDedup`), so a
   machine can work within each edge.
3. **Nothing else changes.** There is no edge deduplication, because the normalization is
   injective on canonical edges (`normEdge_inj`), so `edges.Nodup` survives.

## What is proved, for every `q` with `Checker.valid q = true`

| theorem | statement |
| --- | --- |
| `valid_normQuery` | `Checker.valid (normQuery q) = true` |
| `preparedValid_normQuery` | `PreparedValid (normQuery q).states q.letters q.system (normQuery q).automaton q.queryState` |
| `accepts_normQuery`, `configSet_normQuery` | the normalized automaton accepts exactly what the original accepts |
| `reaches_normQuery` | the reachability question is the same |
| `rawReach_iff_normQuery` | `rawReach bs` iff the decoded query is valid and its normalization is valid and reaches |
| `queryFrame_normQuery_le` | the normalized prepared frame is no longer than the original |
| `normalized_reaches` | the prepared machine on the **normalized** frame halts within `2 ^ (129 * (n + 1))` transitions, `n` the **original** frame's length, with a bit that decides the **original** reachability |

The acceptance proof is a finite-set coupling. `accepts_map` holds for any edge map that keeps
sources, letters and the membership of obligation sets, by induction on acceptance trees. No
saturation-table internals are compared. The size bound comes from sublists: `declDedup xs` is
a sublist of `xs`, and each normalized obligation list is a sublist of the original one.

## Computed

[`Examples`](../../../Silmaril/Computability/Pds/Normalize/Examples.lean): the example query has
declarations `inr 0, inl 1, inr 0, inr 2, inl 1` and an obligation list `inr 0, inr 0, inr 2`.
It is valid, and its declarations are not duplicate-free. After normalization:
- the declarations are `inr 0, inl 1, inr 2`, and the obligations are `inr 0, inr 2`;
- the query is still valid, with duplicate-free declarations and edges;
- the streaming form agrees;
- the frame shrinks from 102 symbols to 92.

## Not done here

The physical normalizer on the machine, and its composition with the packer and the solver,
belong to separate work (f61a3212 and PackSolver). This topic is pure Lean.
