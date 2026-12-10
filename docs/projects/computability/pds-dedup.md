# Deduplication, decided: every two edges told apart

[The canonicality pass](pds-canon.md) finished `Checker.edgeOk`. What was left of
`Checker.valid`'s edge conditions was its **first** conjunct, `q.edges.Nodup`, and this topic
decides it — as an **eighth pass** of the same `Turing.FinTM2`, composed with `Pass.seq`.

```lean
valid_eq : Checker.valid q = (validEdgesRules q && q.final.all (· ∈ q.states) &&
                              q.queryState.isLeft && decide (q.queryState ∈ q.states))

validEdgesRules q = decide q.edges.Nodup && q.edges.all (Checker.edgeOk q.states q.letters) &&
                      q.rules.all (Checker.ruleOk q.states q.letters)

clLang_validEdgesRules :
  clLang bs = true ↔ ∃ t, specQuery bs = some (t, []) ∧ validEdgesRules (toQuery t) = true
```

So the machine now decides **four of `Checker.valid`'s six conjuncts, exactly**: the edges are
deduplicated, every edge satisfies `edgeOk` and every rule satisfies `ruleOk`. The final states'
scope and the queried state's two conditions are what remain.

## Telling two edges apart

Two edges are equal when their sources, their letters and their **ordered** obligation lists
agree. The pass compares the first two as they stand, and the obligation lists through the
declared states:

```lean
pairDiff S e e' = !decide (e.source = e'.source) || !decide (e.letter = e'.letter) ||
                    S.any fun x => decide (x ∈ e.targets) != decide (x ∈ e'.targets)

nodupClause q = decide (q.edges.Pairwise fun e e' => pairDiff q.states e e' = true)
nodupClause_canon (h : canonClause q = true) : nodupClause q = decide q.edges.Nodup
```

Membership, not the lists themselves — and on **canonical** lists that is the same comparison,
because a canonical list is `states.filter (· ∈ T)`, so which declared states occur in it
determines it, order and multiplicity included (`canon_eq_of_mem`). The seventh pass decides
canonicality, so in the composite the test *is* `q.edges.Nodup`
(`pairDiff_ne : pairDiff S e e' = true ↔ e ≠ e'`, for canonical edges).

That choice is what keeps the pass small: **one bit per round** is all it has to remember, and
it remembers it in the **program counter** — two site copies of the second edge's scan, one for
each answer — instead of in a counter that every traversal would have to preserve.

## The machine

Eight new site copies, each a fresh copy of every field site, with the walk and the scan taken
unchanged from the canonicality pass and only the index they follow and the continuation they
return to differing:

| copy | what it does | where it goes |
| --- | --- | --- |
| `s13` | the first edge's **source**, tallied as the key | the compare, or the handover if the first index ran past the edges |
| `s14` | the second edge's source, compared as a **one-item table** | the letter test, or the next pair |
| `s15` | the first edge's **letter**, tallied as the key | the compare |
| `s16` | the second edge's letter, compared as a one-item table of **numbers** | the declared-state rounds, or the next pair |
| `s9` | the declared state a round is at, tallied as the key | the first edge's scan; when they run out, the two edges are equal — reject |
| `s10` | the **first** edge's obligations, scanned for that state | `s11` if it has it, `s12` if not |
| `s11` | the **second** edge's obligations, when the first has it | agree → next state; miss → next pair |
| `s12` | the second edge's obligations, when the first does not | agree → next state; hit → next pair |

The first index lives on `idx`, the second on `ix2`, the declared-state index on `cur`; a copy's
`cdup` duplicates whichever one it follows onto the skip countdown and puts it back, so the
*same* generic walk (`Canon.b_prefix`, `Canon.b_locateEdge`) serves both edges. The pair
bookkeeping is three label chains: the next second index, the next first index (which also sets
the second to one past it), and the handover.

```
ddRound L = 3 * (L * (2 * L + 3)) + 2 * ((L + 1) * (10 * L + 44)) + (60 * L + 120)
ddSweep L = ((L + 4) * ((L + 4) * (L + 4)) + (L + 4) * (L + 4) + 1) * ddRound L
clBound L = 6 * clSweep L + cnSweep L + ddSweep L + (10 * L + 20)
```

Uniform, explicit and **quintic** in the input length for arbitrary bits: two walks and two
scans per declared state per pair of edges. `Dedup.rounds` is one strong induction on a
lexicographic measure — how many first edges are left, how many second edges, how many declared
states — and every transition descends it.

## Computed

[`Examples`](../../../Silmaril/Computability/Pds/Clause/Examples.lean) runs the real `Turing.TM2`
step function in the kernel. The 120-bit query every pass accepts now takes **9482** transitions
(8666 before this pass); the membership and canonicality rejections are unchanged — 792, 4496,
5575, 5925, 5931, 3474, 3159, 4915, and 48 and 144 for syntax — because the new pass runs last.

| query | edges | verdict | transitions |
| --- | --- | --- | --- |
| `q13` | an edge, and the same edge again | rejected: **duplicate** | 4972 |
| `q14` | same source **and** letter, different obligations | **accepted** (distinct) | 7549 |
| `q15` | a duplicate at positions 0 and 2, something else between | rejected: **nonadjacent duplicate** | 8127 |
| `q16` | two **empty** obligation lists, different letters | **accepted** | 5683 |
| `q12` | no edges at all | **accepted** | 398 |

`q14` is the case the pass exists for: the earlier passes accept it, the sources and letters
agree, and the declared-state rounds find the difference. `q12` shows what is still *not*
decided — it is accepted, and `Checker.valid` rejects it, because its queried state is not
declared.

## What remains

1. **`q.final.all (· ∈ q.states)`** and the **queried root** (`queryState.isLeft` and in scope):
   `Checker.valid`'s last two conjuncts. Both are this machine's sweep shape — the final list,
   or the single queried state, as the subject and the declared states as the table — but each
   needs a traversal copy that reaches field 5 or 6, which does not exist yet, and the root's
   tag test needs the mirror of `Table.flagContOn` (`Table.emptyContOn`, which the canonicality
   pass already has). Both are decided in [the next slice](pds-validator.md), which makes the
   machine's language `Checker.valid` exactly — and the step counts above the eight-pass ones.
2. **The solver.** Nothing here saturates anything.

**No validation claim, no machine reachability claim, no complexity-class claim.** Four of
`Checker.valid`'s six conjuncts are decided by a verified machine with an explicit polynomial
bound, and `valid_eq` names the two that are not.
