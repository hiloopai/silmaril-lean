# Canonicality, decided: a lockstep walk inside the validator machine

[The clause](pds-clause.md) decided the rules' conditions and the edges' **membership**
conditions, and left `Checker.edgeOk`'s third conjunct — canonicality — specified but not
decided. This topic decides it, for every edge of a complete query encoding, as a **seventh
pass** of the same `Turing.FinTM2`.

```lean
Checker.edgeOk states letters e =
  decide (e.source ∈ states) &&                   -- ① sweep 4
  decide (e.letter ∈ letters) &&                  -- ② sweep 5
  decide (e.targets = canon states e.targets) &&  -- ③ **this pass**
  Checker.edgeNoRoot e                            -- ④ sweep 6

canonClause q = q.edges.all fun e => decide (e.targets = Saturation.canon q.states e.targets)
```

`canon states T = states.filter (· ∈ T)`, so the conjunct fixes the obligations' **order and
multiplicity**, not just their scope. It is decided as the walk `Thms.cwalk_canon` identifies
with it, and as **nothing weaker**: no sorted-plus-`Nodup` substitute, and the accepted language
of the earlier passes is unchanged except by this conjunct.

## The walk

```lean
def cwalk (T : List (Nat ⊕ Nat)) : List (Nat ⊕ Nat) → Nat → Bool
  | [], m => decide (m = T.length)
  | q :: qs, m =>
      if q ∈ T then (if T[m]? = some q then cwalk T qs (m + 1) else false) else cwalk T qs m

cwalk_canon : cwalk T states 0 = decide (T = Saturation.canon states T)
```

Read the **declared states** one at a time, with a cursor into one edge's obligation list. At
each declared state, a membership test decides whether the cursor must advance — and when it
does, the obligation standing there must be that state, tag included. When the states run out,
the cursor must come out **even** with the list; that last test is the conjunct's count
condition, and it is what makes `canon_dup` harmless: when the declared states repeat, a
canonical obligation list repeats with them, and the walk expects exactly that.

## The machine

Three indices are live at once — which edge, which declared state, how far into that edge's
obligations — so the round's counter state (`Clause.cst`) carries all three, and two new
counters (`Grammar.Ctr.ix2`, `Grammar.Ctr.cur`) hold the second index and the cursor. A round:

| step | what runs | where it ends |
| --- | --- | --- |
| locate | the declared states, dispatched one at a time, the one the index picks out read as the **tagged key** | the scan's `park` |
| scan | the table scan with the **checked edge's obligation list** as the table | the round's verdict, flag = how many of them are that state |
| verdict | a miss advances the state index; a hit normalises the flag to one tick and runs the compare | the compare traversal |
| compare | the fields again, the edges it skips, the checked edge, and its obligation list walked with the **cursor** as the countdown | the obligation at the cursor, compared with the key |
| advance | the cursor and the state index, or a rejection | the next round |

When the declared states are exhausted the same compare traversal runs with a **clear flag**,
which is how the tee tells the two apart: a hit must find an obligation to compare, while the
round that ends an edge must find the list exhausted *and* the countdown even
(`Table.emptyContOn`). Then the edges' remaining count on `c0` says whether another edge
follows or the pass hands over.

### Two reusable operations

Both are framed over the round's three indices — the table scan's counter base is arbitrary,
which is what lets it be called from inside a nested walk:

* **`Thms.b_scan`** — a table scan whose table is *one edge's* obligation list. The prelude
  copies the edge index onto the skip countdown and walks the fields, so **which** table is
  scanned depends on the round; the key comes back intact and the encoding comes back whole.
* **`Thms.c_hit`** — the **lockstep compare**: with the key tallied, the machine reads the
  obligation **at the cursor** and the flag says whether it is the key, index and tag. The
  comparison itself is the existing pipeline on a one-item table, so no new scan was needed.

A deduplication pass is the second operation called at *two* cursors instead of one.

### Site copies, not a second machine

Adding `Sweep.s7` and `Sweep.s8` gives the pass two fresh copies of every field site, which is
what the two nested walks need: `s7` carries the locate traversal and the membership scan,
`s8` the compare traversal. A sweep tag is a **site-indexing device**, not a pass: these two
are one pass.

## What it costs

```
cnRound L = 4 * (L * (2 * L + 3)) + (L + 1) * (10 * L + 44) + (70 * L + 110)
cnSweep L = (L + 1) * (L + 1) * cnRound L           -- a round per state per edge
clBound L = 6 * clSweep L + cnSweep L + (10 * L + 20)
```

Uniform, explicit and **quartic** in the input length for arbitrary bits: a round re-reads the
encoding twice and scans once, and there is a round per declared state per edge. The actual
runs are far smaller — see below.

## Computed

[`Examples`](../../../Silmaril/Computability/Pds/Clause/Examples.lean) runs the real `Turing.TM2`
step function in the kernel on `Encode.encQuery` encodings. The 120-bit query every pass accepts
now takes **8666** transitions (an 8667th is unavailable), with the encoding intact on the input
stack; the six membership rejections are unchanged — 792, 4496, 5575, 5925, 5931, and 48 and 144
for syntax — because the new pass runs last.

The canonicality examples are a query with two declared auxiliary states and one edge:

| query | obligation list | declared states | verdict | transitions |
| --- | --- | --- | --- | --- |
| `q7` | `[inr 0, inr 1]` | `[inl 1, inr 0, inr 1]` | **accepted** (canonical) | 4492 |
| `q8` | `[inr 1, inr 0]` | the same | rejected: **wrong order** | 3474 |
| `q9` | `[inr 0]` | `[inl 1, inr 0, inr 0]` | rejected: **one too few** | 3159 |
| `q10` | `[inr 0, inr 0]` | the same | **accepted** (canonical repetition) | 4280 |
| `q11` | `[inr 0, inr 0, inr 0]` | the same | rejected: **one too many** | 4915 |
| `q12` | — (no edges) | none declared | **accepted** (nothing to check) | 352 |

`q8` and `q9` are the cases the earlier passes cannot see: both satisfy the edge clause — every
obligation declared and auxiliary — and `q9`'s list is even in the declared order and
duplicate-free. The rejections also differ in *where* they halt: a cursor that disagrees with
the obligation it stands on halts in `reject` (the compare's verdict), while a cursor that
stops short or overruns halts at the compare traversal's own reject label.

## What remains

1. ~~**Edge deduplication**~~ (`q.edges.Nodup`): since **decided**, by
   [the deduplication pass](pds-dedup.md) — which compares the obligation lists through the
   declared states rather than at two cursors, because canonicality makes that faithful.
2. **`q.final.all (· ∈ q.states)`** and the **queried root** (`queryState.isLeft` and in
   scope): this topic's shape, each needing a traversal copy that reaches field 5 or 6.
3. **The solver.** Nothing here saturates anything.

**No validation claim, no machine reachability claim, no complexity-class claim.** With this
pass, `Checker.valid`'s rules conjunct and *all four* of `edgeOk`'s conjuncts are decided by a
verified machine with an explicit polynomial bound; `edges.Nodup` followed in
[the next slice](pds-dedup.md), and the final states and the queried root are still not
decided.

## The edges' conjunct, in full

```lean
edgesOk_iff : (edgeClause q && canonClause q) = q.edges.all (Checker.edgeOk q.states q.letters)
```

With canonicality decided, the machine decides `Checker.valid`'s **whole** edges conjunct: the
obligations' scope the membership clause tests is implied by canonicality (`canon_subset`), and
its tag test **is** `Checker.edgeNoRoot`. So of `Checker.valid`'s six conjuncts, the rules' and
the edges' are decided and `edges.Nodup`, the final states' scope and the queried root's two
conditions are not. [Deduplication](pds-dedup.md) decides the first of those and
[the validator slice](pds-validator.md) the rest.
