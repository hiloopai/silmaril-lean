# Work-stack machinery, and a validator for the query-root scope

[The grammar compiler](pds-grammar-compiler.md) reads the encoded query and hands over a known
configuration. Checking anything **semantic** about what was read needs machine-level work the
decoder never had to do: moving tallies between stacks, comparing serialized indices, and
scanning a declared list for a key. This topic builds that machinery — the operations a
saturation machine will need too — and uses it in a real validator for one conjunct of
[the encoded checker's](pds-encoded-checker.md) `valid`.

[`Work.Defs`](../../../Silmaril/Computability/Pds/Work/Defs.lean) ·
[`Thms`](../../../Silmaril/Computability/Pds/Work/Thms.lean) ·
[`Examples`](../../../Silmaril/Computability/Pds/Work/Examples.lean)

## The operations

Each is a statement builder over an arbitrary label type, with an **exact transition count**
and a **frame**: the stacks named in the statement are the only ones that change.

| | |
| --- | --- |
| `copy_run` | `copyStmt src dst` moves `n` ticks onto another counter in exactly `n + 1` transitions, emptying the source |
| `dup_run` | `dupStmt src d₁ d₂` moves them onto **two** counters at once — how a key survives being compared |
| `clear_run` | `clearStmt d` empties a counter in `n + 1` |
| `eq_run_eq`, `eq_run_ne` | `eqStmt a b` pops two counters in lockstep: equal heights consume both and branch one way in `n + 1`, a mismatch branches the other way within `min + 1`, leaving both no higher than they started |
| `restore_run` | `restoreStmt` moves the echoed output back onto the input stack **in its original order**, in exactly `\|out\| + 1` |
| `stateTally_run` | reading `Encode.encState x` from the input leaves its **index** on one counter and its **tag** on another, in exactly `2 · index + 4` transitions, with the bits echoed and the suffix unread |
| `stateTally_fail` | a malformed serialized state rejects within `\|bits\| + 4` |

Equality of serialized indices **respects the tag**: `eqStmt` is used twice, once on the index
tallies and once on the tag tallies, and `sum_eq_of` closes the loop — equal index and equal
tag means the same `Nat ⊕ Nat`.

The counter family was extended for this (`Ctr` now carries `key`, `keyTag`, `item`,
`itemTag`, `aux`, `auxTag`, `bak`, `bakTag`, `flag` beside the grammar's three nesting
counters); every grammar theorem is unchanged, because the compiler's side conditions are
`decide`-checked per field.

## The validator

`scopeProgram` decides, on bits, the conjunct **"the queried state is one of the declared
states"** for input of the shape `Encode.encState x ++ Encode.encListWith Encode.encState ss`:

1. the key is read with the tallying state field — its index lands on `key`, its tag on
   `keyTag`;
2. the list's length prefix loads counter `c0`, and for each element the machine tallies it
   onto `item`/`itemTag`, **duplicates** the key onto `aux` (to compare) and `bak` (to
   restore), restores the key, compares index and tag, records a match on `flag`, clears the
   leftovers, and returns to the loop;
3. the verdict: accept iff the input is exhausted **and** `flag` is nonempty.

```lean
theorem scopeReader_decides (bs : List Bool) :
    ∃ j c, j ≤ scopeBound bs.length ∧
      runSteps scopeProgram j (cfg .start WLbl.kt1 bs [] noCtr) = some c ∧
      Halted scopeProgram c ∧ (accepts c = true ↔ scopeOk bs = true)
```

Both directions, on **every** bit string, with `scopeBound L = (L + 2) * (10 * L + 44)` — a
**quadratic** bound in the input length, which is what a scan-per-item costs. The supporting
theorems are `item_run` (one iteration: the flag grows exactly when the item *is* the key),
`scan_run` (the pass, with the key preserved across every comparison and the matches counted)
and `scan_fail`.

**The two rejections are different events.** A malformed encoding halts **inside a field** —
`stateTally_fail` or `scan_fail` or the length prefix — while a well-formed but out-of-scope
input runs the whole scan and halts **at the verdict**. `Examples` exhibits both: a truncated
encoding rejects after 8 transitions, while `inr 1` against `[inl 1, inl 0]` runs all 56 and
rejects at the end. That is the distinction between *syntactic decoding* and *semantic
validation*, visible in the machine.

## Linking the decoder to a second traversal

```lean
theorem query_restore (hM : Grammar.ReadsQuery M)
    (hdone : M Grammar.QLbl.done = restoreStmt Grammar.QLbl.done cont)
    (h : Grammar.specQuery bs = some (t, [])) :
    RunsTo M (Grammar.costQueryB t + (bs.length + 1))
      (cfg .start (Grammar.QLbl.lst .states .l1) bs [] noCtr) (cfg .start cont bs [] noCtr)
```

This is a real `FinTM2` continuation, not a Lean function called from outside: a machine that
reads the query exactly as [the compiler's](pds-grammar-compiler.md) program does, and runs
`restoreStmt` **at the decoder's finish label**, reaches `cont` with the encoding back on the
input stack in its original order, the output stack empty and every counter empty — the entry
configuration a validating traversal needs, reached in `costQueryB t + |bits| + 1`
transitions.

## What is implemented, and what is not

**Implemented.** The seven work-stack operations above, with exact counts and frames; the
tallying state field and its failure; the per-item comparison pipeline; the membership scan
with its invariant (`flag` counts exactly the matches) and bound; the root-scope validator
with its iff on all bit strings, its quadratic bound, and the malformed/invalid distinction;
and the decoder's restore continuation.

**Not implemented.**

1. **The rest of `Checker.valid`.** `edgeChecks` (edges deduplicated, each edge's source,
   letter and obligation list in scope, each obligation list canonical) and `rulesChecks`
   (each rule's source and popped symbol declared) are *the same machinery applied per item of
   a nested list*, but none of them is built here. Pairwise deduplication additionally needs a
   nested scan. [The table scan](pds-table-scan.md) takes the first of them: the counter
   states here were generalized over an arbitrary base, which is what lets the scan be called
   from a field loop that keeps its own index, and a rescanning round loop then decides that
   every rule's source state is declared.
2. ~~**The validator's conjunct is checked on its own input shape**~~ — done in
   [the integration](pds-integrate.md), by a cheaper route than the key-extraction stage this
   topic sketched: the decoder is **teed** at the queried state's two labels, and the scan
   machinery here was generalized to a `ScanSite`/`ScanOk` interface so the same loop runs
   inside the decoder's own machine.
3. **The solver.** Nothing here saturates anything. The machinery is chosen to be what a
   saturation machine will need (copying tallies, comparing indices, scanning sets), but no
   reachability computation is attempted.

**No complexity-class claim and no machine reachability claim.** One conjunct is decided by a
verified machine with a quadratic bound; that is all.

## Kept separate

Classical and generalized APDA normalization, conjunctive grammars and the
pushdown-to-grammar reverse are untouched.
