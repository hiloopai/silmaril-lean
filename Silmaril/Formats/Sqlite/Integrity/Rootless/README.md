# SQLite integrity with views and triggers

This opt-in API covers whole main database snapshots. The
[existing whole-image API](../WholeImage/README.md) still refuses
rootless catalogs. VACUUM, live writes and foreign-key checks are unchanged.

## Two results from the same source

Names below are relative to `Silmaril.Formats.Sqlite.Integrity.Rootless`.
See [strict admission](Defs.lean), [diagnostics](Reference.lean) and
[proofs](Thms.lean).

| Call | Meaning |
|---|---|
| `prepare file limits` | Read the entire catalog, retain the cells and assemble each stored object. A `Source` alone gives no ownership verdict. |
| `source.ownership` | Check the complete partition and applicable pointer map. Does not depend on the SQL interpretation or the diagnostic root vector. |
| `inspect schema source` | Require ownership and interpret the catalog. The resulting `Checked` carries a logical trace that may contain errors. |
| `run schema file profile budget limits` | Strict one-shot observation. Only `.ok ⟨[], 0⟩` passes. Use `.full .unlimited` for all full obligations. |
| `Reference.trace schema source` | Derive a reference root vector and ordered findings even when strict ownership fails. |
| `Reference.run schema file profile budget limits` | Return visible diagnostic atoms. Apply `Reference.rows` to a successful result to obtain SQL strings. **An empty list confers no ownership guarantee.** |

Both namespaces have a `scan` that prepares the file and returns the
uncapped result. To share traversal between the two paths, prepare once
and pass the source to `inspect` and `Reference.trace`. For multiple
observations use `Report.observe p b c.logical.trace` or
`Reference.observe p b t`, respectively. Reader limits stay fixed.

## Strict obligations

Every page-1 catalog row either names a stored root or describes a
zero-root view or trigger with nonempty name and SQL. A view must name
itself as owner. Unknown kinds, rootless tables and positive-root views
are refused. Physical preparation can retain automatic index rows with
NULL SQL, which logical interpretation declines.

`Source.claim_roots` gives the exact ordered root sequence, including
multiplicities, as page 1 followed by the catalog's stored roots.
`Source.omitted` characterizes every skipped cell. `Source.insert_rootless`
preserves the claim root sequence given two prepared catalogs differing
by one storage-free row. The schema tree itself can change size, so the
page sets and ownership must be checked separately on each image.

`Checked.exact` requires all nonreserved pages exactly once, including
freelist and overflow pages. On auto-vacuum images `Checked.mapped`
requires the complete map including child and overflow parents.
`Checked.largest` and `Checked.catalog_root_mapped` tie the largest root
and each root entry directly to the decoded catalog. The existing
[readers, layout checks and finite traversal bounds](../WholeImage/README.md#evidence-and-trust-boundary)
apply. These proofs are relative to the shared executable readers.

`Schema.stored` supplies the trusted interpretation of tables, indexes,
column names and CHECK constraints. `Schema.accepts` must validate the
entire rootless declaration and defaults to false. No view query or
trigger body is executed. Names must be distinct under ASCII folding,
and a trigger must name a stored table. There can be at most three user
tables and views combined. Stored objects use
`WholeImage.materializeObjects` and the same quick/full audits as
`WholeImage.inspect`. The [logical restrictions](../WholeImage/README.md#evidence-and-trust-boundary)
still apply. No conclusion about general SQL, VACUUM equivalence,
`Integrated.FullSpec` or the safety of writing an image follows.

## SQLite 3.54.1 diagnostics

The [pragma generator](../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L147074)
includes a view in the table hash with root zero. Triggers add no slot.
For a fresh small catalog we reverse the relations, group each index
with its table, and append page 1. This projection allows at most one
explicit index per table and verifies that the nonzero slots permute
the strict claim roots.

The [partial-check marker](../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L83953)
is the first root after the count word. A leading zero suppresses
[largest-root, root map and unused-page checks](../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L84005).
The [right-child check](../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L83728)
still runs. For the FULL and INCREMENTAL fixtures the main vectors
measured by `EXPLAIN` give these results.

| Vector | Root marked free | Wrong right-child parent | Strict ownership |
|---|---|---|---|
| `[6,5,3,4,1]` | Reported | Reported | Reject either |
| `[6,5,0,3,4,1]` | Reported | Reported | Reject either |
| `[0,6,5,3,4,1]` | Hidden | Reported | Reject either |

Findings are ordered by largest root, each tree's root then direct
rightmost child in pragma order, unused pages in ascending order, then
logical issues. The pre-projection trace retains the global findings.
Overlapping claims, undecodable entries, other child mismatches,
freelist or overflow map errors, and unmodeled declarations or layouts
stop the projection, even if SQLite would skip a check. In particular,
this API does not emulate SQLite's partial freelist traversal.

## Limits and information

1. The strict `pass_iff` requires a checked scan and
   `WholeImage.Logical`. `pass_budget` preserves a pass in both
   directions for one profile. `full_implies_quick` works across
   budgets. `ownership_stop` propagates a strict refusal for every
   profile and limit. `prepare_stop` propagates preparation failures,
   including reader exhaustion, through both APIs.
2. `Reference.unlimited_iff` gives exact atom membership after global
   suppression and profile selection. `Reference.empty_budget` preserves
   successful diagnostic emptiness in both directions for a fixed profile.
   `Reference.leading_zero_hides_root` exhibits the loss at every limit.
   Unlimited removes the count bound only.
3. Each API's `recover` reconstructs its observations from its own
   unlimited full result, including stops. Each `recap` goes from larger
   to smaller **effective** counts in the same profile. Zero selects 100.
   `Reference.limited_prefix`, `unlimited_prefix` and `saturates`
   describe ordered atoms. `quick_sublist` applies before capping.
   A full limit of one can show a missing index entry while quick shows
   a later CHECK failure.
4. Rendering combines physical atoms into a single multiline SQL row.
   Increasing the limit can extend that row, so the prefix law does
   not apply to SQL rows. No implication from SQLite's `ok` to strict
   validity is assumed.

## Reproduction

```sh
lake build --wfail +Silmaril.Formats.Sqlite.Integrity.Rootless.Thms sqlite-whole-image-regression
python3 -I tests/formats/sqlite-whole-image/check.py
make check CHECK_TARGETS='sqlite-whole-image-regression +Silmaril.Formats.Sqlite.Integrity.Rootless.Thms +Silmaril.Formats.Sqlite.Integrity.WholeImage.Thms sqlite-reports-regression +Silmaril.Formats.Sqlite.Integrity.PointerMap.Checks sqlite_vacuum_lean'
```

The [harness](../../../../../tests/formats/sqlite-whole-image/check.py)
pins [fixture bytes](../../../../../tests/formats/sqlite-whole-image/fixtures.sha256),
both ELF hashes and the [SQLite source ID](https://sqlite.org/src/info/555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76).
It compares the vectors and exact ordered rows without normalization on
47 images, including mixed physical/logical negatives. Both pragmas run
without an argument, at 0 through 4 and at 2147483647. The last limit
stands in for unlimited on these finite fixtures. Seven further images
exercise refusals. All 54 exercise independent reader exhaustion. This
evidence leaves universal parity and reader termination outside the proofs.
