# NULL diagnostics for a clustered primary tree

[Diagnostic.check](Defs.lean) is an opt-in observation on
`b : Schema.Clustered.Binding s`. First use the existing
`WholeImage.read file limits` and `Schema.Clustered.bind s` on a closed
main image. The [binding][binding] requires a single catalog object
with this exact declaration shape, allowing different validated names.

```sql
CREATE TABLE "t"("a" INTEGER, "v" INT, "b" INT, PRIMARY KEY("b", "a")) STRICT, WITHOUT ROWID
```

Use `Integrity.Clustered.Diagnostic.check b .full .unlimited` for the
complete diagnostic trace. The return type is
`Except Integrity.Clustered.Stop Integrity.Report.View`. No existing
consumer calls this function. The [strict checker](../README.md) continues
to return `.error .projection` on a NULL primary term. Its empty full
verdict and evidence requirements are unchanged.

## What the observation covers

[record_iff, terms_iff and raw_pair](Thms.lean) tie the terms to every
index record in the same assembly, in traversal order. A record must
begin with header size 4 and decode to exactly three INTEGER/NULL
fields. This keeps the serial types in single bytes, as read by the
pinned comparator. The primary slots are (b,a). The tail v can be NULL
without error. `Terms` retains absent operands and does not supply
typed primary keys.

The physical and declaration checks must succeed before the call.
Any record outside the diagnostic profile stops the entire observation,
even if earlier errors would have filled the requested budget. Reserved
serial types, long headers, other widths, REAL (including NaN), TEXT
and BLOB have no fallback. There is no new physical error formatter,
reader, resolver, replay path or admission rule.

## Pinned schedule

[SQLite 3.54.1][source] [initializes the saved key][initial] to NULL.
The sole primary index is the table itself. There are no separate
count or membership violations for this declaration.

1. Full executes [IdxGT and IsNull][order]. The current pair must
   strictly exceed the previous pair unless the **previous b is NULL**.
   That guard handles the first row and also suppresses order errors
   after a damaged leading term. A previous NULL in a alone does not
   suppress the test. The saved pair advances after each comparison
   if checking continues.
2. Both modes run the [column checks][columns] in declaration order.
   Report a missing a before a missing b, even though b is stored first.
   Continue with the next record, including interior records.
3. Each [result row][limit] consumes one error slot. A cap can split
   the diagnostics of a single record.

[IdxGT][idxgt] uses two fields with default result −1 for equality.
[Integer comparison][integer] uses signed 64-bit values. [NULL comparison
and sort flags][null] put NULL below every integer under this ascending
layout. Equal leading terms defer to the second term. `scalar_order`,
`pair_lt` and `order_iff` specify the restricted comparator and the
separate previous-b guard.

| Second row after (b,a) = (0,0) | Full messages in order | Quick messages in order |
|---|---|---|
| (NULL,1) | order, NULL b | NULL b |
| (0,NULL) | order, NULL a | NULL a |
| (NULL,NULL) | order, NULL a, NULL b | NULL a, NULL b |

Here order means `row not in PRIMARY KEY order for t`, and NULL a
means `NULL value in t.a`. At limit 1 the first two cases have identical
full observations even with exact totals. Their quick observations
differ. See `limited_full_loses_column`.

## Checked laws

- `phases` splits the full trace at any record, with the preceding
  record as comparison state. `quick_step` retains only column
  diagnostics. `trace_bound` gives at most three issues per assembled
  entry. The scan recurses over a finite list.
- Given `terms? b = some ts`, `strict_iff` characterizes strict
  projection as exact embeddings of typed rows. `agrees` identifies
  both reports at every profile and budget when both projections succeed.
  `null_key` proves the strict stop and a nonempty visible diagnostic
  prefix for any NULL primary term. `pass_iff` requires both successful
  diagnostic projection and the original strict validity predicate.
- `recover` computes either profile and budget from complete full, with
  errors preserved. `limited_eq_cap`, `recap` and `unlimited_refines`
  preserve totals within one profile and take ordered prefixes using
  the effective limit. Zero selects 100. Unlimited removes only the
  error cap. It cannot recover a missing snapshot or bypass a stop.

## Reproduce

```sh
lake build --wfail +Silmaril.Formats.Sqlite.Integrity.Clustered.Diagnostic.Thms sqlite-clustered-null-regression
python3 -I tests/formats/sqlite-clustered-null/check.py
```

The [test][tests] verifies the pinned shell, library and source ID.
It recreates the three hashed NULL controls from the strict suite,
checks all 64 NULL placements on a three-row leaf, and exercises signed
extremes, equal and decreasing pairs. For two 960-row, three-level
images, the original assembly supplies the edit sites. The tests cover
both primary terms at interior ordinals 420 (root 2) and 918 (mapped
root 3), their leaf neighbors, and the first and last rows.

On the long controls, full has 239 issues and quick has 120. Full limits
100 and 101 split the order and NULL messages at ordinal 51. The suite
compares exact SQLite rows at default, 0–8, the largest signed limit
and, for long reports, 99–101 and the saturation boundary. The largest
signed limit covers the complete trace on these fixtures only. Ordinals,
totals and truncation are additional model information. Finite agreement
does not prove equivalence to SQLite.

[binding]: ../../../Schema/Clustered/README.md
[source]: https://sqlite.org/src/info/555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76
[initial]: ../../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L147113-L147172
[order]: ../../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L147203-L147221
[columns]: ../../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L147233-L147352
[limit]: ../../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L145701-L145708
[idxgt]: ../../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L103273-L103342
[integer]: ../../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L92227-L92253
[null]: ../../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L92346-L92396
[tests]: ../../../../../../tests/formats/sqlite-clustered-null/check.py
