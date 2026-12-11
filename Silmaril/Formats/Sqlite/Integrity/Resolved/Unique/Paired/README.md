# Integrity reports for one bound UNIQUE constraint and one explicit index

`Silmaril.Formats.Sqlite.Integrity.Resolved.Unique.Paired` is an opt-in
consumer of the [declaration bridge](../README.md). Import
[Defs](Defs.lean) for execution or [Thms](Thms.lean) for proofs.
Existing integrity and VACUUM entry points are unchanged.

## Calling the consumer

Use `WholeImage.read file limits`, then `Unique.bind s (some obs)` with
the explicit index's metadata. Preserve errors from both stages. Given
`b : Unique.Binding s (some obs)`, use one of the following calls.

| Call | Result |
|---|---|
| `Paired.inspect b` | `Except WholeImage.Stop (Paired.Checked b)` with the projected table and complete full trace |
| `Paired.run b .full .unlimited` | Complete full `Report.View` or a checker stop |
| `Paired.run b .quick (.limited n)` | Quick projection followed by the diagnostic cap |
| `Paired.run b .full` | Full check with default limit 100 |

Only `.ok ⟨[], 0⟩` passes. Reuse a completed inspection with
`Report.observe p budget c.trace`. Inspections perform all logical work
before capping. Zero selects the default. Unlimited removes only the cap.
The snapshot's existing physical reader limits remain in force.

The binding requires exactly one canonical STRICT rowid table, a single
table-level UNIQUE with omitted conflict policy, and one separately
checked ordinary or UNIQUE index on the same owner. Both keys use
distinct nullable INT or INTEGER terms in ascending BINARY order with
signed rowid locators. An INTEGER PRIMARY KEY rowid alias is optional.
There is no entry point here for a binding without an explicit companion.
Separate PK indexes, REPLACE, coalesced constraints, other catalog
objects and noncanonical declarations are outside this profile.

## Order and provenance

On a successful fresh load of the pinned main schema, SQLite
[parses the owner](../../../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L184798-L184816)
and [creates its implied index](../../../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L131244-L131270)
before the root assignment. The subsequent
[NULL-SQL record](../../../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L148598-L148621)
assigns that root without moving the link. The explicit declaration
[prepends a link](../../../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L131346-L131377).
Neither policy uses REPLACE. Both relative placements after the owner
therefore visit the explicit index first. This is the order of the
[root and count loops](../../../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L147086-L147144)
and the [full checks at each row](../../../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L147379-L147475).

The adapter starts with the already bound automatic pair. `load_order`
equates its schedule to a fold on the original post-owner cells, where
the root assignment leaves the list unchanged. The proof describes link
order after binding. It does not simulate SQLite memory allocation.
`explicit_binding` and `selected` identify both original pairs and
prove that owner selection drops neither. `projection` gives the owner
claim, row projection and positional decoding of both indexes.
`WholeImage.index_binding` and `index_projection` then give their
claims and keys. `same_trace` gives equality of completed traces when
the original declaration and complete owner and index pairs agree.

The [shared report implementation](../../../WholeImage/Report.lean)
supplies `projectTable`, `issues`, `Quick` and `Full`. `row_rules`
identifies the existing STRICT row validator and column names. The row
schema interprets no SQL. The binding carries the original SQL evidence.
The new `Checked` witness ties the projection to this binding because
the existing text-only catalog projection declines SQL NULL.

## Errors and limits

`phases` puts all count diagnostics before the row group.
`projection_stop`, `producer_stop` and `stop` preserve checker
failures at every budget. A disagreement between the empty trace and
either independent predicate returns `.disagreement`. Count, missing
entry and duplicate issues remain diagnostics on completed inspections.

`pass_iff` requires a successful inspection and the profile predicate.
`full_implies_quick` holds across budgets. `recover` derives both
profiles and all budgets from unlimited full, including stops.
`unlimited_refines` and `recap` preserve totals and ordered prefixes
within one profile at ordered effective limits. Quick is a filtered
subsequence of full before capping. In the mixed control, limit 3
exposes a NULL violation in quick and a missing entry in full.

## Reproduction

```sh
lake build --wfail +Silmaril.Formats.Sqlite.Integrity.Resolved.Unique.Paired.Thms sqlite-resolved-regression
python3 -I tests/formats/sqlite-resolved/check.py
make check CHECK_TARGETS='sqlite-resolved-regression +Silmaril.Formats.Sqlite.Integrity.Resolved.Unique.Paired.Thms +Silmaril.Formats.Sqlite.Integrity.Resolved.Unique.Thms sqlite-whole-image-regression +Silmaril.Formats.Sqlite.Integrity.WholeImage.Thms +Silmaril.Formats.Sqlite.Integrity.Rootless.Thms sqlite-reports-regression sqlite_vacuum_lean'
```

The [harness](../../../../../../../tests/formats/sqlite-resolved/check.py)
checks the [snapshot hashes](../../../../../../../tests/formats/sqlite-resolved/fixtures.sha256),
shell and library hashes, and the [SQLite 3.54.1 source ID](https://sqlite.org/src/info/555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76).
It compares 472 ordered SQL results and both main root vectors on 23
images. Eleven pairs move the NULL-SQL row past the explicit declaration
while retaining identical data pages. Another mapped image reverses the
numeric root order. Cases include repeated NULLs, composite keys, two
count errors, stale terms with equal counts, repeated non-NULL keys and
a mixed NOT NULL violation. Two additional bound images exercise
unsupported index shape and STRICT representation stops.

The comparisons use exact SQL rows at default, zero, limits 1 through 7
and 2147483647. The last covers every issue on these fixtures. For a
108-issue full trace the suite also checks 99/100/101 and 107/108/109.
The total and truncation flag are extra Lean observations. These finite
tests do not establish universal SQLite agreement. The proofs rely on
the existing snapshot readers and checked canonical declarations.
