# Which integrity observations are prefixes?

For the rowid comparisons below, the **charged issues** at a smaller
effective cap are a prefix of those at a larger cap. The first SQL row
can grow. Recursive calls, returned keys and partial counts can change.
A complete diagnostic stream is useful for projection without predicting
the complete machine state of a shorter run.

[Debit](Defs.lean) is a pure model over an existing [TreeOrder
itinerary](../Defs.lean). It does not read bytes, accept damage, or
authorize logical continuation. The supported `TreeOrder.Observation`
and its interval guard are unchanged.

## Where the cap changes execution

In [SQLite 3.54.1][pin], keep the main schema, root vector, mode and
image fixed. Consider nonempty, uniform rowid trees with readable,
distinct children, valid cell spans and no other physical faults.
Exclude early exits from interrupts, I/O, allocation and string limits.
On this path the comparisons and their context do not branch on the
**magnitude** of a positive budget.

1. [On page entry][entry] zero remaining slots return depth 0 before
   opening the page. The leaf contributes its entire cell count on
   entry. Rowid interior cells contribute nothing.
2. [Compare signed keys][compare] in the right subtree first, then
   each separator and its left subtree, from right to left. The last
   leaf cell permits equality with the inherited bound. Other cells
   require a strict decrease. Each comparison replaces `maxKey`
   with the current key, including after an error.
3. [checkAppendMsg][append] tests for zero, debits one, increments
   `nErr` and appends the current tree/page/cell context and message.
   The cell loop tests `mxErr` before its next iteration. The current
   iteration can still [call a child, write the return key and skip
   coverage][unwind]. Unwinding restores the parent's [context][context].
   At zero, another attempted append cannot charge or print anything.
   The [root loop][roots] saves a possibly partial count and skips
   subsequent roots and the unreferenced-page loop.
4. Each run therefore follows the same signed comparisons **through**
   the last available charge. On a path with only these errors, a
   different unwind after that point cannot change the paid issues.
   This argument excludes other physical producers, progress callbacks
   and malformed records. It does not equate all calls or returns.

[The pragma][pragma] initializes register 1 to `M - 1` for effective
limit `M`. [IntegrityCk][op] passes `M` to the physical checker.
For `k > 0` physical errors it subtracts `k - 1`, leaving `M - k`.
The pragma adds the database header and emits the joined lines in one
[ResultRow][emit]. [IfPos][ifpos] continues with `M - k - 1` only
when `M > k`. Otherwise it halts before reading partial counts.
With zero errors the register is unchanged and the physical row is
skipped. Index counts then precede logical row checks. No debit is
charged for the header or for joining lines.

## Counterexamples from the same controls

The root vector is `[2, 3, 1]`. In `branch-separator`, page 13
contains `[37, 38, 40, 39]` and root 2 cell 8 has separator 37.
The index has 39 entries. Both modes show the following.

| Cap | Signed comparisons in root 2 | Key returned by page 13 | Saved root 2 count | Charged physical issues | SQL rows |
| --- | ---: | ---: | ---: | ---: | --- |
| 1 | 2 | 40 | 4 | 1 | Header and A |
| 2 | 5 | 37 | 4 | 2 | Header, A and B in one row |
| 3 | 49 | 37 | 40 | 2 | Grouped row, then count |
| 4 and complete | 49 | 37 | 40 | 2 | Same as cap 3, then missing in full only |

A is `Tree 2 page 13 cell 2: Rowid 40 out of order`.
B is `Tree 2 page 2 cell 8: Rowid 37 out of order`.
Count is `wrong # of entries in index ix`.
Missing is `row 39 missing from index ix`.
**Cap 1's first SQL row differs from cap 2's first SQL row.**
At cap 2 SQLite calls page 12 with zero slots and returns before
reading it. All physical issues have been reported, yet root 2's
count is incomplete. With separator 35 the second issue moves to
page 12 cell 3, so cap 2 saves a count of 8. With separator 36 the
second issue disappears and the count is visible at cap 2.

In `branch-hidden`, page 13 contains `[38, 37, 39, 40]`.
A completed leaf returns 38. Separator 37 passes the strict comparison
against 38, even though the right leaf contains 37. All SQL rows agree
with `branch-first` (separator 36), including missing ordinal 40 in
full. The complete producer itself misses the range fault. Increasing
the cap cannot establish strict validity. `TreeOrder.walk` still
refuses `branch-hidden`, `branch-separator` and `branch-upper`.

## Relation and proof boundary

```lean
let xs := (Debit.steps root visits).2
let seen := Debit.visited budget xs
let b := Debit.group xs logical mode budget
return (seen, b.atoms, b.render)
```

`steps` computes the complete comparison sequence from the supplied
forward visits. `Step.issue?` tests its signed bound. `cut` stops at
the last paid comparison, including intervening silent comparisons.
It uses raw slots. Only `visited` and `group` normalize public limits
through `Report.effective`. The pure model builds the sequence first.
It does not simulate SQLite's resource use or calls after exhaustion.

[Theorems](Thms.lean) specify the following orders.

- `chained` and `frontier` thread the bound through comparisons
  and split the sequence at the bounded stopping point.
- `paid` equates issues from the cut walk with taking the raw
  budget from the complete issues. `recut` and `cut_mono` order
  comparison lists by prefix. `complete` needs a spare slot for
  a general completion guarantee. `equal_incomplete` shows why.
- `projection` and `render` identify exactly the shared batch
  projection and grouping. `logical_after` requires a complete
  comparison list whenever a logical issue is selected. `atoms_mono`
  takes a prefix of tagged issues **in one mode**. `recover`
  derives either mode and budget from unlimited full.
- `boundary_agreement` reduces successful boundary checks to the
  prior producer. `observed` equates batches at every mode and
  budget on an existing checked observation, including its logical
  tail. For a supplied itinerary alone the logical list is a
  parameter. The relation makes no claim about its validity.

## Reproduction

```sh
lake build --wfail +Silmaril.Formats.Sqlite.Integrity.TreeOrder.Debit.Thms sqlite-owner-report-regression
python3 -I tests/formats/sqlite-owner-report/check.py
python3 -I tests/formats/sqlite-owner-report/trace_debit.py
```

The [stock tests][tests] reuse eight [pinned damaged inputs][hashes],
both modes and limits 0–9, default and unlimited. Zero selects 100.
The shell uses 2147483647 for complete runs on these finite inputs.
The test driver supplies **no logical tail** to the raw projection
on refused inputs. The stock shell supplies their count and row
discriminators. On supported inputs the driver also compares the
complete tagged batch with the existing observation.

The [optional trace][trace] uses `cc` to build a temporary copy of
the hash-pinned amalgamation with stderr probes. It checks the same
SQL rows against the unmodified binary and compares each signed site,
key, incoming bound, equality flag, remaining budget, running count
and final debit. The source build has its own compiler flags. These
are finite comparisons and Lean model proofs, without an equivalence
proof for the C implementation.

[pin]: https://sqlite.org/src/info/555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76
[entry]: ../../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L83647-L83720
[compare]: ../../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L83721-L83779
[append]: ../../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L83392-L83415
[unwind]: ../../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L83791-L83818
[context]: ../../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L83895-L83903
[roots]: ../../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L84026-L84085
[pragma]: ../../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L147035-L147148
[op]: ../../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L103738-L103751
[emit]: ../../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L145701-L145708
[ifpos]: ../../../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L104165-L104175
[tests]: ../../../../../../tests/formats/sqlite-owner-report/check.py
[hashes]: ../../../../../../tests/formats/sqlite-owner-report/fixtures.sha256
[trace]: ../../../../../../tests/formats/sqlite-owner-report/trace_debit.py
