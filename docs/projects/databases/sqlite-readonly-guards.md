# Read-only query guards for SQLite 3.54.1

[Definitions](../../../Silmaril/Semantics/SQLite/ReadOnly/Defs.lean) ·
[Fixed profile](../../../Silmaril/Semantics/SQLite/ReadOnly/Fixed.lean) ·
[Theorems](../../../Silmaril/Semantics/SQLite/ReadOnly/Thms.lean) ·
[Examples](../../../Silmaril/Semantics/SQLite/ReadOnly/Checks.lean)

`Silmaril.SQLite.ReadOnly.Fixed.success` restricts an existing evaluator to
completed SELECT answers under a project policy. The theorems concern this
relation. They establish neither native enforcement nor the safety of an
arbitrary database file.

## What gets smaller

In `F → Q → R → Prop`, `F` is the file snapshot, `Q` carries SQL, bindings and
explicit query inputs, and `R` is the whole answer in the chosen observation
model. Supply the function environment separately. Each restriction keeps
the same snapshot, query and result.

* `guarded_subset`, `guarded_inter` and `guarded_twice` show that applying
  both guards intersects their successful answers. Passing a guard cannot
  establish SQL success.
* `withLimits` compares fixed measurements to optional inclusive upper
  bounds. `none` omits one bound, `some 0` enforces zero, and `unlimited`
  gives back the original relation. A row cap rejects an oversized answer
  in full. SQL [LIMIT and OFFSET](https://www.sqlite.org/lang_select.html#the_limit_clause)
  select which rows constitute the answer and belong inside the evaluator.
* `withIntegrity` uses cumulative evidence on that snapshot. The four levels
  are none, quick, quick plus integrity, and all three including foreign keys.
  The fixed profile chooses quick. Require completion and exactly one
  `ok` row for each whole-database [quick_check](https://www.sqlite.org/pragma.html#pragma_quick_check)
  and [integrity_check](https://www.sqlite.org/pragma.html#pragma_integrity_check),
  and completion with zero rows for [foreign_key_check](https://www.sqlite.org/pragma.html#pragma_foreign_key_check).
  Quick skips UNIQUE and index-content checks. Integrity omits foreign keys.
  No implication between independent check results is assumed.
* `restricted_mono` combines tighter caps, higher evidence requirements
  and a smaller environment. `Restricts` preserves every retained meaning.
  `withFunctions` requires all resolved keys to be present. The adapter
  owes `LocalOn`, proving that agreement on the footprint preserves each
  whole answer. It must also establish that resolution covers every call
  and effect, even when the answer alone cannot reveal an omitted effect.

## Observation interface

The [compatibility examples](../../../Silmaril/Semantics/SQLite/ReadOnly/Checks.lean)
use the existing [QueryRel](../../../Silmaril/Semantics/Relational/Query/Defs.lean)
directly. For `run : QueryRel F (AST × Inputs) Full`, supply
`view : Full → Option Answer`. Then `projectSuccess run view f (ast, inputs) r`
is exactly `run.observe view f (ast, inputs) (some r)`. This keeps the full
outcome relation available for separate error or safety reasoning. Map parse
failures, SQL and I/O errors, rejections, prefixes and aborts to `none`.
A successful empty answer still maps to `some`. Guard inclusion gives both
`QueryRel.Refines` and the pointwise order on these successful observations.

### Intended integration with the observation foundation

The policy builds independently. Once the observation header is available,
`Silmaril.SQLite.Relational.Ext F Q R` accepts these relations directly.
Reindex the run and its policy along the same maps from new representations
to old ones. Success projection commutes with this change of inputs.

```lean
module

import Silmaril.Semantics.SQLite.Relational.Observation.Thms
import Silmaril.Semantics.SQLite.ReadOnly.Thms

open Silmaril.SQLite.Relational (Ext)
open Silmaril.SQLite.ReadOnly (guarded projectSuccess)

example {F F' Q Q' Full Answer : Type*} (file : F' → F) (query : Q' → Q)
    (run : Ext F Q Full) (view : Full → Option Answer) (policy : Ext F Q Answer) :
    Ext.reindex file query (guarded (projectSuccess run view) policy) =
      guarded (projectSuccess (Ext.reindex file query run) view)
        (Ext.reindex file query policy) := rfl
```

For admitted SQL and bindings, use `query := Prod.map (Ext.parsed parse) id`.
The independent check expands this definition with a total map on admitted
inputs. A byte-length policy on raw SQL must be checked on the original
source if parsing loses that information.

Keep column labels in order, including duplicates. With no sufficient
ordering contract, use a row multiset to preserve multiplicity and forget
permutations. Compare lists only when the contract fixes the relevant order,
including ties. The example uses [StreamResult and ResultRows](../../../Silmaril/Semantics/Relational/Query/Result.lean)
and requires no particular SELECT syntax or evaluator.

Use `completed` only for runs whose `.done` means the entire operation
succeeded. In SQLite, drain [sqlite3_step](https://www.sqlite.org/c3ref/step.html)
through SQLITE_DONE. Rejection, a row prefix, cancellation and errors supply
no such evidence. For nondeterministic costs, retain the execution witness
until all guards have been checked together. The theorem holds measurements
fixed. Comparing evaluators with different fuel, plans or callback schedules
needs a separate success-preservation proof. A bound on VM program size,
a safe prefix or successful preflight gives no positive answer by itself.

## Source and configuration

All SQLite links below refer to the paths in the official
[3.54.1 documentation archive](https://www.sqlite.org/2026/sqlite-doc-3540100.zip)
(SHA-256 `e9f634ac28a4c7b48f5c389e4b08c039654ec1487512092b330ccfcfdc0816e0`).
Its [security.html](https://www.sqlite.org/security.html) matches the live
page checked for this profile, updated 2026-07-10 16:44:46Z, SHA-256
`b9034bba326f3984cf9e8d018445d9b2551c2f19141e1ae807cb56d1da881ebd`.
The fixture uses the [tracked amalgamation](../../../corpus/sqlite/upstream.sha256)
with `SQLITE_THREADSAFE=1`, version number 3054001. A shell, another build
or a different registration set needs its own checks.

| SQLite guidance | Fixed choices and host obligations |
|---|---|
| [§1.1, untrusted SQL](https://www.sqlite.org/security.html#untrusted_sql_inputs) | Enable [DEFENSIVE](https://www.sqlite.org/c3ref/c_dbconfig_defensive.html#sqlitedbconfigdefensive), reduce limits and install an authorizer. Defensive mode alone permits writes. |
| [§1.2, untrusted files](https://www.sqlite.org/security.html#untrusted_sqlite_database_files) | Immediately turn [trusted schema](https://www.sqlite.org/pragma.html#pragma_trusted_schema) off. Disable [triggers](https://www.sqlite.org/c3ref/c_dbconfig_defensive.html#sqlitedbconfigenabletrigger) and [views](https://www.sqlite.org/c3ref/c_dbconfig_defensive.html#sqlitedbconfigenableview). Exclude TEMP objects separately. Run quick_check as the first SQL, reject errors, then enable [cell_size_check](https://www.sqlite.org/pragma.html#pragma_cell_size_check). Set [mmap defaults and maximum](https://www.sqlite.org/c3ref/c_config_covering_index_scan.html#sqliteconfigmmapsize) to zero before initialization and verify [mmap_size](https://www.sqlite.org/pragma.html#pragma_mmap_size). |
| Additional project restrictions | Use a fresh [read-only connection](https://www.sqlite.org/c3ref/open.html) with [query_only](https://www.sqlite.org/pragma.html#pragma_query_only) on. Disable [extension loading](https://www.sqlite.org/c3ref/c_dbconfig_defensive.html#sqlitedbconfigenableloadextension), [ATTACH write](https://www.sqlite.org/c3ref/c_dbconfig_defensive.html#sqlitedbconfigenableattachwrite) and [creation](https://www.sqlite.org/c3ref/c_dbconfig_defensive.html#sqlitedbconfigenableattachcreate). Deny ATTACH and all user PRAGMAs. Query-only still permits operations such as COMMIT. |

`securityCap` transcribes all 13 **suggested** high-security values in §1.1.
Use the [3.54.1 categories and units](https://www.sqlite.org/c3ref/c_limit_attached.html)
(`ATTACHED` for the page's ATTACH). The table gives no proposed caps for
worker threads or trigger steps. Use the suggested column independently of
the defaults, which vary by [version and build](https://www.sqlite.org/limits.html).
[sqlite3_limit](https://www.sqlite.org/c3ref/limit.html) returns the previous
value and can clip a request. Read each back with -1. The fixed profile checks
those settings separately from measurements, which must cover preparation
and execution, including intermediate values. The AST alone cannot yield
SQL bytes, parser stack depth, allocated VM operations or runtime row sizes.

The host owns time, stack and memory policy. SQLite suggests a
[progress handler](https://www.sqlite.org/c3ref/progress_handler.html) or
[interrupt](https://www.sqlite.org/c3ref/interrupt.html), a measured
[process-wide hard heap limit](https://www.sqlite.org/c3ref/hard_heap_limit64.html),
and considering [allocation](https://www.sqlite.org/compile.html#max_allocation_size)
and [printf precision](https://www.sqlite.org/compile.html#printf_precision_limit)
limits or a [fixed embedded heap](https://www.sqlite.org/compile.html#enable_memsys5).
The model provides no wall-clock or heap guarantee. Progress intervals are approximate.

## Project function policy

SQLite supplies **no official function allowlist** in this guidance.
[DETERMINISTIC, INNOCUOUS and DIRECTONLY](https://www.sqlite.org/c3ref/c_deterministic.html)
have distinct meanings. For instance, random is innocuous and nondeterministic.
Trusted-schema restrictions do not authorize direct calls.

| Canonical signature | Partial Lean meaning on ordinary SQL values |
|---|---|
| [typeof/1](https://www.sqlite.org/lang_corefunc.html#typeof) | Return the storage class name as UTF-8 text. |
| [length/1](https://www.sqlite.org/lang_corefunc.html#length) | NULL propagates. Count blob bytes or well-formed UTF-8 code points up to the first NUL. Exclude numeric formatting and UTF-16. |
| [ifnull/2](https://www.sqlite.org/lang_corefunc.html#ifnull) | Evaluate the second argument only when the first yields SQL NULL. Resolve calls in both argument subtrees before evaluation. |

See the [pinned registrations](../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L137684)
and [function_list](https://www.sqlite.org/pragma.html#pragma_function_list).
Missing coverage yields no success. Deny all other signatures, including
time, randomness, connection state, build introspection, file access and
extension loading, pending explicit models. Reject application overrides,
custom collations, virtual tables, schema expressions, views and triggers.
Use a trusted VFS and isolated stable snapshot, known ordinary tables,
no auto-extensions or concurrent connection changes, and keep trusted
setup separate from the single untrusted statement. Bind evidence to that
snapshot, invalidating it on change.

The [authorizer](https://www.sqlite.org/c3ref/set_authorizer.html) runs at
prepare and possible reprepare. Keep it installed through stepping, allow
only SELECT, approved main-table reads and known function names, and return
DENY on other actions. IGNORE can change results. The
[action codes](https://www.sqlite.org/c3ref/c_alter_table.html) provide
a function name without arity. Independently resolve and canonicalize
names, arities, origins, implicit calls and all unsupported features into
`Audit.actions`. Reject unknowns. The Lean model consumes this audit and
does not derive it from SQL bytes or prove the resolver or native callbacks correct.

## Reproduce

```sh
lake build --wfail +Silmaril.Semantics.SQLite.ReadOnly.Checks
tests/sqlite-readonly/check.sh
```

The [native fixture](../../../tests/sqlite-readonly/profile.c) checks settings,
signatures, scalar samples, all three clean integrity results, the host
parameter boundary, authorization and interruption on a tiny known database.
These are finite observations. The fixture does not accept arbitrary SQL.
