# Logical SQLAR commands

[Spec](../../../Silmaril/Formats/Sqlite/Sqlar/Logical/Spec.lean) relates a
normalized command and its observations to a typed result. The
[reference evaluator](../../../Silmaril/Formats/Sqlite/Sqlar/Logical/Eval.lean)
runs without a database, file access or subprocess. Neither module imports the
other. Both use the [value types and primitive predicates](../../../Silmaril/Formats/Sqlite/Sqlar/Logical/Defs.lean).
The [existing CLI](sqlar.md) and [native reader](sqlar-native.md) are unchanged.

## Inputs and coverage

Both interfaces take the command syntax `q : Request` separately from the
evidence. Execution takes an immutable provider. The relation takes a
consistent world. A complete archive assertion contains the five
[SQLAR columns](https://sqlite.org/sqlar.html) per member, including the exact
stored BLOB, TEXT or NULL. The caller supplies typed values after storage-class
and UTF-8 checks. A missing table or unreadable database is outside this input
domain. Rowids, page layout, unrelated tables and journals have no representation.

| Operation | Standalone | Shell | Logical result or deferred behavior |
|---|---|---|---|
| List | `-l` | `-t` | `listed` contains the selected rows, including metadata for verbose rendering. |
| Extract | `-x` | `-x` | `extracted` contains selected names and a proposed tree of decoded writes. |
| Remove | `-d` | `-r` | `removed` contains deleted rows and the proposed remaining archive. Requires selectors. |
| Create | — | `-c` | Unsupported. Would replace the archive from sources. |
| Insert | Default | `-i` | Unsupported. Would replace matching names from sources. |
| Update | — | `-u` | Unsupported. Would skip sources with unchanged name, mode and mtime. |

All results leave the input observations unchanged. Dry-run list
returns the ordinary listing. Dry-run extract and remove return `preview` with
selected names and no changes. Preview checks selected links for extract and
skips destination freshness. A pure error has no effects.

Standalone uses glob selection. Shell requires a direct match per selector and
uses the descendant test below.
The caller supplies the dialect, glob flag and normalized selectors, including
shell trailing-slash removal. An empty selector list selects all for list and
extract. Verbosity only affects rendering. Argument validation, help, archive
and root paths, no-compress, native routing, stdout and exit codes are outside
the relation. Source traversal and compression choices for additions are deferred.

### Shell selection and Unicode paths

With `q.shell = true`, [`picks`](../../../Silmaril/Formats/Sqlite/Sqlar/Logical/Defs.lean)
models the selector rule in the pinned SQLite 3.54.1
[`arWhereClause`](../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/shell.c#L32246-L32281).
The shell passes the selector's UTF-8 byte length plus one to `substr` on TEXT,
which counts Unicode code points. Lean takes the same number of characters.
For an ordinary literal selector containing a multibyte character, this reads
past the slash into a nonempty descendant. The resulting prefix cannot equal
the selector followed by `/`. Direct equality still works.

For example, `café` (precomposed `é`) has five bytes and four code points.
Taking six characters from `café/leaf` gives `café/l`. **Removing `café`
leaves `café/leaf` in the archive.** The ASCII selector `cafe` selects both
`cafe` and `cafe/é`. The selector's encoding matters even when the child's
name is ASCII.

The [differential fixture](../../../tests/formats/sqlar/Selectors.lean)
creates both directories and a sibling `café2` with the stock shell.
It compares listing and removal, including every surviving row, for those two
selectors, `café/`, the exact path `café/leaf` and the globs `caf?` and
`café/*`. Run `make check CHECK_TARGETS=sqlar-lean` to build the
[hash-pinned shell](../../../tests/formats/sqlar/reference.sh) and run the
comparison. Extraction uses the same predicate. This fixture exercises only
listing and removal.

A prospective Unicode-aware **literal** policy would select
`name == p || name.startsWith (p ++ "/")`. It would include `café/leaf`
and exclude `café2`. This policy needs a separate semantic choice before
defining a success envelope. Relaxing resource limits, even to `unlimited`,
cannot change selection. The fixture illustrates this alternative without
enabling it or deciding glob, normalization or case-folding behavior.

## Observers and semantic worlds

The [stateless typeclass](../../../Silmaril/Formats/Sqlite/Sqlar/Logical/Observer.lean)
can be implemented for any provider type `α`. Its four methods project to
assertions through `facts o`. No method returns a new provider or performs IO.

| Method on `o : α` | Fact asserted |
|---|---|
| `completeArchive? : Option (List Row)` | `some xs` asserts `complete xs`, including every row and stored payload. `some []` asserts an empty archive. Missing or partial reads return `none`. |
| `present : List (String × Node)` | Each pair asserts the node at a path, including its bytes or link target and observed metadata. The list need not enumerate the filesystem. |
| `reserved : String → Bool` | `true` asserts the root is forbidden, for example an archive sidecar. |
| `vacant : String → Bool` | `true` asserts the top-level name was observed absent **and** unreserved. |

A false flag, a missing pair or `none` makes no assertion. **Unknown is
distinct from an observed negative lookup.** A provider with only an archive
prefix cannot advertise that prefix as complete. The world has no facts
for individual archive slots or directory completeness. The `Observations`
instance always supplies its mandatory `archive` as complete and projects
its three evidence lists by membership. `observations_facts` identifies
this projection for every fact.

The [semantic type](../../../Silmaril/Formats/Sqlite/Sqlar/Logical/Facts.lean)
`World` pairs `has : Fact → Prop` with consistency laws. Its facts may be
infinite or undecidable. Complete archive assertions must agree on the
exact row sequence, and two nodes at the same path must agree. A vacant
root excludes reservation and positive observations at or under that root.
These laws concern agreement of facts. A consistent world can describe a
malformed SQLAR archive. `Spec` imports neither the class nor the evaluator.

`Facts.Subset a b` means every fact asserted by `a` is asserted by `b`.
`Facts.Equiv a b` is pointwise iff, equivalent to inclusion in both
directions. `Lawful o w` means `(facts o).Equiv w.has`, including agreement
on which assertions are missing. This is a predicate on a provider and a
particular world. There is no global assumption that all providers are lawful.

The subsets of a **fixed** consistent world form a powerset lattice ordered
by inclusion. Intersection and union give meet and join. The empty set and
the world's facts give bottom and top. Every subset and relative union stays
consistent. Arbitrary worlds can conflict. One may assert vacancy of
`more`, another presence of `more/note`. They have no consistent upper
bound. `Facts.compatible_iff` characterizes existence of such a bound.
`World.join` requires a proof that the union is consistent.

### From member reads to a whole archive

The [indexed adapter](../../../Silmaril/Formats/Sqlite/Sqlar/Logical/Indexed.lean)
takes `completeCount? : Option Nat` and `member? : Nat → Option Row`.
A count of `some n` asserts that slots `[0,n)` exhaust the logical sequence.
Ordinals retain the original ordering and even duplicate names for validation.
They have no connection to SQLite rowids. The adapter requests each slot in
order and stops at the first missing answer. It returns a complete empty
archive for `some 0`. With no count or a missing slot, it makes no complete
archive assertion. This implementation materializes the rows before checking
the SQLAR profile. It provides no streaming or allocation guarantee.

`indexed_complete` proves the precise interpretation.

```lean
facts i (.complete xs) ↔ i.completeCount? = some xs.length ∧
  ∀ j < xs.length, i.member? j = xs[j]?
```

Truth of the exhaustiveness claim is a premise. The adapter cannot infer
it by reading until a lookup fails. `Indexed.Adequate i o` requires count
and slot agreement with the snapshot `o` and the same three destination
evidence lists. Out-of-range answers are irrelevant. `snapshot_adequate`
proves that `Indexed.ofSnapshot o`, backed by an array, meets this premise.
`indexed_facts` gives pointwise equivalence. `indexed_eval` and
`indexed_evalUsing` preserve the entire result, including refusals when
using the same backend.

`ArchiveOnly.mk o` hides the destination evidence of any provider.
`archiveOnly_sub` proves inclusion, and `archiveOnly_strict` proves
strict inclusion when the original provider knew a vacant root.
`archiveOnly_eval` preserves list, remove and previews. Full extraction
may become insufficiently observed after this restriction.

## Evidence for one invocation

List, remove and previews need only the complete logical archive, including
unselected rows. Extraction additionally needs vacancy of each selected
top-level name. An empty selection needs no destination facts. No supported
command needs a source scan or complete directory listing.

For example, extracting `more/note` requires `vacant "more"`. An empty
`present` list or a negative lookup of just `more/note` is insufficient.
Presence of `more/other` blocks extraction. The executable gives occupation
precedence even on inconsistent input. Such an input has no lawful world.

`Stable w.has v` separately relates the world to input views
`v : Fin (steps + 1) → View`. At every step any asserted complete archive
equals the archive in the view. Each positive lookup yields the same node,
and all asserted vacancy and reservation facts hold. An absent top-level
path excludes every path below it. Unobserved paths may vary subject to
these conditions. `stable_consistent` derives consistency from such a
lifetime witness.

This is a specification boundary. Neither consistency nor exact agreement
establishes that a host provides a snapshot or prevents concurrent changes.
Applying a proposal to a host is outside the pure invocation.

## Ordering and extraction

Archive-derived sequences use ascending Lean string order by name. Duplicate
keys and children below non-directories are conflicts. Selection preserves this
order regardless of operand order or overlap. Removal preserves all five values
of every surviving row. Extraction returns just the proposed nodes in this
order, without copying observed paths. The checker compares the entire result.

In the output tree only, `lookupWrite` interprets omitted ancestors as
directories with permissions 0700 and unspecified mtime. Explicit files and directories
retain the low nine mode bits and mtime. Links retain target and mtime with unspecified permissions. Each
selected link must resolve from its parent directly to a selected file via a
safe relative target. Each selected top-level component must be absent, even
as an implicit directory or dangling link, and unreserved.

## Limits and failures

`Limits` assigns each resource an inclusive `some n` or `none` for no
specification cap. `supported` models the adapter's logical limits of 1024
members, 16 MiB total decoded bytes, 4095 UTF-8 bytes per path or link text,
64 components per path and 255 bytes per component. Path bounds apply to
member names, selectors and selected extraction link targets. `nativeListing`
adds the native projection's 16 KiB cap per shorter BLOB. Physical SQLite
admission and native operation availability are separate. `unlimited` removes
all six caps. SQL integer widths, path syntax and link policy still apply.

The first applicable error wins, in the following order.

1. `unsupported` for additions.
2. `insufficientObservations` if the complete archive is unavailable.
3. `limit` if any budget is exceeded. The total charges the sum of positive
   declared sizes over the entire archive before decoding.
4. `invalidMember` for invalid metadata, unsafe names or undecodable payloads,
   even on rows outside the selection.
5. `conflict` for incompatible archive paths, then `badSelector` for invalid
   or required-but-missing selectors.
6. `unsafeLink` for extraction, including preview.
7. For extraction outside preview, `occupied` if any selected root is known
   reserved or present, then `insufficientObservations` if any lacks explicit
   vacancy evidence.

These are logical outcomes with a distinct resource rejection. Report host
failures in an outer result such as `Except HostFailure Result`. A host may
fail after partial installation or commit. The core makes no rollback claim.

## Decompression boundary

Equal-length BLOBs are raw, including empty files. A shorter BLOB must decode
to exactly the declared size. The relation uses the existing
[`fileData`](../../../Silmaril/Formats/Sqlite/Sqlar/Defs.lean) predicate.
The evaluator calls the [Lean zlib decoder](../../../Silmaril/Formats/Compression/Zlib/Basic.lean)
and checks the actual size. The decoder checks framing, trailer and checksum.
No decoded bytes are supplied by the caller.

Both sides depend on this codec primitive. Correspondence does **not** prove
[RFC 1950](https://www.rfc-editor.org/rfc/rfc1950) or
[RFC 1951](https://www.rfc-editor.org/rfc/rfc1951) conformance. A false
declared size can understate actual inflation. The decoder can allocate the
full expansion before rejection. Use trusted fixtures or independently bound
execution when testing untrusted inputs. No profile guarantees bounded memory
or time.

## Algorithm implementations

The [backend dictionary](../../../Silmaril/Formats/Sqlite/Sqlar/Logical/Backend.lean)
is independent of observers. Its only operation is inflation during row
admission. There are no backend calls in `Action` or `perform`. List and
remove keep their original semantics, including validation of unselected
rows. The algorithm does not supply facts about an archive or filesystem.

```lean
Backend.inflate {β : Type} [Backend β] :
  β → Packed → Except Refusal (Option ByteArray)

evalUsing {α : Type} [Observer α] {β : Type} [Backend β] :
  β → Limits → Request → α → Except Refusal Result
```

`Packed` carries stored bytes, the expected decoded length and a proof
that the stored bytes are shorter. `Inflates p raw` requires exact length
and the SQLAR `fileData` relation. The raw equality case is impossible
for a shorter BLOB. This leaves the library zlib relation described above.
`inflateRef_iff` proves that the reference implementation decides this
contract, including malformed input.

| Primitive answer | Obligation of a sound backend |
|---|---|
| `.ok (some raw)` | `Inflates p raw` holds. |
| `.ok none` | No bytes satisfy `Inflates p`. The member is invalid. |
| `.error why` | No decision. Refusal reasons are `unsupported`, `limit` and `failed`. |

`Backend.Sound b` requires every completed verdict to be true.
`Backend.Correct b l` includes soundness and total decisions for every
shorter BLOB whose stored size fits `l .packedBytes`. The domain includes
malformed streams. No completeness requirement applies outside it.
`inflate_iff` gives both directions for every verdict in this domain.

`Reference.leanZlib` is correct for every profile. `Capped.mk b k`
refuses stored inputs larger than `k`, preserving soundness. It is correct
if `b` is correct and the profile admits no larger packed input. For example,
the 17-byte fixture expands to 48 bytes. A backend cap of 17 admits it.
A cap of 16 with the supported profile returns outer `.error .limit`.
A logical packed-byte cap of 16 returns `.ok (.error .limit)` before
inflation. Declaring 47 bytes with sufficient caps returns
`.ok (.error .invalidMember)`. The wrapper limits input size only.

| Command theorem | Premise and conclusion |
|---|---|
| `evalUsing_refines` | Soundness gives the reference result or identifies a member and packed request refused by the backend. |
| `evalUsing_sound` | With soundness and `Lawful o w`, any completed result satisfies `Spec l q w`, including a logical error. |
| `evalUsing_subobserver` | With soundness and fact inclusion in `w`, a successful value satisfies the specification. |
| `evalUsing_preserves` | A sound backend with exact observer agreement realizes a specified success if it handles all packed rows in this invocation's admitted archive. It may refuse elsewhere. |
| `evalUsing_correct` / `evalUsing_iff` | Profile correctness gives exact comparison with `evalWith` and, with lawful observations, both directions of correspondence with `Spec`. |

Check completed candidates against the reference with `checkWith`. Keep
backend refusals separate from logical rejections and host failures. Lifetime
validity remains a separate premise for interpreting any proposed write.

## Comparing successful commands

The optional [profile theorems](../../../Silmaril/Formats/Sqlite/Sqlar/Logical/Profiles.lean)
use the shared [Recognizer.Profile](../../../Silmaril/Prelude/Recognizer/Defs.lean).
Fix a consistent world `w`. The envelope `Successes unlimited w` relates each
request to its specified successful value, if any. A profile's `.val` is a
subrelation of this envelope. Order is pointwise inclusion.

- `specProfile l w` collects successes under the caps `l`. Relaxing caps or
  extending facts to another consistent world preserves successes.
- `runProfile l sound sub` collects successful executions of a sound backend
  with observer facts included in `w.has`. It lies below `specProfile l w`.
  A correct backend and exact observer agreement give equality.
- `Recognizer.Profile.project f` retains an existential full value.
  By `runProfile_project_iff`, a projected match suffices to recover a
  candidate already known to satisfy the uncapped spec. For example, matching
  names alone cannot validate arbitrary extracted bytes or permissions.

These comparisons exclude errors and refusals. Use the full result checker
for diagnostics and unverified candidates. The optional
[byte-source adapter](../../../Silmaril/Formats/Sqlite/Sqlar/CheckedSource/README.md)
uses the same existential projection to expose a complete archive.

```sh
make check CHECK_TARGETS='+Silmaril.Formats.Sqlite.Sqlar.Logical.Profiles +Silmaril.Formats.Sqlite.Sqlar.Logical.ProfileChecks'
lake env leanchecker --fresh Silmaril.Formats.Sqlite.Sqlar.Logical.Profiles
```

## Commuting squares

The [stateless theorems](../../../Silmaril/Formats/Sqlite/Sqlar/Logical/Thms.lean)
justify the following square. Read across to execute the command or apply
the relation. Read down to relate the inputs and project a successful run.

```text
(l, q, o, b) -------- evalUsing b l q o --------> .ok (.ok v)
     |                                                |
     | facts o included in w.has                      | keep the logical
     | Backend.Sound b                                | result
     v                                                v
 (l, q, w) ------------- Spec l q w ------------->  .ok v
```

The two interfaces have distinct obligations in the same simulation.

| Interface | Concrete step | Abstract obligation |
|---|---|---|
| `Observer` | Read archive slots or destination evidence. | Project assertions through `facts` into the consistent world `w`. For slots, `indexed_complete` requires an exhaustive count and every member. |
| `Backend` | Run `Backend.inflate b p` during admission. | Each completed `.ok a` satisfies `Verdict p a`. This justifies a payload decision without adding an observation to `w`. |

`evalUsing_subobserver` gives the forward implication shown. With
`Lawful o w`, `evalUsing_sound` also covers completed logical errors.
For the reverse implication on a specified success, `evalUsing_preserves`
additionally requires coverage of this invocation's packed members.
`Backend.Correct b l` and `Lawful o w` give the full equivalence
`evalUsing_iff`. An outer refusal has no downward arrow to a logical result.

## Verification and implementation search

Use the pinned repository toolchain from the root.

```sh
make check CHECK_TARGETS='+Silmaril.Formats.Sqlite.Sqlar.Logical.Thms +Silmaril.Formats.Sqlite.Sqlar.Logical.Checks'
lake env leanchecker --fresh Silmaril.Formats.Sqlite.Sqlar.Logical.Thms
```

The [theorem header](../../../Silmaril/Formats/Sqlite/Sqlar/Logical/Thms.lean)
uses these interfaces in `Silmaril.Formats.Sqlite.Sqlar.Logical`.

```lean
evalWith  {α : Type} [Observer α] : Limits → Request → α → Result
checkWith {α : Type} [Observer α] : Limits → Request → α → Result → Bool
Spec : Limits → Request → World → Result → Prop
```

`Spec` uses `Rules` over propositions, a row-by-row `Reads` witness and
`Action` rules for outputs and policy errors. `spec_total` and
`deterministic` give exactly one outcome even without an executable observer.

| Premise | Guarantee |
|---|---|
| `Lawful o w` | `evalWith_iff` gives `evalWith l q o = out ↔ Spec l q w out`. `checkWith_iff` gives `checkWith l q o out = true ↔ Spec l q w out`. Two providers lawful for the same world are interchangeable, including errors. |
| `(facts o).Subset w.has` and `evalWith l q o = .ok v` | `subobserver_sound` gives `Spec l q w (.ok v)`. `success_mono` gives the analogous extension rule between worlds. |
| Subset, extraction success and `Stable w.has v` | `extract_fresh` gives absence throughout each proposed destination subtree and non-reservation of its root at every step. |

Success already requires the exact complete archive (`success_complete`).
For extraction it also requires every relevant vacancy (`extract_vacant`).
Inclusion retains these assertions and consistency prevents contradictory
occupation. No subset theorem preserves missing facts, failed reads,
diagnostics or `insufficientObservations`. Adding one vacancy can turn an
insufficient extraction into a successful one. `archive_suffices` proves
filesystem independence for list, remove and previews.

Budget relaxation is a different comparison. With observations fixed,
`spec_relax` and `eval_relax` preserve every outcome except a limit rejection
when every previously permitted quantity is still permitted. `limit_iff`
characterizes that rejection. `supported_member_iff` gives row-level agreement
with existing SQLAR validity within the supported caps.

The concrete entry points remain `eval : Limits → Request → Observations → Result`
and `check : Limits → Request → Observations → Result → Bool`. Given
`hc : (facts o).Consistent`, `eval_iff` and `check_iff` identify their
semantics as `Spec l q (o.world hc)`. The input and output types and
concrete calls are unchanged from commit
`34529bfce5adcdd3af59d4910b98e993fc20aef3`. Existing runners can keep
that pin and their fixtures.

For a generic replacement, freeze the interfaces, primitives, specification
and checker. For every `l q o w` with `Lawful o w`, require
`Spec l q w (candidate l q o)`. Test concrete proposals with
`checkWith l q o`, which recomputes the reference result. Keep timeouts,
crashes and host errors separate. The
[fixtures](../../../Silmaril/Formats/Sqlite/Sqlar/Logical/Checks.lean)
exercise the snapshot, indexed reads, the archive-only restriction and a
partial test provider, with reference and capped inflation. Fixture agreement
alone is insufficient.

## Possible extensions

The stateless projection and restriction laws above are implemented. Further
steps, in dependency order, are design sketches only.

1. Typed `ReadRange path offset count` and metadata queries could return
   unknown, explicit absence or a value. Overlapping reads must agree
   byte for byte. A known file size determines the readable length
   `min count (size - offset)` with natural subtraction. Reads reaching
   EOF must agree with that size. An empty zero-length request alone does
   not establish EOF. Short or partial reads without EOF evidence remain
   incomplete. Metadata and all ranges must describe the same file.
   Prove that complete coverage reconstructs the member returned by the
   indexed adapter before using ranges in admission.
2. Lift either pure method `f` to state by `fun x s => (f x, s)`.
   The state stays unchanged. Projecting the answer recovers `f x` for any `s`.
   Instrument calls with a trace of typed requests and answers, concatenated
   in execution order. A cache could reuse slot reads or memoize inflation
   by stored bytes and expected size.
3. Lift a pure method into a lawful monad by `fun x => pure (f x)`, or
   lift a state transition `step` by `fun x s => pure (step x s)`.
   These embeddings preserve the answer, including any refusal. An
   effectful VFS or interaction tree (ITree) needs its own handler proof.

### Proposed simulation laws

The same squares would apply when the observer, the backend or both use
state or effects. The vertical arrows below are proof obligations.

```text
program + handler -------- interpret ----------> successful execution
       |                                                  |
       | relate initial states                            | match answers
       | and handler steps                                | and trace
       v                                                  v
program + state s0 --------- run --------------> (.ok (.ok v), s1, trace)
       |                                                  |
       | initial invariant I(w, s0)                       | validate trace,
       |                                                  | erase cache/trace
       v                                                  v
   (l, q, w) ------------- Spec l q w ----------------> .ok v
```

For the state square, start with `I(w, s0)` and prove that each step
preserves it. Every observation asserted by the trace must belong to
`w.has`. Missing answers cannot establish vacancy or completeness.
Every completed backend answer must satisfy its primitive relation.
Cache hits need the same justification as fresh answers. After composing
these steps, hiding the final cache and trace should preserve the successful
value, including proposed writes. To recover every intended result, also
require exact observation agreement or sufficient evidence for that result,
backend coverage and termination.

For the handler square, prove that each handled effect simulates the
corresponding state transition, with a matching trace and stable observations
throughout the run (`Stable w.has views` in the current lifetime model).
To lift a specified success back to execution, the handler must also be
able to realize the required steps and finish without a host failure.
Logical errors and refusals retain their distinct cases. Host failures,
partial writes, races and divergence require separate outcomes or explicit
exclusion hypotheses. There is no general inverse from arbitrary effects to
a pure answer. Totality of `Spec` does not imply termination of a handler.
