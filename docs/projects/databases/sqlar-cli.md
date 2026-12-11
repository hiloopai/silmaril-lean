# SQLAR command acceptance and effect replay

The [executable](../../../tools/sqlar-lean/SqlarLean.lean) uses one
[pure front end](../../../Silmaril/Apps/Sqlar/Defs.lean) for all six
[archive operations](sqlar.md#operation-and-option-matrix). Replay covers
listing, removal, insert, update and the logical edit in create. It also
composes with [native listing](sqlar-native.md) and models
[ordered extraction of flat regular files](#ordered-extraction-and-completion),
[one explicit directory with direct regular children](#one-explicit-directory)
and [implicit parents in regular trees](#implicit-parents-in-regular-trees)
under a host contract.
General extraction, database publication and the host interpreter remain
outside the proof. There is no native writer.

## Checked boundary

See the [public statements](../../../Silmaril/Apps/Sqlar/Thms.lean),
[message and replay definitions](../../../Silmaril/Apps/Sqlar/Replay.lean)
and [archive laws](../../../Silmaril/Formats/Sqlite/Sqlar/Thms.lean).

| Step | Public result |
|---|---|
| Argument tokens | `parse_iff` characterizes every run by the shared inductive `Cli.Scans` grammar on the dialect's normalized tokens, no help request, successful resolution and `Translates`. A stop excludes any accepted call. |
| Resolved options | `translate_iff` gives exactly one operation or default standalone insert, a nonempty archive and root, required operands and applicable options. `resolved_options` and `dialect_policy` cover the meanings of `-n`, glob defaults and selector normalization. `native_only_list` excludes writes in native mode. |
| List and remove | `accepted_plan` requires `Tree` and `selectorsOK`. `native_output` connects listing to the cursor projection. `slice_replay` gives the exact JSON effects, sequential deletion and UTF-8 stdout. `accepted_commit` identifies the unselected survivors for this slice. |
| Insert, update and create | `adds_input` gives source operands, compression and the live gate. Given admitted members, `adds_ready` requires exactly three valid trees, the old archive, sources and proposed result. `duplicate_refusal` covers repeated keys in either input. `adds_plan` gives the edit, JSON effects, empty extraction list and output lines. |
| Preview | `preview_replay` gives an empty packet, no edit or confirmation and unchanged rows for any cache. The same tree checks apply to the proposed result. |
| Source bytes | `Frames.sources_sound` constructs the `Cached` relation from an accepted operand-ordered snapshot. `Frames.put_span` locates each put in the input bytes. `Frames.sources_replay` gives the effect packet, exact bindings and resulting rows without a separate `Cached` premise. |
| SQL bindings | `source_binding` connects admission to the five fields for each key and packed/raw choice. Under `Cached`, `put_replay` resolves every instruction and proves sequential deletes and replacements agree exactly with `Edit.apply` before ordering. |
| Authorization | `commit_iff` characterizes the exact expected readback. For an ordered input and successful plan, `ordered_commit_iff` accepts precisely a name-ordered permutation of the planned members. `accepted_put_commit` gives unique keys and exact membership. `put_key` and `update_skip` identify the only member at a replaced key and preserve the old member at a skipped key. |
| Host outcomes | `authorized_outcome` gives the old or expected SQLAR rows, the assumed unrelated-table frame and stdout under the contract below. `atomic_outcome` and `output_failure` also specialize the model to list and remove. |
| One-file extraction | `OneFile.file_replay` connects the actual write key and initial archive frames to ordered file effects and the resulting node for each modeled stage. |
| Flat regular files | `FlatFiles.planned` establishes distinct keys and install order. `preflight`, `interrupted` and `finished` give the visible effects. `completion` and `success` connect them to exit status and stdout. |
| One explicit directory | `OneDir.planned` derives the directory and file phases from the packet. `success` proves equality with the functional filesystem. `refusal`, `first_write_error` and `finalized` describe specific stopping points. |
| Regular trees | `Parents.planned` derives the partition of the footprint into files and directories. `implicit_iff` identifies the directories that skip metadata. `order`, `preflight`, `success` and `first_write_error` cover the existing phases at the indicated stopping points. |

Argument acceptance is relative to the repository grammar and normalization.
Full equivalence to SQLite argument spellings and glob behavior is open.

## Snapshot format and admissibility

The [pure decoder](../../../Silmaril/Apps/Sqlar/Frames.lean) is the one
called by the driver. The initial archive, sources and edit readback
each use the same private framing. The adapter buffers one snapshot
before emission. The driver reads an eight-byte envelope, checks its
bounds and then reads exactly the declared body. This replaces the
former JSON null terminator. Effect JSON and the commit reply are unchanged.

| Part | Encoding and checks |
|---|---|
| Envelope | Two unsigned big-endian 32-bit integers, frame count then body length. At most 1,024 frames and 64 MiB per body. An empty snapshot has eight zero bytes. |
| Header | At most 32,768 bytes before LF. The UTF-8 line must parse as a `Header` and equal its exact compact JSON re-encoding. All eight keys are required, in lexical order. This excludes extra or repeated JSON keys and noncanonical escapes. |
| Payload | Exactly `raw` bytes followed by exactly `packed` bytes, with no delimiter or escaping. LF and NUL are ordinary payload bytes. The raw lengths sum to at most 16 MiB. The final frame ends exactly at the end of the body. |
| Shape | A blob has no target and `size = raw`. A directory has tag `null`, no target and size 0. A link has tag `text`, a string target and size −1. Directories and links have zero raw and packed lengths. Names are unique throughout the snapshot. |
| Source admission | One contiguous block per requested operand, in order. Its first frame names that operand. Only a directory can be followed by descendants with that name and a slash as prefix. Each frame must pass `fromDisk`. The planner additionally checks tree compatibility. |

`Frames.decode_sound` proves that the decoded list partitions the whole
body in wire order. Each span fixes the canonical header bytes, LF, raw
and packed slices. `span_sizes` gives their actual lengths and strict
progress. `changed_extent` excludes any shorter or longer body with
the same accepted envelope. A missing frame, extra frame beyond the
count, incomplete payload or leftover byte within the body precludes
this partition. `sources_sound` gives ordered equality of the individual
admissions with the source members and an unambiguous lookup by name.
`frame_binding` also checks the header size against the planned row.
The archive and readback paths use `admit` on the stored fields.

These are soundness results for accepted bytes. They do not prove a
round trip for the Python encoder or correctness of the Lean JSON
library against an independent JSON specification. Failure during source
decoding precedes the effect packet. EOF during a read is an error.
Bytes *outside* the declared body belong to the next protocol phase.
Unexpected output after the last phase fails the command before stdout,
possibly **after authorization or filesystem effects**. The protocol
assumes a responsive peer and correct phase boundaries.

## One protocol for all live edits

1. The [interpreter](../../../tools/sqlar-lean/adapter.py) holds
   `BEGIN IMMEDIATE` while delivering the initial archive and source
   snapshots. Each source has a name, mode, mtime, contents and candidate
   encoding. Lean admits all members and validates the plan before sending
   any instructions. The interpreter also refuses duplicate names while
   constructing its cache.
2. The interpreter issues parameterized deletes, then
   `INSERT OR REPLACE INTO main.sqlar VALUES(?,?,?,?,?)` for each
   `(name, packed)` in source order. The replay model removes the previous
   row at that binary key and appends the binding. Distinct put keys ensure
   later instructions retain every earlier put.
3. In the same transaction the interpreter returns all five columns
   `ORDER BY name`, even for an empty edit. Lean admits the entire
   readback. If there are puts it sorts the expected members using
   `Native.byName`. With no puts the survivors retain their original
   order. The readback itself is never reordered. Lean compares every
   stored field, including exact BLOB bytes and the NULL/TEXT distinction.
   Valid rows determine unique decoded contents. An omitted, additional,
   changed, duplicated or misplaced row prevents authorization.
4. Only the exact line `commit` followed by LF authorizes COMMIT.
   An abort, truncated reply or EOF closes the transaction without commit.
   Lean emits the planned lines as UTF-8 with LF and flushes stdout only
   after successful interpreter exit.

Insert replaces every supplied key. Update skips a source if the original
archive has its name, mode and mtime, even when its size or contents
changed. Keys outside the edit retain their exact rows and decoded
contents. Create first erases all existing SQLAR keys. Standalone `-n`
disables packing. Shell `-n` previews the proposed deletes and puts
without opening a write transaction or publishing a file.

Standalone `-d` prints each deletion, with metadata under `-v`.
An unmatched glob succeeds without changing any rows. Shell `ar -rf`
requires every selector to match and includes descendants. Live shell
removal is silent. Removing a target can leave an archived link dangling.
Extraction still requires the target to be a selected regular file.

## Host premises and failures

The [archive and filesystem preconditions](sqlar.md#interpreter-preconditions-and-effects)
and the [native snapshot premises](sqlar-native.md#admission-and-trust)
still apply. The following assumptions connect replay to I/O.

- The input argv bytes reach Lean faithfully. The normal driver checks
  UTF-8 with Linux procfs. The private pipes faithfully carry JSON, byte
  frames and the reply. Both archive snapshots reflect actual storage
  classes and values in the same isolated transaction. The interpreter
  honors the gate and performs no further writes before committing.
- Source enumeration must be complete and truthful. The block check
  cannot detect a fabricated or omitted descendant of an operand
  directory or certify sibling order, file identity, metadata or raw
  contents. Stable paths and faithful filesystem reads remain premises.
- Python must retain the same values it transmits when binding SQL. The
  proof constructs a logical cache from the received bytes. It cannot
  inspect the Python dictionary. The readback guarantee relative to the
  admitted plan is independent of cache fidelity and correct SQL execution.
- Lean checks chosen compressed bytes against the received raw bytes
  with its zlib decoder. An unused candidate need not decode. Neither
  optimal compression nor a resource bound on inflate, JSON parsing or
  total process memory follows from the snapshot limits.
- The sole SQLAR key uses binary equality and ordering on UTF-8 names.
  SQLite supplies isolation, atomic commit and rollback. For unrelated
  ordinary tables assume that opening, schema checks, DDL, DML and commit
  have no side effects on their schema or logical rows. The model holds
  this observation fixed. The interpreter checks the reference DDL, rejects
  SQLAR triggers and extra indexes, and rejects inbound foreign keys on
  edit. Its integrity check can read unrelated pages. It never compares
  unrelated payloads on readback. Virtual table or extension side effects,
  derived views, SQLAR rowids and whole-file byte equality are outside
  the guarantee.
- Host exceptions, process exit and stdout writes are reported faithfully.
  A failed stdout write or flush can emit any prefix, including all bytes.
  Diagnostic wording and the number of stderr lines depend on the host.

| Caught event on an existing archive | Exit | SQLAR rows | Stdout |
|---|---|---|---|
| Help or usage refusal | 0 or 2 | Unchanged | Help only |
| Snapshot, planning or readback failure before authorization | 1 | Unchanged after rollback | Empty |
| Uncertain delivery of authorization, COMMIT error, trailing peer output or lost completion | 1 | Old or fully committed | Empty |
| Output failure after successful interpreter exit | 1 | Fully committed for live edits | Possibly a prefix |
| Successful completion | 0 | Planned result | All planned bytes |

Listing and previews leave the logical archive unchanged. A nonzero
status after authorization does not establish rollback. Inspect the
archive before retrying. Forced termination may require journal recovery.
A missing table projects to an empty archive for adding operations.
Table existence and DDL are outside the row model. For a new file COMMIT
is in memory, followed by serialization and exclusive hard-link publication.
An error before linking leaves the destination absent under the stable
directory premise. An error after linking can leave it present. The model
does not establish publication or crash durability.

## One regular file

The [effect model](../../../Silmaril/Apps/Sqlar/OneFile.lean) covers one
selected regular file whose name is a single component. The archive can
contain other members. All current admission and planner checks still
apply. The model neither enables requests nor changes the wire protocol.

- `OneFile.one_iff` identifies a singleton write in a successful plan
  exactly when extraction is live and the selection is a singleton.
  `write_key` gives the packet with just that write key, no SQL edit
  or source operands, and either the verbose member name or no lines.
  A dry run sends no write keys and does not test destination freshness.
- `file_frame` uses the driver's `Frames.decode?` and
  `mapM Frames.Frame.archived`. It locates the stored BLOB in a byte
  span, relates the raw bytes to that BLOB by the checked codec choice
  and resolves the unique key in the initial archive cache. The row and
  cache agree on the exact mode, mtime and decoded content.
- `unsafe_frame` rejects the whole archive if even an unselected name
  fails `relative`. `refusal` leaves the model unchanged on pre-create
  failure, an unsafe component, reserved name or occupied target.
  `exclusive` protects an occupied key even if supplied with events.
- Given a fresh, unreserved key, `file_replay` interprets the ordered
  effects at that key. Installation yields `Member.node` and matches
  `install` there. Every other modeled key is unchanged at every stage.
  The low nine permission bits agree with the planner's remainder
  modulo 512. Special permission bits are never requested.

### Observations on failure

The [adapter](../../../tools/sqlar-lean/adapter.py) ends the read
transaction before extraction. It refuses existing targets, including
dangling links, and reserves the archive's sidecar names. It opens the
leaf with `O_CREAT | O_EXCL | O_NOFOLLOW`, writes through that descriptor,
checks the returned byte count, flushes, calls `fchmod`, sets the
timestamp and checks the observed mtime in nanoseconds.

| Last progress | File visible at the destination | Permissions | Mtime |
|---|---|---|---|
| Refused before creation | Unchanged | Unchanged | Unchanged |
| Created, write or flush failed | Any prefix of the exact decoded bytes, including empty or complete | 0600 | Unspecified |
| Full write, chmod failed | Complete bytes | 0600 | Unspecified |
| Chmod succeeded, timestamp setting or readback failed | Complete bytes | Archived low nine bits | Unspecified, possibly clamped |
| Installed | Complete bytes | Archived low nine bits | Archived seconds |

These are visible effects, with buffered writes aggregated into one
prefix. An absent mtime in a partial node means unobserved. Caught
interpreter failures exit 1 with diagnostics on stderr and no normal
stdout. There is no rollback. Close, interpreter completion or stdout
can fail after installation. A stdout failure can leave a prefix of
the planned output. Retrying cannot overwrite the partial file.

### Filesystem premises

The Python archive cache must retain the decoded bytes and metadata
sent to Lean. Assume an exclusively controlled, stable, case-sensitive
destination root and a faithful mapping of keys to distinct entries.
Directory descriptors and the leaf must resolve to those entries.
Assume atomic exclusive create or failure without creation, initial
mode 0600 under umask 077 without ACL interference, sequential prefix
writes on the new descriptor, and all-or-nothing chmod. Time setting
and readback must faithfully report the timestamp at completion.
The theorem is conditional on the reported progress and these host
semantics. Syscall behavior, liveness, resolution races, destination-root
metadata, link extraction, publication and durability remain outside the proof.

## Ordered extraction and completion

The [batch model](../../../Silmaril/Apps/Sqlar/FlatFiles.lean) covers
a successful live extraction plan in which **every selected member**
is a regular file with a single-component name. The archive may contain
unselected links, directories and unrelated tables. The same filesystem
premises apply to every selected key. Admission is unchanged.

`FlatFiles.planned` derives `Ready` from the real archive frame decoder,
admission and planner. The write list filters the archive in snapshot
order (`ORDER BY name` in the SQL adapter). Repeating or reordering
selectors cannot dictate install order. The archive tree supplies distinct
keys. The packet carries those keys in order and has empty SQL edits.
Each cached regular file has the exact decoded content, mode and mtime.

Python sorts the write list stably by whether the cached data is text.
The model uses a stable partition on that Boolean. Every selected sort
key is false, so the original packet order survives. Flat regular files
need no directory creation or finalization. The adapter's unordered
top-level occupancy and reservation checks finish **before any create**.
An occupied or reserved last key therefore blocks even the first file.

After preflight the model iterates the ordered keys, reusing the
one-file trace and effects. A visit records an attempted key and its
visible progress. These visits are proof observations, never wire
messages. A stop must name the first failed iteration in the selection.
`interrupted` proves the exact visited prefix for any split into
predecessors, current member and suffix. Every predecessor retains its
installed node. Only the current key may have partial effects, as in
the table above. A failed close can leave that key fully installed.
No suffix key is visited. Other keys remain unchanged. Failure during
preflight or before the first create leaves all targets unchanged.

### CLI completion

`FlatFiles.completion` uses the same `completedOutput?` and `stdout`
as the [driver](../../../tools/sqlar-lean/SqlarLean.lean). A reply of
`some code` represents clean pipe EOF followed by a successful wait.
`none` includes trailing data and read or wait errors. The interpreter
must report an install failure by a nonzero exit or missing reply.
Clean exit zero is trusted to mean that preflight and every iteration
completed. The driver has no filesystem readback or per-file reply.

| Event | Filesystem | CLI status | Normal stdout |
|---|---|---|---|
| Install failure | As far as the failed iteration | 1 | Empty |
| Missing completion or nonzero child exit after all installs | Every file remains installed | 1 | Empty |
| Clean child exit, caught stdout write or flush error | Every file remains installed | 1 | Any byte prefix, possibly ending inside a UTF-8 character |
| Clean child exit and successful stdout flush | Every file remains installed | 0 | All planned bytes |

`finished` preserves the installed nodes for **any** eventual reply
and output outcome, including for a singleton. `success` proves that
status zero implies agreement with the functional install at every
selected key and exact planned stdout under the completion premise.
Status 1 alone cannot identify the last installed file. The observation
assumes stdout and stderr do not alias the destination files, caught
errors are reported faithfully and completion has no further filesystem
effects. Signals, concurrent changes and crashes are outside the model.

## One explicit directory

The [directory model](../../../Silmaril/Apps/Sqlar/OneDir.lean) starts
with the initial archive frames and a successful live plan. The filtered
snapshot must start with one explicit, single-component directory
`d`, followed only by regular files whose components are `[d, leaf]`.
This includes an empty directory. The SQL adapter orders by name, so
the prefix `d` precedes `d/leaf`. The theorem takes this selection
order as a premise. `Profile` specifies both the split components and
the literal spelling `d/leaf` with no slash inside either component.
This relates the adapter's parent set to the prefix test in `footprint`
without a general correctness premise about string splitting. It adds
no executable admission rule.

`OneDir.planned` derives the cache bindings, distinct names, write
packet and four phase lists. The [interpreter](../../../tools/sqlar-lean/adapter.py)
implements these phases as follows.

1. After the read transaction closes, split each key and reject empty,
   dot and dot-dot components. Lean member admission already excludes
   these. Collect all top-level names and all proper parents. Add
   each selected directory to the parent set. Check top-level names
   for sidecar reservation and occupancy without following symlinks.
   Here the only top-level key is `d`. All checks precede creation.
2. Create the directory set in ascending name order at 0700. Every
   child's parent and the explicit row contribute the **same** key, so
   there is one mkdir and no additional implicit directory.
3. Sort the packet stably by whether its cached data is text. All
   selected entries have sort key false. The directory iteration does
   no file write. Each child is installed in snapshot order using the
   existing exclusive create, byte write, flush, chmod, timestamp
   setting and readback sequence.
4. Intersect the directory set with the selected names. Finalize these
   directories in reverse name order. Here only `d` gets the archived
   low nine permission bits, then its archived mtime and timestamp
   readback. Child creation can change directory mtime before this step.

If only `d/leaf` is selected, `d` is implicit even when the archive
contains a row for it. The interpreter leaves it at 0700 with no
specified mtime, matching the fallback in `install`. The process
matrix checks this adjacent case. The directory theorem requires the
parent itself to be selected.

| Modeled stopping point | Directory | Children |
|---|---|---|
| Occupied or reserved top-level name, or failure before mkdir | Unchanged | Unchanged |
| First child write or flush fails | 0700, mtime unspecified | First file has a decoded byte prefix at 0600, all later children absent |
| Directory chmod fails | 0700, mtime unspecified | All match the functional install |
| Directory timestamp or readback fails | Archived permission bits, mtime unspecified | All match the functional install |
| Finalization succeeds | Matches the functional install | All match the functional install |

`OneDir.success` gives equality with `install fs p.write` as a function.
The proof shows that every key in the functional footprint is selected.
Each selected key has its exact `Member.node`, and every other modeled
key retains its original value. The premises
include `Fresh` for the entire footprint and an unreserved top-level
name. Freshness alone does not authorize a reserved sidecar name.
These failure rows cover only the indicated stopping points.
`OneDir.success` assumes installation through the last metadata
readback. It makes no inference from a process exit code.
`FlatFiles.completion` applies unchanged to the resulting filesystem.
A caught installation error leaves visible effects in place with exit 1
and empty normal stdout.

In addition to the file premises above, assume private stable directory
resolution, atomic mkdir or failure without creation, initial 0700
permissions without ACL interference, and faithful reopening of that
same directory for metadata. A child's creation may change the pending
directory's unobserved timestamp. Finalizing the directory must preserve
child nodes. The observation excludes access through a directory after
restrictive permissions have been applied. Nested directories and links
are outside this profile.

## Implicit parents in regular trees

The [parent lemmas](../../../Silmaril/Apps/Sqlar/Thms.lean) use the same
decoder, planner, packet, `OneDir.phases` and `OneDir.run`. For a
successful live extraction, `Parents.planned` identifies the write list
with the filtered archive and proves the
[layout](../../../Silmaril/Apps/Sqlar/Parents.lean) from the decoded
cache. Every selected member must be a directory or regular file.
The additional `Spelling` premise says that the legacy splitter gives
a nonempty list of slash-free components which reconstruct the original
key when joined. Member admission separately checks safe components.
The interpreter and executable admission are unchanged.

For any such spelling, `parent_iff` proves that the adapter model's joins
of proper initial segments are exactly the literal slash prefixes tested
by `footprint`. The archive tree rule excludes a selected file at any
such prefix. This gives the following laws, independent of insertion
order and of how many siblings contribute the same parent.

| Phase | Keys and order |
|---|---|
| Preflight | Exactly the slash-free keys in the footprint. Check occupancy and sidecar reservation for all of them before creation. No preflight order is assumed. |
| mkdir | Exactly the footprint minus selected files, each once in ascending name order. An ancestor precedes its descendants. |
| File installation | The selected regular files in snapshot order, each once. Directory iterations do no write. |
| Finalization | Exactly the selected directory rows, each once in reverse name order. A selected descendant precedes its selected ancestors. |

The planner chooses keys and sends no reservation list. Python derives
the names in `Parents.sidecars` from the archive basename. For example,
selecting `tree.db-wal/x` from `tree.db` blocks the **whole** batch,
even without a row named `tree.db-wal`. Selecting `d/tree.db-wal/x`
checks `d` at preflight. A row for an unselected parent supplies no
metadata, even when present in the cache. `implicit_iff` identifies
the mkdir keys skipped during finalization with the footprint outside
the selected names.

Given the derived layout, a fresh footprint and successful preflight,
`success` proves that the completed filesystem equals `install fs p.write`.
Each implicit parent stays at 0700 with unspecified mtime. On a
`first_write_error`, **all** directories have already been created
at 0700, including parents of later files. Only the first file can
have a byte prefix at 0600. All keys outside that file and the
directory set retain their prior values.

The same private, stable host and completion premises apply. In
particular, Unicode spelling, splitting and ordering must agree
between the host and the model. Basename resolution, directory
operations and the fidelity of the SQL snapshot remain trusted.
The proof assumes a fresh footprint separately from the top-level
check. It does not derive descendant vacancy from a stat call.

### Limit at a failed directory finalization

With both `d` and `d/tree.db-wal` selected, an out-of-range inner
mtime stops the adapter after the inner chmod. The children remain
installed and the outer mode is still 0700. Applying the existing
`OneDir.run` stage `.finalize .timeError` to both explicit rows
would also chmod the outer directory to 0750. That stage describes
one directory's progress and applies it uniformly. The new replay
theorems use only completed finalization and first-file write failure
after preflight. A failed mkdir, later file failure or interrupted
multi-directory finalization requires a separate stopping point.
Links, hostile resolution races, publication and durability remain
outside this result.

## Evidence and remaining work

```sh
make check CHECK_TARGETS='sqlar-lean +Silmaril.Cli.Spec.Sqlar.Thms +Silmaril.Formats.Sqlite.Sqlar.Thms +Silmaril.Formats.Sqlite.Sqlar.Native.Thms +Silmaril.Apps.Sqlar.Thms'
bash tests/formats/sqlar/reference.sh --standalone
lake env leanchecker --fresh Silmaril.Apps.Sqlar.Thms
lake env leanchecker --fresh Silmaril.Cli.Spec.Sqlar.Thms
```

The [matrix](../../../tests/formats/sqlar/check.py) compares mixed-table
archives with the [pinned references](../../../tests/formats/sqlar/reference.sh).
It checks missing-source failures (SQLite shell writes to stdout, Lean
to stderr), update skips, replacements and previews. The shell accepts
some repeated sources and a trigger that deletes unrelated rows without
changing SQLAR. Lean refuses those inputs. Test peers alter valid encoded
bytes, metadata, order or membership. The real interpreter is tested
with missing authorization and a failing stdout after commit. The
[independent peer](../../../tests/formats/sqlar/peer.py) also corrupts
envelopes, JSON, frame lengths, operand order and payloads. Process
tests check the refusal stage, status and output channels.

In disposable directories the matrix extracts one raw, compressed or
empty regular file at a time. The pinned shell restores mtime and
prefixes verbose names with its `-C` directory. Lean prints the member
name. The pinned standalone tool sets permissions and ignores mtime.
Only Lean receives unsafe names and existing targets in these tests.
A child file-size limit exercises a partial write. An unrepresentable
timestamp exercises failure after chmod.

Batch tests reverse and repeat selectors, block a later target at
preflight and fail during a later write and timestamp update. A wrapper
injects a nonzero exit or a trailing byte after the actual adapter
finishes. A separate file-size limit truncates verbose stdout after
installation. All output files are confined to disposable directories.

The [directory tests](../../../tests/formats/sqlar/check.py) pin two
differences from the [standalone extractor](https://sqlite.org/sqlar/file/sqlar.c?ci=4824e7389653a46fb628922182d732cf935a1c82).
With just `d`, standalone succeeds but leaves the directory mtime
unrestored. With `d/x` inserted before `d`, its query without
`ORDER BY` visits the child first on this fixture. It creates the
implicit parent, writes the child, then exits 1 trying to create the
explicit directory again. The pinned shell and Lean both succeed and
restore the directory mtime in both cases.
Lean also tests child-only selection, a partial first write and an
unrepresentable directory timestamp after all children are installed.

The nested cases select neither, either or both cached directories,
including an unrepresentable timestamp on an unselected directory.
Under the test umask 022, the pinned shell and standalone tool create
implicit parents at 0755. Lean uses 0700 as specified. The cases also
check a reserved implicit top, a 713-byte partial write with an empty
later parent and the interrupted inner finalization above.

The next small step is to replay a successful prefix of the reverse
finalization list, followed by one failing directory and an untouched
suffix, with the file phase already complete.
SQL, Python, OS calls, compilation and runtime behavior remain trusted.
