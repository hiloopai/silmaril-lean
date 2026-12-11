# Detached rollback journals

[SQLite file format §3](https://www.sqlite.org/fileformat.html#the_rollback_journal)
specifies the journal. The [pinned SQLite 3.54.1 pager](../../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c)
supplies the sector limits, sentinel handling, sparse checksum and child-journal
footer convention. See `readJournalHdr`, `journalHdrOffset`, `pager_cksum`,
`pager_playback`, `pager_playback_one_page`, `writeSuperJournal`,
`readSuperJournal` and `pagerIsSuperJrnlName`.

## Wire profile

`Raw.source` retains the input verbatim, including partial fields, inactive
headers, padding and trailing bytes. Local header and record observations
require complete fields and preserve stored checksums. A `Checked` value
pairs the source with a `Journal` and evidence of `Valid`. Losslessness
comes from source retention. There is no field serializer.

| Component | Complete profile |
| --- | --- |
| Headers | Active 8-byte magic and five big-endian 32-bit fields. One whole sector per header. Sector sizes are powers of two from 32 to 65536. Page sizes use `File.validPageSize`, with 65536 stored literally. Geometry and original database size agree across segments. |
| Counts | Zero means no records. A fixed count must fit. Initial `0xffffffff` counts complete records through EOF, with no other segment, remainder or footer. The original database size is independent of the record count. |
| Segments | File order, sector-aligned continuation and zero-filled header and alignment gaps. The input ends exactly at the last record boundary or with a child-journal footer. |
| Pages | Big-endian page number, full `File.View`, big-endian checksum. Positive unique page numbers through the original size, excluding `Locking.lockBytePage`. Sparse and unsorted page lists are allowed. |
| Record checksum | Segment nonce plus unsigned bytes at page offsets P−200, P−400, … modulo 2³². The pager stops strictly above zero. `sample_iff` shows agreement with the documented inclusive bound for legal page sizes. Most bytes are unsampled. |
| Super-journal pointer | EOF magic is reserved. Require the pending-byte page marker, name, length, signed-byte sum and magic immediately after the records or at the next sector. Check the default 3.54.1 name suffix and reject embedded NUL. The name stays a byte sequence. |

`recognize?_iff` characterizes exactly this profile under a caller-supplied
input byte limit. `Layout` specifies the nonempty traversal independently of
the recursive walk. Local reads tie it to the bytes. `Raw.segment?_order`
gives the exact count and ordered record observations. `Segment.next_bounds`
bounds alignment. `Valid.unique` and `Valid.page?_iff` give canonical parsing
and lossless sparse page lookup. The budget check precedes traversal and the
extent check precedes record enumeration. The duplicate check can take
quadratic time. There is no wall-clock or memory guarantee.

## Limits

SQLite can stop early, skip records, infer a legacy zero page size from a
pager, or treat a final zero count differently during a local rollback.
This profile rejects inactive or incomplete layouts, arbitrary suffixes
(including an extra eight zero bytes), nonzero padding, footer collisions and
the optional 8.3 name convention. It does not model VFS pathname limits,
resolve paths, parse the separate super-journal file, or infer whether it
exists. Matching a checksum cannot establish that a page is the original.

[Atomic commit](https://www.sqlite.org/atomiccommit.html) and
[hot journals](https://www.sqlite.org/lockingv3.html#hot_journals) depend on
host state and ordering. The [Commit](../Commit/README.md) reachability
theorems and [AtomicWrite](../AtomicWrite/Thms.lean) trace contracts have
separate premises. This reader establishes none of those premises and
performs no I/O or recovery. The [WAL](../Wal/README.md) uses commit frames
and a rolling two-word checksum, with different rules for valid prefixes.

## Reproduce

```sh
lake --wfail build +Silmaril.Formats.Sqlite.RollbackJournal.Thms +Silmaril.Formats.Sqlite.RollbackJournal.Checks
```

[Fixture instructions and hashes](data/README.md) distinguish stock bytes
from synthetic variations. The evaluated regression checks are separate
from the kernel proofs.

## Sparse page projection

[`Journal.pageRead`](PageRead/Thms.lean) exposes the stored pages via
`Silmaril.PageRead`. For a valid journal, equality with a supplied reader
is equivalent to agreement on each record and coverage of every page exposed
by the reader. Neither premise follows from the checksum or original size.

```sh
lake --wfail build +Silmaril.Formats.Sqlite.RollbackJournal.PageRead.Thms +Silmaril.Formats.Sqlite.RollbackJournal.PageRead.Checks
```

## Optional full coverage profile

[`recognizeDense?`](Profile/Thms.lean) checks whether every original page
number is present. After range and uniqueness checks, the record count
equals the original size exactly when the sparse reader has that full
`PageRead.HasCount`. The check needs no loop over the original size and
accepts unsorted records. A range containing the pending-byte page cannot
satisfy this profile. The bounded graph and its page projection use the
shared `Recognizer.Profile` operations. This check cannot establish original
contents. The synthetic dense example deliberately repeats a payload.

```sh
lake --wfail build +Silmaril.Formats.Sqlite.RollbackJournal.Profile.Thms +Silmaril.Formats.Sqlite.RollbackJournal.Profile.Checks
```
