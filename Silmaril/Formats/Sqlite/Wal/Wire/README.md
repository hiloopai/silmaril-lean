# Detached SQLite WAL observations

[SQLite file format §4](https://www.sqlite.org/fileformat.html#walformat)
specifies the header, frames, salts, checksum chain and commit sizes.
[WAL concurrency and checkpointing](https://www.sqlite.org/wal.html#concurrency)
explains the distinct reader and checkpointer roles. See the
[existing recovery and snapshot model](../README.md) for the source mapping.
This additive module leaves that model, CLI and admission unchanged.

| Layer | Contract |
| --- | --- |
| `Raw` | The source is retained verbatim. `header?` needs all 32 bytes. `frame?` gives all six header words and a bounded `File.View` for each complete frame using the declared page size, even with bad salts or checksums. `residue` retains an incomplete header or final partial frame. |
| `Valid` | Header magic, page size (65536 stored literally), version and checksum pass. The existing `Wal.Log` describes the maximal valid prefix and greatest commit point, including the committed database size. The frame checksum chains the first eight bytes and payload. Only checksum **inputs** follow the magic's byte order. |
| `Whole` | The valid prefix reaches physical EOF. This allows a valid uncommitted suffix. |
| `Transaction` | `transaction? b l mark` yields the preceding boundary. Frames after it through `mark` form one committed group in file order, with size `commitSize b l.header mark`. Repeated page numbers and shrinking commits are possible. A wire group does not identify a SQL statement. |
| `Checked.snapshot` | Reuses the latest-frame overlay at the last commit. Under explicit `BaseCovers`, `Checked.coherent` gives the existing page, size and trimming theorems. |

Both recognizers reject inputs larger than the caller's byte limit **before**
scanning. Their iff theorems give soundness and completeness for the named
relations within that limit. The prefix relation permits invalid tails. A
good header alone yields an empty log in both wire profiles, while
`Wal.recover` continues to report `absent` for files of at most 32 bytes.
The budget covers recognition only. In particular, a commit-size word does
not authorize allocating a database of that size.

Losslessness is by retaining the source. There is no field serializer.
The wire checks do not verify B-trees, checkpoint provenance, synchronization,
locks, crash recovery on a host or the assumptions of `Commit` and
`AtomicWrite`. A rollback journal has a different header and checksum.

[Stock fixtures and generator](../Fixtures/data/README.md) include a restart,
a spill and a shrinking commit. Checks also use a fixed big-endian vector.

```sh
lake --wfail build +Silmaril.Formats.Sqlite.Wal.Wire.Thms +Silmaril.Formats.Sqlite.Wal.Wire.Checks +Silmaril.Formats.Sqlite.Wal.Fixtures.Examples
```

## Full-page projection

[`Snapshot.pageRead`](../PageRead/Thms.lean) uses the shared
`Silmaril.PageRead`. Coherence gives `HasCount` and exact agreement with
the latest raw frame or the base reader. Trimming at the end mark preserves
every page observation. The regression compares stock checkpoint captures
at every page and both boundaries.

```sh
lake --wfail build +Silmaril.Formats.Sqlite.Wal.PageRead.Thms +Silmaril.Formats.Sqlite.Wal.PageRead.Checks
```

## Optional commit-at-EOF profile

[`recognizeCommitted?`](Profile/Thms.lean) accepts a nonempty valid WAL
ending exactly at a commit. It reuses the last-commit and prefix lengths
from the original scan. Both `committedProfile` and `wholeProfile` use
the shared `Recognizer.Profile Valid`. Their bounded graphs are exactly
their restrictions by byte size. A header alone or a valid uncommitted
suffix can satisfy `Whole` without satisfying `Committed`.

```sh
lake --wfail build +Silmaril.Formats.Sqlite.Wal.Wire.Profile.Thms +Silmaril.Formats.Sqlite.Wal.Wire.Profile.Checks
```
