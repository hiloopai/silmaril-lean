# Offline rollback journal

Import [Undo.Thms](Thms.lean). Given `encode? source sector nonce = some journal`,
`encode_layout` supplies the parsed image and a [Layout](Spec.lean).
The theorem concerns the completed active journal in memory. It requires
no catalog interpretation and makes no assertion of database integrity.

Let `N` be the original physical page count, `P` the original page size
and `S` the supplied sector size. Success entails rollback format
(read/write versions both 1), equal logical and physical counts, and
`0 < N < 0xffffffff` below the pending-byte page. Both sizes pass
`File.validPageSize`. The source has exactly `N * P` bytes.

| Zero-based offset | Contents |
|---|---|
| 0 | Eight active magic bytes starting with `0xd9` |
| 8, 12, 16, 20, 24 | Big-endian 32-bit record count `N`, nonce, original count `N`, `S`, `P` |
| 28 through `S - 1` | Zero padding |
| `S + k * (P + 8)` for every `k < N` | Big-endian page number `k + 1`, source bytes `[k * P, (k + 1) * P)`, big-endian checksum |
| `S + N * (P + 8)` | Eight zeros and then end of journal |

The count, fixed slot width and total length leave no gaps or extra
records. The trailer excludes a final super-journal magic. `Layout.page_one`
includes the database header. `Layout.truncated` covers every page
intersecting the suffix lost at any shorter byte length, even if the
candidate uses a different page size. Reserved bytes are part of the payload.

## What the checksum establishes

`checksum_eq_sum` and `sample_bounds` relate the stored word to the
nonce plus the bytes at positive offsets `P - 200, P - 400, …`, modulo
2³². Unsampled bytes and page numbers do not enter the sum. Changes
to sampled bytes can also cancel. Matching checksums cannot establish
payload identity, ordering, completeness, provenance or durability.
The coverage theorem uses the successful encoding of the specified source.

An external controller must bind that source to the locked database
and supply suitable sector geometry. Staging with byte zero cleared,
activation, ordered writes and syncs, commit and recovery execution are
outside the theorem. No pager equivalence or power-failure guarantee follows.

## Disposable SQLite controls

From the repository root run

```sh
lake build --wfail +Silmaril.Formats.Sqlite.Vacuum.Undo.Thms
python3 -I tests/formats/sqlite-vacuum-undo/check.py
```

The [test](../../../../../tests/formats/sqlite-vacuum-undo/check.py)
checks the layout independently and reopens scratch files with the pinned
[SQLite 3.54.1 pager](https://sqlite.org/src/file?name=src/pager.c&ci=555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76).
See `readJournalHdr`, `readSuperJournal`, `pager_cksum`,
`pager_playback_one_page` and `pager_playback`. The shell is built with
`-O0 -DSQLITE_THREADSAFE=1` and its source ID is checked.
The seed is `0xfffffff0`. The original page, journal sector and VACUUM
page sizes in bytes are (512, 512, 1024), (4096, 512, 512) and
(65536, 4096, 65536). Five initial disk states per geometry recover
byte-for-byte with the unchanged journal.

Two further controls start with the original database except for
`user_version` 75 on disk (original 73). They flip one bit in the
first journal payload without updating its checksum.

| Changed offset | Pinned SQLite observation in each geometry |
|---|---|
| 63, unsampled | Playback writes the altered page. The reopened version is 72. |
| `P - 200`, sampled | No database write. The reopened version remains 75. |

Both controls returned `ok` from `integrity_check` and removed the journal.
These observations concern the tested hot-journal reopens only.
