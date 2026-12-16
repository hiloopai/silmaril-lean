# SQLite leaf payloads and physical page views

Import the desired `Blob.Thms` header under `Silmaril.Formats.Sqlite`.
Each carrier below provides `Blob.Image`, executable `Blob.Bytes` and
`Blob.DynSized`. Byte equality ignores metadata outside the selected view.

| Header | Carrier and extent |
| --- | --- |
| [TableLeaf](../../../Silmaril/Formats/Sqlite/TableLeaf/Blob/Thms.lean) | `c.payloadView` contains exactly `c.payload.length` bytes. The key, varints framing the cell and minimum-cell padding are excluded. |
| [BTree.Rowid.Write](../../../Silmaril/Formats/Sqlite/BTree/Rowid/Write/Blob/Thms.lean) | A `Page` contains exactly its byte list. `Page.ofBytes p.number (Blob.bytes p) = p`. The destination number stays external. |
| [PageTree](../../../Silmaril/Formats/Sqlite/PageTree/Blob/Thms.lean) | A `Store` and its `Image` expose all `store.logicalLen` physical bytes. A `StoreView` or `StoragePageView P` exposes only its bounded window. |

## Stored NULL and projected rowid

A compact `TableLeaf.Cell` retains no original spelling of its framing varints.
It has no whole-cell image. `cell?_payload` locates a checked payload read
inside the physical cell. `c.record?` checks the payload and retains the
original [record bytes](sqlite-record-images.md), including overlong varints.
A framed cell can contain a malformed record.

In the UTF-8 sample schema, `TableLeaf.row?_iff` requires the stored fields
`[NULL, INTEGER amount]`. The projected first column and row key both use
the signed cell key. Two cells can therefore have identical payloads and
different projected rows. This follows SQLite's
[INTEGER PRIMARY KEY rule](https://www.sqlite.org/fileformat2.html#representation_of_sql_tables).
The compact leaf reader accepts packed 512-byte leaves with local payloads
up to 477 bytes. These adapters do not reconstruct overflow or validate a schema.

## Select a page

Configuration and logical page count do not change the physical bytes.
`File.Image.fullView?` requires a 1-based page number within the logical
count and a complete physical page. `usableView?` has the same admission
test and omits the reserved tail. A byte getter alone can succeed on a
partial page. After admission, `pageByte?_bytes` and `usableByte?_bytes`
agree with the corresponding view at every index.

Both window types use zero-based offset and count. `sub?_isSome` requires
`offset + count ≤ length`, allowing an empty read at the end.
`readBoth_sub?` certifies the relative read. `Blob.bytes` slices a store
before materialization, or calls the storage-page getter on the window.

```lean
module
import Silmaril.Formats.Sqlite.PageTree.Blob.Thms
import Silmaril.Formats.Sqlite.TableLeaf.Blob.Thms

open Silmaril Silmaril.Formats.Sqlite

example (i : PageTree.Image) (n : Nat) (v : PageTree.StoreView)
    (h : File.Image.usableView? i n = some v) :
    Blob.ReadBoth (Blob.segment ⟨i.cfg.physicalOffset n 0, i.cfg.usableSize⟩) i v :=
  PageTree.Image.readBoth_usable h

example (c : TableLeaf.Cell) (s : Record.Wire.RecordSnapshot) (h : c.record? = some s) :
    Blob.ValEq c.payloadView s :=
  (c.record?_iff s).1 h
```

## Checks

The [consumer](../../../Silmaril/Formats/Sqlite/PageTree/Blob/Checks.lean)
exercises the writer and the view bounds. To reproduce its independent
leaf fixture, run this SQL in an empty SQLite 3.46.1 database and take
bytes 512 through 1023.

```sql
PRAGMA page_size=512;
CREATE TABLE sample(id INTEGER PRIMARY KEY, amount INTEGER NOT NULL) STRICT;
INSERT INTO sample VALUES (-1,42), (128,42);
```

Run the checks, axiom audit and per-module kernel replay in Bash.

```sh
set -e
lake --wfail build +Silmaril.Formats.Sqlite.PageTree.Blob.Axioms
export LEAN_NUM_THREADS=1
driver=tools/compiler-explorer/Replay.lean
topics=(Silmaril.Formats.Sqlite.{BTree.Rowid.Write,TableLeaf,PageTree}.Blob
        Silmaril.Proofs.Formats.Sqlite.{TableLeaf,PageTree}.Blob)
modules=$(SILMARIL_REPLAY_TARGETS="${topics[*]}" lake env lean "$driver")
lake env xargs -P4 -I% env SILMARIL_REPLAY_MODULE=% lean "$driver" <<<"$modules"
```
