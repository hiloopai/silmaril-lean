# SQLite file, page, cell and WAL images

Choose the carrier by what you need to preserve. A file has physical bytes
beyond its logical pages. A cell can have multiple spellings of a rowid.
A WAL can contain stale frames after the last valid one. Re-encoding a
decoded observation can lose those distinctions.

## Read the stored bytes

```lean
module
import Silmaril.Formats.Sqlite.BTree.Wire.Blob.Thms
import Silmaril.Formats.Sqlite.Wal.Wire.Blob.Thms

open Silmaril Silmaril.Formats.Sqlite

-- Page numbers start at 1. Cell indices follow pointer-array order from 0.
def cellBytes? (db : ByteArray) (page index : Nat) : Option ByteArray := do
  let i ← File.Image.Checked.decode? db
  let p ← BTree.Wire.Local.readImage? i.image page
  let c ← p.cell? index
  return Blob.bytes c

-- Separate budgets for the input WAL and the resulting database.
def checkpoint? (base wal : ByteArray) (maxWal maxDb : Nat) : Option ByteArray := do
  let w ← Wal.Wire.Checked.read? maxWal wal
  let v ← w.visible? base maxDb
  return Blob.bytes v

example {f : Integrity.Ownership.Frame} {n : Nat} (p : BTree.Wire.Local.Page f n)
    (c : BTree.Wire.Local.Cell p) : Blob.ReadBoth (Blob.segment c.span) p c :=
  c.readBoth

example (h : Wal.HeaderBytes) : FinBlob 32 := h
example {w : Wal.Wire.Raw} {k : Nat} (f : Wal.Wire.FrameAt w k) : FinBlob 24 := f.headerBytes
```

Import individual `Blob.Defs` or `Blob.Thms` modules to opt in. Add
`BTree.Wire.Blob.Overflow` for a single overflow step. Each of
`File.Image`, `BTree.Wire` and `Wal.Wire` has a separate
`Blob.Representation` module for byte-aligned layout models and selectors.
No change to the original readers or their import lists is required.

## What each image means

Names below are relative to `Silmaril.Formats.Sqlite`. A concrete byte
provider gives `Blob.Image`, `Blob.Bytes`, `BlobLike` and a unique abstract
`Blob`. The length is available as `Blob.byteLength` and through
`KnownBlob`. A fixed-width type also supports `Blob.Sized` and `FinBlob`.
The optional layout models agree with these byte images, down to the last
byte of a reserved area. Their alignment is one. They describe wire storage
independently of an in-memory C ABI.

| Carrier | Byte image | Admission or width |
| --- | --- | --- |
| `File.View` | Visible slice of its backing source | Bounded, dynamic |
| `File.Image`, `File.DatabaseFile` | Entire source, or zero bytes for the empty database | Dynamic. A hand-built descriptor need not agree with its bytes |
| `File.Image.Checked` | Same source, including trailing complete pages | Exactly `File.parse?`, with physical count × page size |
| `File.Header.Raw`, `Raw.Validated` | Existing [database header](../../../Silmaril/Formats/Sqlite/File/Header/Blob/Thms.lean) | 100 bytes, including the original incremental-vacuum word |
| `BTree.Wire.PageView`, `Local.Page f n`, `Local.OfKind f n k` | Full page, including gaps and reserved tail | Dynamic for the bare view, fixed by the frame for a checked page |
| `Local.Page.headerBytes` | B-tree header only | 8 or 12 bytes, starting at offset 100 on page 1 and 0 elsewhere |
| `Local.Cell p` | Entire local span, including minimum-size padding and any first overflow pointer | Dynamic, with a width-indexed `storage` |
| `BTree.Wire.PayloadView` | Local payload prefix only | Actual visible length |
| `BTree.Wire.OverflowPage i n remaining` | Full storage page with link and tail | Fixed by `i`. The contribution is `chunk` |
| `Integrity.Overflow.Payload` | Reassembled payload | Dynamic. The chain addresses and cell stop remain metadata |
| `Wal.Wire.Raw`, `Wal.Wire.Checked` | Entire WAL, including ignored or torn suffix | Dynamic |
| `Wal.HeaderBytes`, `Wal.Wire.FrameAt r k` | Raw header or whole physical frame | 32 or 24 + stored page size. A frame exposes `headerBytes` and `frame.page` |
| `Wal.Snapshot.Visible` | Database visible at the snapshot mark | Visible count × page size |

`File.Image.pageBytes?` materializes a fixed-width page within the logical
count regardless of role. `page?` and `usablePage?` retain file-relative
views. The latter excludes the reserved tail. `File.View.sliceBytes` copies
just a bounded span. Existing `KBytesPage` and page-collection conversions
remain available through [File.PageLike](../../../Silmaril/Formats/Sqlite/File/PageLike/Thms.lean)
and [Blob.Carriers](../../../Silmaril/Prelude/Blob/Carriers/Defs.lean).

## Exact snapshots and possible sources

[WireBytes](../../../Silmaril/Formats/Sqlite/File/Image/Blob/Thms.lean)
takes an exact width and a partial reader, which may close over context.
`decode?` checks width first, calls the reader once and retains the input.
`valid_iff` characterizes admission. `decode?_eq_some` and the
`Blob.Decoder` instance prove both directions of the byte roundtrip.
`readAt?_iff` equates a successful bounded read with `Blob.ReadBoth`.
The fields `data`, `value`, `decoded` and `size_eq` allow transport to
another snapshot of the same reader without reparsing.

- `Local.PageBytes f n` uses `Local.decodePage? f n`. Its decoded
  page has the same bytes. Re-reading a file-relative page preserves its
  original view. A detached copy starts at zero and has different provenance.
- `CellBytes usable kind len` uses `decodeCell? usable kind` at relative
  offset zero. It requires coherence and exact span length, including the
  four-byte minimum. It does not certify placement in a page.
- [Logical images](../../../Silmaril/Formats/Sqlite/BTree/Wire/Blob/Defs.lean)
  are relations. A logical page, leaf, interior node, B-tree header or
  logical cell has the possible source images witnessed by checked local
  pages. Cell observations match pointer-array position and offset.
  `CellView` additionally admits complete detached cell reads. These
  relations may be empty. They supply no total encoder or geometry guess.
- `OverflowPage.read?` certifies one [local step](../../../Silmaril/Formats/Sqlite/BTree/Wire/Roles/Thms.lean).
  To follow links and check termination, range and repetition, use
  `PayloadView.readOverflow?` or `Integrity.Overflow.readChain?`.
  Require a supported geometry and the correct enclosing file.

## From an overflow chain to a row

Import `Silmaril.Formats.Sqlite.File.Image.Blob.Snapshot` to convert
between `WireBytes n read` and `{s : Snapshot read // s.data.size = n}`.
`WireBytes.snapshotIso` proves both inverse laws. `toSnapshot` and
`ofSnapshot` share the bytes and the decoded value. Neither calls the
reader. `snapshot_read_iff` identifies successful reads, and
`sources_image` witnesses the original bytes among the possible sources.

`Local.payloadAt?` selects a page and cell, checks the declared payload
size against a byte budget, and follows links using the same file and
geometry. `payloadAt?_iff` gives the exact reader conditions and
`payloadAt?_bounded` bounds the materialized payload. The budget excludes
the cost of parsing the page. A table interior cell has no payload.

```lean
module
import Silmaril.Formats.Sqlite.BTree.Wire.Blob.Overflow
import Silmaril.Formats.Sqlite.Record.Row.Thms

open Silmaril.Formats.Sqlite

def rowAt? (i : File.Image.Checked) (page index budget : Nat) :
    Option (Snapshot (Record.Row.values? i.image.header.encoding)) := do
  let full ← BTree.Wire.Local.payloadAt? i.image page index budget
  Snapshot.readFrom? (Record.Row.values? i.image.header.encoding) full
```

The [integration test](../../../Silmaril/Formats/Sqlite/BTree/Wire/Blob/RowChecks.lean)
reads rowid 5 from page 11. Its 39-byte local payload continues on pages
9 and 10. The resulting 986 bytes give a `Record.Wire.RecordSnapshot`
through `Snapshot.readFrom? Record.Wire.record? full`. Reading that
snapshot with `Record.Row.values? i.image.header.encoding` yields the
stored NULL for the INTEGER PRIMARY KEY and 982 characters of text.
The rowid lives in the cell. The test re-reads the retained spelling,
compares the entire row, the visible column bytes and the original record,
and rejects the framed cell, its local prefix and a one-byte truncation.
An interior index cell instead stores rowid 9 inside its 488-byte
record. The reader skips the child pointer and follows one overflow link.

Both cases compare the complete payload before decoding and the retained
row bytes against independent expectations. These use the fixture SQL
and literal [record headers](https://sqlite.org/fileformat.html#record_format).
The table record is `04 00 8f 39` followed by 982 UTF-8 bytes. The index
record is `04 87 53 01` followed by 483 UTF-8 bytes and the integer byte
`09`. No SQLite reader or encoder builds the expected records.

On Linux x86-64, regenerate the stock overflow fixtures in an empty
temporary directory, compare them with the checked-in bytes, then run
the integration test from the repository root.

```sh
set -eu
d=$(mktemp -d)
mkdir "$d/work" "$d/out"
f=Silmaril/Formats/Sqlite/Integrity/Overflow/data
sed -n '/^# usage: generate.sh/,/^```$/{ /^```$/!p; }' "$f/README.md" > "$d/generate.sh"
sh "$d/generate.sh" "$PWD/corpus/elf/sqlite/x86_64" "$d/work" "$d/out"
cmp "$d/out/overflow-table.db" "$f/overflow-table.db"
cmp "$d/out/overflow-index.db" "$f/overflow-index.db"
lake build --wfail +Silmaril.Formats.Sqlite.BTree.Wire.Blob.RowChecks
```

## WAL validation and visibility

[WAL image laws](../../../Silmaril/Formats/Sqlite/Wal/Wire/Blob/Thms.lean)
relate raw headers and complete frames to their exact spans.
`FrameAt.readBoth_header` and `FrameAt.readBoth_page` split a frame
at byte 24. The WAL and frame header constants unfold during instance
search, so `Blob.HasLen` and `FinBlob` accept literal widths 32 and 24.
`Raw.frameAt?` includes physically present frames after a checksum or salt
failure. `Checked.frameAt?` exposes only the maximal valid prefix.
`Checked.read?` accepts a valid header even with a damaged tail.
`readWhole?` requires EOF exactly after the valid frames, which can include
uncommitted transactions. A header-only WAL can meet this wire profile.
Use the existing `recognizeCommitted?` for a commit at EOF.

`Wal.Log` denotes all inputs satisfying `Wire.Valid` for that summary.
A bare `Wal.Snapshot` has an image exactly when it is coherent.
`visible?_iff` characterizes the budget and coherence checks at the last
commit, including coverage of pages absent from the log. Earlier coherent
marks can be wrapped directly in `Snapshot.Visible`. Computing the image
materializes the database and can search the log for each page. No claim
is made about base provenance, live locks, durability or database integrity.

## Coverage and checks

The scope is the main file and detached WAL. Freelist, pointer-map and
lock-byte pages are available as full physical pages. Decoded freelist
trunks, pointer-map entries, rollback journals, WAL-index structures,
tree/query evidence and the narrower `TableLeaf` model have no new instances
here. Row and record instances come from the separate reader modules. A page's role, key ordering, schema, record semantics
and global ownership require separate evidence.

The [page checks](../../../Silmaril/Formats/Sqlite/BTree/Wire/Blob/Checks.lean)
and [WAL checks](../../../Silmaril/Formats/Sqlite/Wal/Wire/Blob/Checks.lean)
use stock SQLite 3.54.1 [B-tree](../../../Silmaril/Formats/Sqlite/Integrity/Interior/data/README.md),
[overflow](../../../Silmaril/Formats/Sqlite/Integrity/Overflow/data/README.md)
and [WAL/checkpoint](../../../Silmaril/Formats/Sqlite/Wal/Fixtures/data/README.md)
fixtures. They supplement the kernel proofs with executed byte comparisons,
malformed inputs and size boundaries.

```sh
lake build --wfail +Silmaril.Formats.Sqlite.File.Image.Blob.Axioms
lake env leanchecker --fresh Silmaril.Formats.Sqlite.File.Image.Blob.Axioms
```

SQLite specifies the [database header](https://sqlite.org/fileformat.html#the_database_header),
[B-tree pages](https://sqlite.org/fileformat.html#b_tree_pages),
[overflow pages](https://sqlite.org/fileformat.html#cell_payload_overflow_pages)
and [WAL](https://sqlite.org/fileformat.html#wal_file_format).
