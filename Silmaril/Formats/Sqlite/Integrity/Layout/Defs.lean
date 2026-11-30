module
public import Silmaril.Formats.Sqlite.Integrity.Check.Defs
public import Silmaril.Formats.Sqlite.Record.Defs

/-! # The decoder contract: what a decoded database means in the file

`Realizes file db` states, field by field, which bytes of `file` each part of
`db` denotes. It is the contract for any decoder or witness: the checks of
`Check/Defs.lean` say something about a file only through a `db` realizing it.
`Layout/Thms.lean` proves that a file has at most one realizing database, so a
verdict on a realized witness is a verdict on the file.

Fixed-width header and page fields are stated directly as big-endian reads.
Varints and record payloads reuse the existing readers
(`Silmaril.Formats.Sqlite.Varint.readNat?`, `Record.parse?` and
`Record.Column.value?` with UTF-8 text): they are the trusted record-decoder
boundary. Framing and value decoding are separate. The cell's extent and the
record header's column count come from `Record.parse?`. Each column's value
comes from `Record.Column.value?`, which yields nothing for TEXT bytes that are
not UTF-8. That column is recorded as `none`, which makes the database
`unsupported` (`LogicalSupported.decoded`) and never physically invalid. No overflow chain, freeblock list or interior page is read. Byte
offsets inside a page are relative to the page start; every cell read stays
inside the page's usable prefix, so a cell running into the reserved tail is
unreadable rather than read from it. -/
@[expose] public section
namespace Silmaril.Formats.Sqlite.Integrity

/-- The whole file as a view. -/
abbrev fileView (file : Bytes) : File.View := File.View.ofBytes file

/-- The first `count` bytes of a view, or all of it when shorter. -/
def usablePrefix (view : File.View) (count : Nat) : File.View :=
  ⟨view.source, view.start, min count view.length, by have := view.bounded; omega⟩

/-- The database header fields at their offsets, after the magic string and
the fixed payload fractions 64, 32, 32 without which SQLite does not open the
file. -/
structure HeaderAt (file : Bytes) (header : Header) : Prop where
  magic : ∀ i < 16, (fileView file).get? i = File.headerMagic[i]?
  fractions : (fileView file).be? 21 3 = some (64 * 65536 + 32 * 256 + 32)
  pageSizeField : (fileView file).be? 16 2 = some header.pageSizeField
  writeVersion : (fileView file).be? 18 1 = some header.writeVersion
  readVersion : (fileView file).be? 19 1 = some header.readVersion
  reserved : (fileView file).be? 20 1 = some header.reserved
  changeCounter : (fileView file).be? 24 4 = some header.changeCounter
  pageCount : (fileView file).be? 28 4 = some header.pageCount
  freelistTrunk : (fileView file).be? 32 4 = some header.freelistTrunk
  freelistCount : (fileView file).be? 36 4 = some header.freelistCount
  schemaFormat : (fileView file).be? 44 4 = some header.schemaFormat
  largestRoot : (fileView file).be? 52 4 = some header.largestRoot
  encoding : (fileView file).be? 56 4 = some header.encoding
  incrementalVacuum : (fileView file).be? 64 4 = some header.incrementalVacuum
  versionValidFor : (fileView file).be? 92 4 = some header.versionValidFor

instance (file : Bytes) (header : Header) : Decidable (HeaderAt file header) :=
  decidable_of_iff (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
    ⟨fun ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n, o⟩ => ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n, o⟩,
      fun ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n, o⟩ => ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n, o⟩⟩

/-- Page `number`'s bytes, when the whole page lies in the file. -/
def pageView? (file : Bytes) (header : Header) (number : Nat) : Option File.View :=
  (fileView file).sub? ((number - 1) * header.pageSize) header.pageSize

/-- Page `number`'s page-type byte, when present. -/
def pageType? (file : Bytes) (header : Header) (number : Nat) : Option Nat :=
  (pageView? file header number).bind fun page =>
    (page.get? (headerOffset number)).map UInt8.toNat

/-- A leaf cell's header: payload length, rowid (table leaves) and the offset
of the payload, read with the varint reader. -/
def cellHeader? (usable : File.View) (kind : LeafKind) (offset : Nat) :
    Option (Nat × Option Int64 × Nat) :=
  match kind with
  | .table => do
    let (length, keyAt) ← Varint.readNat? usable offset
    let (key, payloadAt) ← Varint.readNat? usable keyAt
    pure (length, some (Int64.ofInt (File.signed 8 key)), payloadAt)
  | .index => do
    let (length, payloadAt) ← Varint.readNat? usable offset
    pure (length, none, payloadAt)

/-- The decoded cell at `offset` of a page whose usable prefix is `usable`.

Framing: the cell header, the payload inside the usable prefix, and a record
header and body that `Record.parse?` accepts. A cell without such framing is
the empty cell, with size 0, which the layout rejects. That covers a header
or payload running past the usable prefix, a malformed record header, and an
empty payload, which has no record header. The last two are stricter than
stock `checkTreePage`, which checks only that a non-empty payload's header
size is at least 2 (`sqlite3.c` 83764) and leaves the rest of the record to
the row checks.

Values: each column is decoded on its own, so a column the value reader
cannot decode (TEXT that is not UTF-8) is `none`, and the cell keeps its
framing. A spilled cell keeps its header fields, with size 0 and no fields
(outside the supported domain). -/
def cellAt (usable : File.View) (kind : LeafKind) (usableSize offset : Nat) : Cell :=
  let unreadable : Cell := ⟨offset, 0, 0, none, []⟩
  match cellHeader? usable kind offset with
  | none => unreadable
  | some (length, rowid, payloadAt) =>
    if length ≤ kind.maxLocal usableSize then
      match (usable.sub? payloadAt length).bind Record.parse? with
      | some parsed => ⟨offset, max 4 (payloadAt + length - offset), length, rowid,
          parsed.columns.toList.map (Record.Column.value? .utf8)⟩
      | none => unreadable
    else ⟨offset, 0, length, rowid, []⟩

/-- The page offsets in `[start, stop)` covered by no cell, ascending. -/
def uncovered (cells : List Cell) (start stop : Nat) : List Nat :=
  (List.range' start (stop - start)).filter fun offset =>
    cells.all fun cell => !(decide (cell.offset ≤ offset) && decide (offset < cell.stop))

/-- A leaf page's meaning in its bytes: the eight-byte leaf header, the cell
pointers in order, each cell as `cellAt` reads it at its pointer, and the
reserved-tail and unallocated bytes. -/
structure LeafAt (page : File.View) (usableSize number : Nat) (leaf : Leaf) : Prop where
  type : page.get? (headerOffset number) = some (UInt8.ofNat leaf.kind.typeByte)
  firstFreeblock : page.be? (headerOffset number + 1) 2 = some leaf.firstFreeblock
  cellCount : page.be? (headerOffset number + 3) 2 = some leaf.cells.length
  contentStart : page.be? (headerOffset number + 5) 2 = some leaf.contentStartField
  fragmented : page.be? (headerOffset number + 7) 1 = some leaf.fragmented
  cells : ∀ i (h : i < leaf.cells.length),
    page.be? (headerOffset number + 8 + 2 * i) 2 = some leaf.cells[i].offset ∧
      leaf.cells[i] = cellAt (usablePrefix page usableSize) leaf.kind usableSize leaf.cells[i].offset
  reservedTail : leaf.reservedTail =
    (List.range' usableSize (page.length - usableSize)).filterMap page.get?
  unallocated : leaf.unallocated =
    (uncovered leaf.cells (leaf.pointerEnd number) usableSize).filterMap page.get?

instance (page : File.View) (usableSize number : Nat) (leaf : Leaf) :
    Decidable (LeafAt page usableSize number leaf) :=
  decidable_of_iff (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
    ⟨fun ⟨a, b, c, d, e, f, g, h⟩ => ⟨a, b, c, d, e, f, g, h⟩,
      fun ⟨a, b, c, d, e, f, g, h⟩ => ⟨a, b, c, d, e, f, g, h⟩⟩

/-- A page's meaning, selected by its page-type byte. -/
def PageAt (file : Bytes) (header : Header) (number : Nat) : Page → Prop
  | .absent => pageType? file header number = none
  | .interior kind => pageType? file header number = some kind.interiorTypeByte
  | .other byte => pageType? file header number = some byte ∧ byte ∉ [2, 5, 10, 13]
  | .leaf leaf => ∃ page ∈ pageView? file header number, LeafAt page header.usableSize number leaf

instance (file : Bytes) (header : Header) (number : Nat) (page : Page) :
    Decidable (PageAt file header number page) := by
  cases page <;> unfold PageAt <;> infer_instance

/-- The decoder contract: `db` is what `file` denotes, for the header's page
count. -/
structure Realizes (file : Bytes) (db : Database) : Prop where
  header : HeaderAt file db.header
  fileLength : db.fileLength = file.length
  pageCount : db.pages.length = db.header.pageCount
  pages : ∀ entry ∈ db.pages.zipIdx 1, PageAt file db.header entry.2 entry.1

instance (file : Bytes) (db : Database) : Decidable (Realizes file db) :=
  decidable_of_iff (_ ∧ _ ∧ _ ∧ _)
    ⟨fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩⟩

/-! ## Checking files through an untrusted decoder -/

/-- A verdict on a file: either no realizing database was supplied, or the
check's verdict on the realizing database. -/
inductive FileVerdict where
  | undecoded
  | checked (verdict : Verdict)
  deriving DecidableEq, Repr

/-- Check the database a decoder claims `file` denotes. The claim is checked
against `Realizes`, so the decoder is untrusted; a decoder that fails gives
no verdict. -/
def checkFile (decode : Bytes → Option Database) (profile : Profile) (policy : Policy)
    (interp : Interpretation) (file : Bytes) : FileVerdict :=
  match decode file with
  | some db => if decide (Realizes file db) then .checked (check profile policy interp db) else .undecoded
  | none => .undecoded

end Silmaril.Formats.Sqlite.Integrity
