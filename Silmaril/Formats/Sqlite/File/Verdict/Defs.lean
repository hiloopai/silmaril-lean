module
public import Silmaril.Formats.Sqlite.File.Defs

/-! # Typed verdicts for the database file reader

`File.parse?` returns `none` both for files that stock SQLite 3.54.1 rejects and
for files it accepts but this reader does not admit. `verdict` separates them:

* `ok image`: exactly `parse? source = some image`;
* `invalid reason`: a cited stock check rejects the file, at open (`lockBtree`),
  when it reads the schema (`sqlite3InitOne`), or in `PRAGMA integrity_check`;
* `unsupported reason`: this reader declines the file, and no cited stock check
  rejects it. Most reasons are checks stricter than stock, which accepts the
  file; `short` and `pageLimit` make no claim about stock.

An invalid condition takes precedence over an unsupported one. The conditions
read the raw header fields, so they are stated independently of `parse?`.
Lines `c:N` are lines of the vendored `sqlite3.c`
(`corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c`). These
classifications cite the stock source; they are not theorems about it.
-/

@[expose] public section
namespace Silmaril.Formats.Sqlite.File

/-- A header field: `width` big-endian bytes at `offset`, or `0` out of range. -/
def fieldD (source : Bytes) (offset width : Nat) : Nat :=
  ((View.ofBytes source).be? offset width).getD 0

/-- The magic string, as `parseHeader?` checks it. -/
def magicOk (source : Bytes) : Bool :=
  (List.range 16).all fun i => (View.ofBytes source).get? i == headerMagic[i]?

/-- Bytes 72–91 are zero, as `parseHeader?` checks them. -/
def reservedZoneZero (source : Bytes) : Bool :=
  (List.range 20).all fun i => (View.ofBytes source).get? (72 + i) == some 0

/-- The page size, with the encoding `1` meaning 65536. Stock computes
`page1[16]<<8 | page1[17]<<16` (c:76128); both agree on every valid size and
reject the same encodings. -/
def rawPageSize (source : Bytes) : Nat :=
  let encoded := fieldD source 16 2
  if encoded == 1 then 65536 else encoded

/-- Stock's page count of the file, rounding a partial last page up (c:62318). -/
def fileCount (source : Bytes) : Nat :=
  (source.length + rawPageSize source - 1) / rawPageSize source

/-- The header page count is authoritative: nonzero, with a change counter equal
to the version-valid-for number (c:76057). -/
def headerCountValid (source : Bytes) : Bool :=
  fieldD source 28 4 != 0 && fieldD source 24 4 == fieldD source 92 4

/-- Stock's database page count `nPage` (c:76055–76058). -/
def stockPageCount (source : Bytes) : Nat :=
  if headerCountValid source then fieldD source 28 4 else fileCount source

/-- A condition under which a cited stock check rejects the file. -/
inductive Invalid where
  /-- The first 16 bytes are not the magic string: `SQLITE_NOTADB` (c:76071). -/
  | magic
  /-- The page size is not a power of two from 512 to 65536: `SQLITE_NOTADB`
  (c:76131–76135). -/
  | pageSize
  /-- The read version is above 2: `SQLITE_NOTADB` (c:76086). -/
  | readVersion
  /-- The usable size, page size less reserved bytes, is below 480:
  `SQLITE_NOTADB` (c:76173). -/
  | usableSize
  /-- The payload fractions are not 64, 32 and 32: `SQLITE_NOTADB` (c:76122). -/
  | payloadFractions
  /-- The low byte of the schema format is above 4: "unsupported file format"
  (c:148790–148795). -/
  | schemaFormat
  /-- The authoritative header page count exceeds the file's pages:
  `SQLITE_CORRUPT` (c:76162), unless `PRAGMA writable_schema` is set. -/
  | pageCount
  /-- The first freelist trunk is past the page count: `integrity_check`
  reports "invalid page number" (c:83450, c:83998). -/
  | freelistTrunk
  /-- The freelist count exceeds the page count: `integrity_check` reports a
  wrong size or a bad reference (c:83448–83556). -/
  | freelistCount
  /-- The largest root page is past the page count: `integrity_check` reports
  that the maximum root page disagrees with the header, or a bad reference
  (c:84008–84015). -/
  | largestRoot
  /-- Incremental vacuum is set with a zero largest root page:
  `integrity_check` reports it (c:84016–84020). -/
  | incrementalVacuum
  deriving DecidableEq, Repr

/-- The invalid conditions, in the order `verdict` reports them. -/
def Invalid.all : List Invalid :=
  [.magic, .pageSize, .readVersion, .usableSize, .payloadFractions, .schemaFormat, .pageCount,
    .freelistTrunk, .freelistCount, .largestRoot, .incrementalVacuum]

/-- The raw header condition of an invalid reason. -/
def Invalid.check (source : Bytes) : Invalid → Bool
  | .magic => !magicOk source
  | .pageSize => !validPageSize (rawPageSize source)
  | .readVersion => fieldD source 19 1 > 2
  | .usableSize => validPageSize (rawPageSize source) &&
      decide (rawPageSize source - fieldD source 20 1 < 480)
  | .payloadFractions => fieldD source 21 1 != 64 || fieldD source 22 1 != 32 ||
      fieldD source 23 1 != 32
  | .schemaFormat => fieldD source 44 4 % 256 > 4
  | .pageCount => validPageSize (rawPageSize source) && headerCountValid source &&
      decide (fieldD source 28 4 > fileCount source)
  | .freelistTrunk => validPageSize (rawPageSize source) &&
      decide (fieldD source 32 4 > stockPageCount source)
  | .freelistCount => validPageSize (rawPageSize source) &&
      decide (fieldD source 36 4 > stockPageCount source)
  | .largestRoot => validPageSize (rawPageSize source) &&
      decide (fieldD source 52 4 > stockPageCount source)
  | .incrementalVacuum => fieldD source 52 4 == 0 && fieldD source 64 4 != 0

/-- A condition under which this reader declines a file that no cited stock
check rejects. -/
inductive Unsupported where
  /-- A file shorter than the 100-byte header. `read?` takes a zero-byte file
  as an empty database. Stock counts a nonempty one as one page (c:62318); no
  claim is made. -/
  | short
  /-- The write version is 0. Stock checks only `> 2`, which opens the file
  read-only (c:76083). -/
  | writeVersion
  /-- The read version is 0. Stock checks only `> 2` (c:76086). -/
  | readVersion
  /-- A byte in 72–91 is nonzero. The format documentation reserves them as
  zero; `lockBtree` does not read them. -/
  | reservedZone
  /-- The text encoding is above 3. Stock masks it with `& 3` (c:148755). -/
  | encoding
  /-- The text encoding is 0 with a nonzero schema format. Stock then keeps
  the connection's encoding, UTF-8 by default (c:148750). -/
  | unspecifiedEncoding
  /-- The schema format is above 4 with its low byte at most 4. Stock reads
  only the low byte (c:148790). -/
  | schemaFormat
  /-- The length is not a multiple of the page size. Stock rounds the page
  count up (c:62318). -/
  | partialPage
  /-- The file has more than 4294967294 whole pages. Stock raises its page
  limit to the file's (c:62321–62327); no further claim is made. -/
  | pageLimit
  deriving DecidableEq, Repr

/-- The unsupported conditions, in the order `verdict` reports them. -/
def Unsupported.all : List Unsupported :=
  [.short, .writeVersion, .readVersion, .reservedZone, .encoding, .unspecifiedEncoding,
    .schemaFormat, .partialPage, .pageLimit]

/-- The raw condition of an unsupported reason. -/
def Unsupported.check (source : Bytes) : Unsupported → Bool
  | .short => source.length < 100
  | .writeVersion => fieldD source 18 1 == 0
  | .readVersion => fieldD source 19 1 == 0
  | .reservedZone => !reservedZoneZero source
  | .encoding => fieldD source 56 4 > 3
  | .unspecifiedEncoding => fieldD source 56 4 == 0 && fieldD source 44 4 != 0
  | .schemaFormat => fieldD source 44 4 > 4
  | .partialPage => source.length % rawPageSize source != 0
  | .pageLimit => source.length / rawPageSize source > 4294967294

/-- The reader's verdict on a file. -/
inductive Verdict where
  | ok (image : Image)
  | invalid (reason : Invalid)
  | unsupported (reason : Unsupported)

/-- **The verdict**: `parse?`'s image, else the first invalid condition, else the
first unsupported one. A file shorter than the header is `short`. -/
def verdict (source : Bytes) : Verdict :=
  match parse? source with
  | some image => .ok image
  | none =>
    if source.length < 100 then .unsupported .short else
    match Invalid.all.find? (Invalid.check source) with
    | some reason => .invalid reason
    | none => .unsupported ((Unsupported.all.find? (Unsupported.check source)).getD .short)

end Silmaril.Formats.Sqlite.File
