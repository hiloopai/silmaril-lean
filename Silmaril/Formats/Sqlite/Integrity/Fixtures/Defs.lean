module
public import Silmaril.Formats.Sqlite.Integrity.ForeignKey.Defs
public import Silmaril.Formats.Sqlite.Integrity.Check.Defs

/-! # Synthetic decoded fixtures

Small decoded databases built from rows, mirroring the stock-SQLite fixture
`data/valid.db` (same schema, rows and page numbering): page 1 is the
schema, pages 2–6 the roots of `p`, `pc`, `q`, `qp` and `qs`. Variants change
one aspect each. `Fixtures/Thms.lean` states their verdicts. -/
@[expose] public section
namespace Silmaril.Formats.Sqlite.Integrity.Fixtures

open Silmaril.Formats.Sqlite.Integrity

def sqlP : String := "CREATE TABLE p(id INTEGER PRIMARY KEY,c INTEGER NOT NULL)"
def sqlPc : String := "CREATE UNIQUE INDEX pc ON p(c)"
def sqlQ : String := "CREATE TABLE q(id INTEGER PRIMARY KEY,p INTEGER REFERENCES p(id),s INTEGER)"
def sqlQp : String := "CREATE INDEX qp ON q(p)"
def sqlQs : String := "CREATE UNIQUE INDEX qs ON q(s)"

/-- What a schema reader makes of the fixture schema: `p(id, c)` with `id`
the rowid alias and `c` NOT NULL; `q(id, p, s)` with `p` referencing `p.id`;
UNIQUE `pc` on `p.c`; `qp` on `q.p`; UNIQUE `qs` on `q.s`. -/
def interp : Interpretation := fun row =>
  if row.sql = sqlP then some (.table ⟨2, some 0, [1], []⟩)
  else if row.sql = sqlPc then some (.index ⟨[1], true⟩)
  else if row.sql = sqlQ then some (.table ⟨3, some 0, [], [⟨1, "p", 0⟩]⟩)
  else if row.sql = sqlQp then some (.index ⟨[1], false⟩)
  else if row.sql = sqlQs then some (.index ⟨[2], true⟩)
  else none

/-- A fixture cell's on-page size: a nominal two header bytes plus one per
value, at least four. -/
def cellSize (record : List Value) : Nat := max 4 (record.length + 2)

/-- Cells packed downward from `stop`, in pointer order. -/
def packCells (stop : Nat) : List (Option Int64 × List Value) → List Cell
  | [] => []
  | (rowid, record) :: rest =>
    let offset := stop - cellSize record
    ⟨offset, cellSize record, cellSize record - 2, rowid, record⟩ :: packCells offset rest

/-- A leaf page with no fragments: cells packed at the end of the usable area. -/
def packedLeaf (usable : Nat) (kind : LeafKind) (entries : List (Option Int64 × List Value)) :
    Leaf :=
  let cells := packCells usable entries
  let start := (cells.map Cell.offset).foldl min usable
  { kind, firstFreeblock := 0, contentStartField := if start = 65536 then 0 else start,
    fragmented := 0, cells, reservedTail := [], unallocated := [] }

def tableLeaf (usable : Nat) (rows : List (Int64 × List Value)) : Page :=
  .leaf (packedLeaf usable .table (rows.map fun (rowid, values) => (some rowid, values)))

def indexLeaf (usable : Nat) (entries : List (List Value)) : Page :=
  .leaf (packedLeaf usable .index (entries.map fun entry => (none, entry)))

def schemaEntry (type name table : String) (root : Int64) (sql : String) : List Value :=
  [.text type, .text name, .text table, .integer root, .text sql]

def schemaPage (usable : Nat) : Page :=
  tableLeaf usable [
    (1, schemaEntry "table" "p" "p" 2 sqlP), (2, schemaEntry "index" "pc" "p" 3 sqlPc),
    (3, schemaEntry "table" "q" "q" 4 sqlQ), (4, schemaEntry "index" "qp" "q" 5 sqlQp),
    (5, schemaEntry "index" "qs" "q" 6 sqlQs)]

def pRows : List (Int64 × List Value) := [(1, [.null, .integer 10]), (2, [.null, .integer 20])]
def pcEntries : List (List Value) := [[.integer 10, .integer 1], [.integer 20, .integer 2]]
def qRows : List (Int64 × List Value) :=
  [(1, [.null, .integer 1, .integer 5]), (2, [.null, .null, .null]), (3, [.null, .integer 2, .null])]
def qpEntries : List (List Value) :=
  [[.null, .integer 2], [.integer 1, .integer 1], [.integer 2, .integer 3]]
def qsEntries : List (List Value) :=
  [[.null, .integer 2], [.null, .integer 3], [.integer 5, .integer 1]]

/-- The header of a fixture with `pageCount` pages of the given page-size
field and reserved bytes. -/
def header (pageSizeField reserved pageCount : Nat) : Header :=
  { pageSizeField, writeVersion := 1, readVersion := 1, reserved, changeCounter := 1,
    pageCount, freelistTrunk := 0, freelistCount := 0, schemaFormat := 4, largestRoot := 0,
    encoding := 1, incrementalVacuum := 0, versionValidFor := 1 }

def pagesWith (usable : Nat) (p pc q qp qs : Page) : List Page :=
  [schemaPage usable, p, pc, q, qp, qs]

def database (pages : List Page) : Database :=
  ⟨header 512 0 pages.length, pages.length * 512, pages⟩

/-- The valid fixture. -/
def valid : Database :=
  database (pagesWith 512 (tableLeaf 512 pRows) (indexLeaf 512 pcEntries)
    (tableLeaf 512 qRows) (indexLeaf 512 qpEntries) (indexLeaf 512 qsEntries))

def setPage (db : Database) (number : Nat) (page : Page) : Database :=
  { db with pages := db.pages.set (number - 1) page }

def mapLeaf (db : Database) (number : Nat) (f : Leaf → Leaf) : Database :=
  match db.leaf? number with
  | some leaf => setPage db number (.leaf (f leaf))
  | none => db

def mapCells (db : Database) (number : Nat) (f : List Cell → List Cell) : Database :=
  mapLeaf db number fun leaf => { leaf with cells := f leaf.cells }

/-! ## Index entry counts: checked by both profiles -/

/-- `qp` lacks the entry for row 3: two entries for three rows. -/
def indexMissing : Database :=
  setPage valid 5 (indexLeaf 512 [[.null, .integer 2], [.integer 1, .integer 1]])

/-- `qp` holds every expected entry plus one for a nonexistent row 9: every
row is found, but there are four entries for three rows. -/
def indexExtra : Database :=
  setPage valid 5 (indexLeaf 512 [[.null, .integer 2], [.integer 1, .integer 1],
    [.integer 2, .integer 3], [.integer 3, .integer 9]])

/-! ## Quick-only semantic mismatches (equal cardinality) -/

/-- `qp` records the value 7 for row 1, which holds 1: three entries for
three rows, but row 1's entry is missing. -/
def indexWrongValue : Database :=
  setPage valid 5 (indexLeaf 512 [[.null, .integer 2], [.integer 2, .integer 3],
    [.integer 7, .integer 1]])

/-- Rows 1 and 2 of `p` share the UNIQUE value 10; `pc` matches the rows. -/
def duplicateUnique : Database :=
  setPage (setPage valid 2 (tableLeaf 512 [(1, [.null, .integer 10]), (2, [.null, .integer 10])]))
    3 (indexLeaf 512 [[.integer 10, .integer 1], [.integer 10, .integer 2]])

/-- `qp`'s entries are the expected ones out of order: a format error that
neither profile checks directly. -/
def indexUnordered : Database :=
  setPage valid 5 (indexLeaf 512 [[.integer 1, .integer 1], [.null, .integer 2],
    [.integer 2, .integer 3]])

/-! ## Row constraints -/

/-- Row 2 of `p` holds NULL in the NOT NULL column `c`; `pc` matches. -/
def notNullViolation : Database :=
  setPage (setPage valid 2 (tableLeaf 512 [(1, [.null, .integer 10]), (2, [.null, .null])]))
    3 (indexLeaf 512 [[.null, .integer 2], [.integer 10, .integer 1]])

/-! ## Geometry and pages -/

/-- A page-size field of 1000, not a power of two. -/
def badPageSize : Database := { valid with header := { valid.header with pageSizeField := 1000 } }

/-- The page-size field 1 denotes 65536-byte pages. -/
def largePages : Database :=
  ⟨header 1 0 6, 6 * 65536, pagesWith 65536 (tableLeaf 65536 pRows) (indexLeaf 65536 pcEntries)
    (tableLeaf 65536 qRows) (indexLeaf 65536 qpEntries) (indexLeaf 65536 qsEntries)⟩

/-- The second cell of `p` starts two bytes into the first. -/
def overlappingCells : Database :=
  mapCells valid 2 fun
    | [first, second] => [first, { second with offset := first.offset + 2 }]
    | cells => cells

/-- `p`'s fragment count is 1 although the content area has no gap. -/
def badFragments : Database := mapLeaf valid 2 fun leaf => { leaf with fragmented := 1 }

/-- `p`'s cells are in descending rowid order. -/
def rowidOrder : Database := mapCells valid 2 List.reverse

/-- An index cell whose record has no column ("Bad cell header size"). -/
def emptyRecord : Database :=
  mapCells valid 5 fun
    | first :: rest => { first with record := [] } :: rest
    | [] => []

/-- A seventh page that no schema object owns ("never used"). -/
def orphanPage : Database := database (valid.pages ++ [indexLeaf 512 []])

/-! ## Unsupported versus invalid -/

/-- `qp`'s root is an interior page: outside the slice. -/
def interiorRoot : Database := setPage valid 5 (.interior .index)

/-- `qp`'s root has page type 7: not a b-tree page. -/
def badPageType : Database := setPage valid 5 (.other 7)

/-- A cell of `p` whose payload spills to overflow pages. -/
def overflowCell : Database :=
  mapCells valid 2 fun
    | first :: rest => { first with payloadLength := 1000 } :: rest
    | [] => []

/-- A WAL-mode header. -/
def walHeader : Database :=
  { valid with header := { valid.header with readVersion := 2, writeVersion := 2 } }

/-- The interpretation without `qs`: its schema row is outside the language. -/
def interpWithoutQs : Interpretation := fun row => if row.sql = sqlQs then none else interp row

/-! ## Byte-region knobs -/

/-- Four reserved bytes per page; page 2's last one is 1. -/
def reservedTail : Database :=
  let tail : List UInt8 := [0, 0, 0, 0]
  let withTail : Page → Page
    | .leaf leaf => .leaf { leaf with reservedTail := tail }
    | page => page
  let pages := (pagesWith 508 (tableLeaf 508 pRows) (indexLeaf 508 pcEntries)
    (tableLeaf 508 qRows) (indexLeaf 508 qpEntries) (indexLeaf 508 qsEntries)).map withTail
  mapLeaf ⟨header 512 4 6, 6 * 512, pages⟩ 2 fun leaf => { leaf with reservedTail := [0, 0, 0, 1] }

/-- A nonzero byte in page 2's unallocated region. -/
def dirtyUnallocated : Database := mapLeaf valid 2 fun leaf => { leaf with unallocated := [0, 7, 0] }

/-- `count` bytes after the last page. -/
def trailing (count : Nat) : Database := { valid with fileLength := valid.fileLength + count }

def strict : Policy := { trailing := .exact, reservedTail := .zero, unallocated := .zero }

/-! ## Foreign keys -/

/-- Row 2 of `q` references `p` row 99, which does not exist; `qp` matches. -/
def danglingReference : Database :=
  setPage (setPage valid 4 (tableLeaf 512 [(1, [.null, .integer 1, .integer 5]),
      (2, [.null, .integer 99, .null]), (3, [.null, .integer 2, .null])]))
    5 (indexLeaf 512 [[.integer 1, .integer 1], [.integer 2, .integer 3], [.integer 99, .integer 2]])

end Silmaril.Formats.Sqlite.Integrity.Fixtures
