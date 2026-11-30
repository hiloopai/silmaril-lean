module
public import Silmaril.Formats.Sqlite.Defs
public import Mathlib.Order.WithBot

/-! # Decoded inputs of the abstract SQLite integrity checks

The checks in `Silmaril.Formats.Sqlite.Integrity` run on a `Database`: the
header fields, page shapes, leaf cells and decoded records that a decoder read
from a database file. `Layout/Defs.lean` states, independently of any decoder,
what each field means in the file bytes (the decoder contract), and
`README.md` lists the supported scope and what is excluded.

Every number here is the raw decoded value. Nothing is normalized or
defaulted: a field that a valid database must zero is checked, not assumed. -/
@[expose] public section
namespace Silmaril.Formats.Sqlite.Integrity

/-- The database-header fields this slice reads, as raw unsigned big-endian
numbers at their file offsets. -/
structure Header where
  /-- Offset 16, two bytes. The value 1 stands for 65536. -/
  pageSizeField : Nat
  /-- Offset 18: 1 for rollback journal, 2 for WAL. -/
  writeVersion : Nat
  /-- Offset 19: 1 for rollback journal, 2 for WAL. -/
  readVersion : Nat
  /-- Offset 20: bytes reserved at the end of every page. -/
  reserved : Nat
  /-- Offset 24: file change counter. -/
  changeCounter : Nat
  /-- Offset 28: in-header database size in pages. -/
  pageCount : Nat
  /-- Offset 32: first freelist trunk page. -/
  freelistTrunk : Nat
  /-- Offset 36: number of freelist pages. -/
  freelistCount : Nat
  /-- Offset 44: schema format number. -/
  schemaFormat : Nat
  /-- Offset 52: largest root page (nonzero in auto-vacuum databases). -/
  largestRoot : Nat
  /-- Offset 56: text encoding (1 is UTF-8). -/
  encoding : Nat
  /-- Offset 64: incremental-vacuum flag. -/
  incrementalVacuum : Nat
  /-- Offset 92: change counter at which `pageCount` was written. -/
  versionValidFor : Nat
  deriving DecidableEq, Repr

/-- The page size a header field denotes: SQLite stores 65536 as 1. -/
def pageSizeOfField (field : Nat) : Nat := if field = 1 then 65536 else field

/-- The cell-content start a page-header field denotes: 0 stands for 65536. -/
def contentStartOfField (field : Nat) : Nat := if field = 0 then 65536 else field

namespace Header
def pageSize (header : Header) : Nat := pageSizeOfField header.pageSizeField
/-- Bytes of each page available to b-tree content. -/
def usableSize (header : Header) : Nat := header.pageSize - header.reserved
/-- Bytes the header's pages occupy at the start of the file. -/
def logicalLength (header : Header) : Nat := header.pageCount * header.pageSize
end Header

/-- The two b-tree leaf layouts in scope. -/
inductive LeafKind where
  | table
  | index
  deriving DecidableEq, Repr

namespace LeafKind
/-- Page-type byte of a leaf: 13 for a table, 10 for an index. -/
def typeByte : LeafKind → Nat
  | .table => 13
  | .index => 10
/-- Page-type byte of an interior page: 5 for a table, 2 for an index. -/
def interiorTypeByte : LeafKind → Nat
  | .table => 5
  | .index => 2
/-- The largest payload a leaf cell keeps entirely on its page (SQLite's
`maxLocal`/`maxLeaf`). Larger payloads spill to overflow pages. -/
def maxLocal (kind : LeafKind) (usable : Nat) : Nat :=
  match kind with
  | .table => usable - 35
  | .index => (usable - 12) * 64 / 255 - 23
end LeafKind

/-- A decoded leaf cell, listed in cell-pointer order. `offset` is the value of
its cell pointer and `size` its on-page byte count (at least 4: SQLite pads
smaller cells). `rowid` is present exactly for table-leaf cells. A cell whose
payload spills (`payloadLength > maxLocal`) has `size = 0` and `fields = []`:
the slice does not read overflow chains.

The framing (`offset`, `size`, `payloadLength`, `rowid`, and the column count
`fields.length` from the record header) is separate from value decoding.
`fields` holds one entry per column of the record header: the decoded value,
or `none` when the value reader cannot decode it. In a parsed record that
happens exactly for TEXT bytes that are not valid UTF-8. SQLite stores TEXT
bytes without checking them, so such a record is physically well-formed. It is
only outside this slice's value decoding (`LogicalSupported.decoded`). -/
structure Cell where
  offset : Nat
  size : Nat
  payloadLength : Nat
  rowid : Option Int64
  fields : List (Option Value)
  deriving DecidableEq

/-- Every column of the cell's record has a decoded value. -/
def Cell.Decoded (cell : Cell) : Prop := ∀ field ∈ cell.fields, field.isSome

instance (cell : Cell) : Decidable cell.Decoded := by unfold Cell.Decoded; infer_instance

/-- The cell's decoded values. They are meaningful only for a `Decoded` cell;
every logical check runs behind that support condition. -/
def Cell.record (cell : Cell) : List Value := cell.fields.filterMap id

/-- A decoded leaf page. `reservedTail` holds the page's bytes in
`[usable, pageSize)` and `unallocated` the bytes of `[pointerEnd, usable)` that
lie in no cell, in ascending offset order. -/
structure Leaf where
  kind : LeafKind
  firstFreeblock : Nat
  contentStartField : Nat
  fragmented : Nat
  cells : List Cell
  reservedTail : List UInt8
  unallocated : List UInt8
  deriving DecidableEq

/-- What a page is, by its page-type byte. `absent` pages lie (partly) past the
end of the file. -/
inductive Page where
  | leaf (leaf : Leaf)
  | interior (kind : LeafKind)
  | other (typeByte : Nat)
  | absent
  deriving DecidableEq

/-- Interior pages are recognized but outside the slice. -/
def Page.IsInterior : Page → Prop
  | .interior _ => True
  | _ => False

instance (page : Page) : Decidable page.IsInterior := by
  cases page <;> unfold Page.IsInterior <;> infer_instance

def Page.leaf? : Page → Option Leaf
  | .leaf contents => some contents
  | _ => none

/-- A decoded database: `pages[i]` is page `i+1`. -/
structure Database where
  header : Header
  fileLength : Nat
  pages : List Page
  deriving DecidableEq

namespace Database
def page? (db : Database) (number : Nat) : Option Page :=
  if number = 0 then none else db.pages[number - 1]?
def leaf? (db : Database) (number : Nat) : Option Leaf :=
  (db.page? number).bind Page.leaf?
def leaves (db : Database) : List Leaf := db.pages.filterMap Page.leaf?
/-- Cells of the leaf at `root` when it has the expected kind, else none. -/
def cellsAt (db : Database) (kind : LeafKind) (root : Nat) : List Cell :=
  match db.leaf? root with
  | some found => if found.kind = kind then found.cells else []
  | none => []
end Database

/-! ## Schema interpretation (trusted boundary) -/

/-- A `sqlite_schema` row: type, name, tbl_name, rootpage, sql. -/
structure SchemaRow where
  type : String
  name : String
  tableName : String
  rootPage : Nat
  sql : String
  deriving DecidableEq, Repr

/-- A schema row in the supported shape: three texts, a nonnegative integer
and a text. Rows with a NULL `sql` (automatic indexes) are outside it. -/
def SchemaRow.ofRecord? : List Value → Option SchemaRow
  | [.text type, .text name, .text table, .integer root, .text sql] =>
    if 0 ≤ root.toInt then some ⟨type, name, table, root.toInt.toNat, sql⟩ else none
  | _ => none

/-- A single-column foreign key: `column` of the child references
`parentColumn` of table `parent`. -/
structure ForeignKey where
  column : Nat
  parent : String
  parentColumn : Nat
  deriving DecidableEq, Repr

/-- The restricted meaning of a `CREATE TABLE` statement: an ordinary,
non-STRICT rowid table `name` with `arity` columns, an optional INTEGER
PRIMARY KEY column (whose record slot holds NULL and whose value is the
rowid), NOT NULL columns and foreign keys. No CHECK, DEFAULT-dependent,
generated, collated, STRICT or WITHOUT ROWID features.

Column affinity is part of the meaning, because the stock checks test it in
both profiles even without STRICT (`sqlite3.c` 147245, 147323–147350). Only
two affinities are in the language. `integerAffinity` lists the columns
declared with a type that gives INTEGER affinity (`INTEGER`, as in the
fixtures). Every other column has BLOB affinity: it is declared with no type,
and stock SQLite checks no type for it. A column with any other declared type
(TEXT, REAL, NUMERIC affinity) is outside the language, so the interpretation
must return `none`. The INTEGER PRIMARY KEY column is never type-checked. -/
structure TableDef where
  name : String
  arity : Nat
  rowidAlias : Option Nat
  integerAffinity : List Nat
  notNull : List Nat
  foreignKeys : List ForeignKey
  deriving DecidableEq, Repr

/-- The restricted meaning of a `CREATE [UNIQUE] INDEX name ON table(…)`
statement: ordinary ascending column references (no expressions, collations,
DESC or WHERE). -/
structure IndexDef where
  name : String
  table : String
  columns : List Nat
  unique : Bool
  deriving DecidableEq, Repr

inductive Definition where
  | table (table : TableDef)
  | index (index : IndexDef)
  deriving DecidableEq, Repr

namespace Definition
/-- The object name the SQL declares. -/
def name : Definition → String
  | .table definition => definition.name
  | .index definition => definition.name
/-- The table the SQL attaches the object to: a table's own name, an index's
`ON` table. -/
def tableName : Definition → String
  | .table definition => definition.name
  | .index definition => definition.table
end Definition

/-- The trusted schema reader: what a schema row's `sql` text means, or none
when it is outside the restricted language. It sees only the SQL, not the
row's `type`, `name` or `tbl_name` columns. Those are checked against the
names the SQL declares (`Object.Agrees`). Integrity verdicts are relative to
it. -/
abbrev Interpretation := String → Option Definition

/-- A schema row together with its interpreted definition. -/
structure Object where
  row : SchemaRow
  definition : Definition
  deriving DecidableEq

/-! ## Policy knobs -/

/-- What may follow the header's pages in the file. The pages themselves must
always fit in the file. -/
inductive Trailing where
  | exact
  | wholePages
  | anyBytes
  deriving DecidableEq, Repr

/-- A restriction on the contents of a byte region. -/
inductive ByteRule where
  | any
  | zero
  deriving DecidableEq, Repr

/-- Independent tightenings above the mandatory bounds checks. The defaults
impose nothing: no zeroing is implied. -/
structure Policy where
  trailing : Trailing := .anyBytes
  reservedTail : ByteRule := .any
  unallocated : ByteRule := .any
  deriving DecidableEq, Repr

/-! ## Restricted key domain -/

/-- Integers and NULL, ordered as SQLite's record comparison orders them:
NULL first, then integers numerically. -/
abbrev Scalar := WithBot Int

def Value.scalar? : Value → Option Scalar
  | .null => some ⊥
  | .integer value => some (value.toInt : Scalar)
  | _ => none

/-! ## Value classes the row checks distinguish -/

def Value.isText : Value → Bool
  | .text _ => true
  | _ => false

/-- A REAL whose bits are an IEEE-754 NaN. SQLite reads a stored NaN as NULL
(`sqlite3VdbeSerialGet7`, `sqlite3.c` 91540), and the NOT NULL check loads
REAL values to catch it (147285–147291). -/
def Value.isNaN : Value → Bool
  | .real bits => ((bits >>> 52) &&& 0x7ff) == 0x7ff && (bits &&& 0xfffffffffffff) != 0
  | _ => false

end Silmaril.Formats.Sqlite.Integrity
