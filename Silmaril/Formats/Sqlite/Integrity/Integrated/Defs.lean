module
public import Silmaril.Formats.Sqlite.Integrity.Tree.Defs
public import Silmaril.Formats.Sqlite.Integrity.Ownership.Defs
public import Silmaril.Formats.Sqlite.Integrity.Rows.Defs
public import Silmaril.Formats.Sqlite.Integrity.Interior.Thms

/-! # Integrated quick and full verdicts on file bytes, for multi-page rowid tables

`check profile interp file` gives one verdict on a database file's bytes. It
puts together pieces that already exist:

* the header and leaf contracts (`HeaderAt`, `LeafAt`) and the interior
  contract (`Interior.NodeAt`), through the table b-tree walker `Tree.walk?`;
* global page ownership (`Ownership.Exact`, decided by `Ownership.scan`) over
  the page lists of every extracted tree;
* the existing catalog and row predicates (`objectOf?`, `SchemaCellSupported`,
  `Object.Coherent`, `Object.Agrees`, `TableDef.RecordSupported`,
  `TableDef.AffinitySupported`, `TableDef.NotNull`), applied to the rows of
  multi-page trees.

Nothing is read from the bytes here that those modules do not read.

**The class.** The verdict is `pass` or `invalid` only for a file whose
extraction succeeds (`Extracted`). That needs a rollback-journal, UTF-8,
non-auto-vacuum file, a frame from the landed `File.parse?` that agrees with
the header, and a freelist the landed `File.freelist?` reads. The schema
b-tree at page 1 must have a `TableTree`, and so must the root of every table
the schema declares.
Every schema row must be read by the trusted interpretation, every object must
be a table (no index), and no interior page may have freeblocks. Every row must
decode and have the record shape the row checks read. Everything else is
`unsupported`, with a `Gap`. That includes overflow pages and leaf freeblocks,
since `Tree.walk?` finds no tree there. `unsupported` claims nothing.

**Admission before verdicts.** Ownership and the other checks run only after
every tree has been extracted (`extract?`). So a tree the walker cannot read
is never reported as unused pages: it is `unsupported`, not `invalid`.

**The checks** (`Checks`):

* ownership: the trees' pages (page 1's tree and one tree per table root) and
  the freelist's trunk and leaf pages own `1..pageCount` exactly, with no
  chains (`Ownership.Exact`);
* interior coverage: on each interior page the cells do not overlap, and the
  fragment count is exactly the content-area bytes in no cell (`Coverage`,
  from `checkTreePage`'s coverage pass, `sqlite3.c` 83818–83894);
* catalog: distinct names, and each row's `type`, `name` and `tbl_name` agree
  with its SQL;
* NOT NULL on every row of every table tree.

Both profiles are stated separately (`QuickSpec`, `FullSpec`). Stock
`integrity_check` adds to `quick_check` only WITHOUT ROWID key order and the
per-index checks (`if( !isQuick )`, 147203 and 147379). The class has neither,
so `Integrated/Thms.lean` proves the two verdicts equal on every file.

Reference: SQLite 3.54.1, `corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c`
(SHA-256 `0c657666…ee52`). See `README.md` for the trust boundary and what is
outside the class. -/
@[expose] public section
namespace Silmaril.Formats.Sqlite.Integrity.Integrated

open Silmaril.Formats Silmaril.Formats.Sqlite Silmaril.Formats.Sqlite.Integrity
open Silmaril.Formats.Sqlite.Integrity.Tree (BTree TableTree TablePage)

/-! ## Header and frame admission -/

/-- Header gates the class adds to `Tree.Scope`: UTF-8 text and a known
schema format. -/
structure Gates (header : Header) : Prop where
  encoding : header.encoding = 1
  schemaFormat : 1 ≤ header.schemaFormat ∧ header.schemaFormat ≤ 4

instance (header : Header) : Decidable (Gates header) :=
  decidable_of_iff (_ ∧ _)
    ⟨fun ⟨a, b⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨a, b⟩⟩

/-- The ownership frame of a file: the landed parser's `File.Image`, as the
ownership topic's composition contract requires (premise 1). `File.parse?`
rejects a file whose length is not a whole number of pages. -/
def frame? (file : Bytes) : Option Ownership.Frame := (File.parse? file).map Ownership.Frame.ofImage

/-- The freelist the landed parser reads from the frame's image: the trunk
chain from the header's `freelistTrunk`, each trunk's leaves, and a page count
equal to `freelistCount` (stock's `checkList(…, 1, aData[32], aData[36])`,
83993–83999). An empty freelist reads as no trunks and no leaves. A freelist
the parser rejects, corrupt or not, is outside the class. -/
def freelist? (file : Bytes) : Option File.Freelist := (File.parse? file).bind File.freelist?

/-- The frame agrees with the header's page count, is admitted by the
ownership classifier, and has no pointer-map pages. -/
structure FrameAdmitted (header : Header) (frame : Ownership.Frame) : Prop where
  pageCount : frame.pageCount = header.pageCount
  admitted : frame.Admitted
  autoVacuum : frame.header.autoVacuum = false

instance (header : Header) (frame : Ownership.Frame) : Decidable (FrameAdmitted header frame) :=
  decidable_of_iff (_ ∧ _ ∧ _)
    ⟨fun ⟨a, b, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨a, b, c⟩⟩

/-! ## Interior pages -/

/-- An interior page has no freeblock. Freeblock chains are not read, so a
page with one is outside the class. Leaves are already freeblock-free in a
`TableTree`. -/
def NoInteriorFreeblock : TablePage → Prop
  | .leaf _ => True
  | .interior node => node.firstFreeblock = 0

instance (page : TablePage) : Decidable (NoInteriorFreeblock page) := by
  cases page <;> unfold NoInteriorFreeblock <;> infer_instance

/-- Two table interior cells share no byte. A table interior cell occupies
`[offset, keyEnd)`: the four-byte left child and the rowid varint
(`cellSizePtrNoPayload`). -/
def CellsDisjoint (a b : Interior.Cell) : Prop := a.keyEnd ≤ b.offset ∨ b.keyEnd ≤ a.offset

instance (a b : Interior.Cell) : Decidable (CellsDisjoint a b) := by
  unfold CellsDisjoint; infer_instance

/-- `checkTreePage`'s coverage pass on an interior page without freeblocks
(83818–83894): no byte is used by two cells ("Multiple uses for byte"), and
the fragment count is exactly the bytes of `[contentStart, usable)` in no cell
("Fragmentation of %u bytes reported as %u"). It has the same form as
`Leaf.Layout.disjoint` and `Leaf.Layout.fragments`. `Interior.Node.Bounded`,
part of `TableTree`, already puts every cell inside `[contentStart, usable)`. -/
structure Coverage (usable : Nat) (node : Interior.Node) : Prop where
  disjoint : node.cells.Pairwise CellsDisjoint
  fragments : contentStartOfField node.contentStartField +
    (node.cells.map fun cell => cell.keyEnd - cell.offset).sum + node.fragmented = usable

instance (usable : Nat) (node : Interior.Node) : Decidable (Coverage usable node) :=
  decidable_of_iff (_ ∧ _) ⟨fun ⟨a, b⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨a, b⟩⟩

/-- The coverage pass of a tree page. Leaves get theirs from `Leaf.Layout`,
which `TableTree` requires. -/
def Covered (usable : Nat) : TablePage → Prop
  | .leaf _ => True
  | .interior node => Coverage usable node

instance (usable : Nat) (page : TablePage) : Decidable (Covered usable page) := by
  cases page <;> unfold Covered <;> infer_instance

/-! ## Structural traversals

`BTree.nodes`, `BTree.rows` and `BTree.entries` (from `Tree`) are defined by
well-founded recursion, which the kernel does not unfold. Everything here that
must evaluate uses these structurally recursive copies instead.
`Integrated/Thms.lean` proves them equal to the originals (`nodesOf_eq`,
`rowsOf_eq`, `orderedOk_iff`), so statements may use either. -/

mutual
/-- `BTree.nodes`, structurally. -/
def nodesOf : BTree → List (Nat × TablePage)
  | .leaf number contents => [(number, .leaf contents)]
  | .node number interior children => (number, .interior interior) :: nodesOfAll children
def nodesOfAll : List BTree → List (Nat × TablePage)
  | [] => []
  | tree :: trees => nodesOf tree ++ nodesOfAll trees
end

/-- `BTree.pages`, structurally. -/
def pagesOf (tree : BTree) : List Nat := (nodesOf tree).map (·.1)

mutual
/-- `BTree.rows`, structurally. -/
def rowsOf : BTree → List Cell
  | .leaf _ contents => contents.cells
  | .node _ _ children => rowsOfAll children
def rowsOfAll : List BTree → List Cell
  | [] => []
  | tree :: trees => rowsOf tree ++ rowsOfAll trees
end

mutual
/-- `BTree.entries`, structurally. -/
def entriesOf : BTree → List Tree.Entry
  | .leaf _ contents => contents.rowids.map .row
  | .node _ interior children =>
    Tree.interleave (interior.rowids.map Int64.toInt) (entriesOfAll children)
def entriesOfAll : List BTree → List (List Tree.Entry)
  | [] => []
  | tree :: trees => entriesOf tree :: entriesOfAll trees
end

/-- `BTree.Ordered`, decided over `entriesOf`. -/
def orderedOk (tree : BTree) : Bool :=
  adjacentOk (fun a b => decide (Tree.Entry.Step a b))
    (entriesOf tree ++ [Tree.Entry.separator Tree.largestInt64])

/-! ## Extraction -/

/-- What the walk extracts from a file: the header, the ownership frame, the
freelist, the schema tree at page 1, and one tree per table object, in schema
order. -/
structure Extraction where
  header : Header
  frame : Ownership.Frame
  freelist : File.Freelist
  schema : BTree
  tables : List BTree

/-- The interpreted schema objects of a schema tree, in row order. -/
def schemaObjects (interp : Interpretation) (schema : BTree) : List Object :=
  (rowsOf schema).filterMap (objectOf? interp)

/-- A tree's ownership claim: its root and the other pages it reaches. -/
def treeClaim (tree : BTree) : Ownership.TreeClaim := ⟨tree.number, (pagesOf tree).tail⟩

namespace Extraction

def objects (e : Extraction) (interp : Interpretation) : List Object := schemaObjects interp e.schema

/-- Every extracted tree: the schema's, then the tables'. -/
def trees (e : Extraction) : List BTree := e.schema :: e.tables

/-- The ownership claims: one tree claim per extracted tree, no overflow
chain, and the extracted freelist. -/
def claims (e : Extraction) : Ownership.Claims :=
  ⟨e.trees.map treeClaim, [], .ofFile e.freelist⟩

/-- Each table object with its tree. -/
def tableTrees (e : Extraction) (interp : Interpretation) : List ((Object × TableDef) × BTree) :=
  (tablesOf (e.objects interp)).zip e.tables

end Extraction

/-- Extraction succeeded: `e` is what `file` holds, for the class.

* `gates`, `frame`, `frameAdmitted`: header and frame admission. The schema
  tree's `TableTree.scope` adds `HeaderAt`, the geometry, an authoritative page
  count, a rollback journal, no auto-vacuum and pages before the lock byte.
* `freelist`: the landed parser reads the freelist.
* `schema`: page 1 is the root of a table b-tree in the class (multi-page
  allowed).
* `schemaDecoded`, `schemaSupported`, `tablesOnly`, `coherent`: every schema
  row decodes and is read by the interpretation, every object is a table, and
  the column positions are coherent. These are support conditions, as in
  `LogicalSupported`.
* `trees`: catalog and root completeness. There is one tree per table object,
  in schema order, rooted at the object's `rootpage`. With `tablesOnly` and
  `schemaSupported`, these and page 1 are exactly stock's `aRoot`
  (147084–147094); see `Extracted.roots`.
* `interiorFreeblocks`: no interior page has a freeblock.
* `decoded`, `records`, `affinity`: every table row decodes, has the record
  shape the row checks read, and has no TEXT in an INTEGER-affinity column. -/
structure Extracted (interp : Interpretation) (file : Bytes) (e : Extraction) : Prop where
  gates : Gates e.header
  frame : frame? file = some e.frame
  frameAdmitted : FrameAdmitted e.header e.frame
  freelist : freelist? file = some e.freelist
  schema : TableTree file e.header 1 e.schema
  schemaDecoded : ∀ cell ∈ e.schema.rows, cell.Decoded
  schemaSupported : ∀ cell ∈ e.schema.rows, SchemaCellSupported interp cell
  tablesOnly : indexesOf (e.objects interp) = []
  coherent : ∀ object ∈ e.objects interp, object.Coherent (e.objects interp)
  trees : List.Forall₂ (fun table tree => TableTree file e.header table.1.row.rootPage tree)
    (tablesOf (e.objects interp)) e.tables
  interiorFreeblocks : ∀ tree ∈ e.trees, ∀ entry ∈ tree.nodes, NoInteriorFreeblock entry.2
  decoded : ∀ tree ∈ e.tables, ∀ cell ∈ tree.rows, cell.Decoded
  records : ∀ entry ∈ e.tableTrees interp, ∀ cell ∈ entry.2.rows, entry.1.2.RecordSupported cell
  affinity : ∀ entry ∈ e.tableTrees interp, ∀ cell ∈ entry.2.rows, entry.1.2.AffinitySupported cell

/-- The file is in the class: some extraction succeeds. By `Extracted.unique`
there is at most one. -/
def Supported (interp : Interpretation) (file : Bytes) : Prop := ∃ e, Extracted interp file e

/-! ## The checks -/

instance (table : TableDef) (row : Row) : Decidable (table.NotNull row) := by
  unfold TableDef.NotNull; infer_instance

/-- The checks both profiles run on an extraction. -/
structure Checks (interp : Interpretation) (e : Extraction) : Prop where
  /-- "2nd reference to page", "never used", "invalid page number" (83448–83459,
  84056–84059) over every page of every tree and of the freelist. -/
  ownership : Ownership.Exact e.frame e.claims
  /-- The coverage pass on every interior page. -/
  coverage : ∀ tree ∈ e.trees, ∀ entry ∈ tree.nodes, Covered e.header.usableSize entry.2
  /-- Distinct object names (ASCII case folded). -/
  names : ((e.objects interp).map fun object => nameKey object.row.name).Nodup
  /-- Each schema row's `type`, `name`, `tbl_name` agree with its SQL. -/
  agrees : ∀ object ∈ e.objects interp, object.Agrees
  /-- NOT NULL ("NULL value in", 147296), on every row of every table tree. -/
  notNull : ∀ entry ∈ e.tableTrees interp, ∀ cell ∈ entry.2.rows, entry.1.2.NotNull (entry.1.2.row cell)

/-- The quick profile on file bytes. -/
def QuickSpec (interp : Interpretation) (file : Bytes) : Prop :=
  ∃ e, Extracted interp file e ∧ Checks interp e

/-- The full profile on file bytes: the quick checks, and the full-only stock
checks, which here are only the per-index ones (WITHOUT ROWID tables are
outside the interpretation's language). They hold when there is no index. -/
def FullSpec (interp : Interpretation) (file : Bytes) : Prop :=
  ∃ e, Extracted interp file e ∧ Checks interp e ∧ indexesOf (e.objects interp) = []

def Spec : Profile → Interpretation → Bytes → Prop
  | .quick => QuickSpec
  | .full => FullSpec

/-! ## Verdicts -/

/-- Why a file is outside the class. -/
inductive Gap where
  /-- No header, or outside `Gates`. -/
  | header
  /-- `File.parse?` fails, or its frame is not `FrameAdmitted`. -/
  | frame
  /-- `File.freelist?` rejects the freelist (a corrupt one included). -/
  | freelist
  /-- Page 1 has no `TableTree`. -/
  | schemaTree
  /-- A value does not decode (TEXT that is not UTF-8). -/
  | text
  /-- A schema row outside the interpretation's language. -/
  | schema
  /-- An index (not modelled for multi-page trees). -/
  | index
  | coherence
  /-- The table rooted at this page has no `TableTree`. -/
  | tableTree (root : Nat)
  | interiorFreeblock
  | record
  | affinity
  deriving DecidableEq, Repr

/-- Which check failed. Informative only: the theorems are about verdicts. -/
inductive Failure where
  | ownership (diagnostics : List Ownership.Diagnostic)
  | coverage (page : Nat)
  | names
  | agrees
  | notNull
  /-- A full-only check. It cannot fire on an extracted file. -/
  | fullOnly
  deriving DecidableEq, Repr

inductive Verdict where
  | pass
  | invalid (failure : Failure)
  | unsupported (gap : Gap)
  deriving DecidableEq, Repr

/-! ## The executable check -/

/-- Continue with the value, or stop with the gap. -/
def need {α β : Type} (gap : Gap) (value : Option α) (next : α → Except Gap β) : Except Gap β :=
  match value with
  | some a => next a
  | none => .error gap

/-- Continue when the condition holds, or stop with the gap. -/
def ensure {β : Type} (gap : Gap) (condition : Bool) (next : Unit → Except Gap β) :
    Except Gap β :=
  if condition then next () else .error gap

/-- Walk each table object's tree, in order. -/
def walkTables (file : Bytes) (header : Header) :
    List (Object × TableDef) → Except Gap (List BTree)
  | [] => .ok []
  | table :: tables =>
    need (.tableTree table.1.row.rootPage) (Tree.walk? file header table.1.row.rootPage)
      fun tree =>
        match walkTables file header tables with
        | .ok trees => .ok (tree :: trees)
        | .error gap => .error gap

/-- The support conditions checked after the trees are walked. -/
def finish (interp : Interpretation) (e : Extraction) : Except Gap Extraction :=
  ensure .interiorFreeblock
    (decide (∀ tree ∈ e.trees, ∀ entry ∈ nodesOf tree, NoInteriorFreeblock entry.2)) fun _ =>
  ensure .text (decide (∀ tree ∈ e.tables, ∀ cell ∈ rowsOf tree, cell.Decoded)) fun _ =>
  ensure .record (decide (∀ entry ∈ e.tableTrees interp, ∀ cell ∈ rowsOf entry.2,
    entry.1.2.RecordSupported cell)) fun _ =>
  ensure .affinity (decide (∀ entry ∈ e.tableTrees interp, ∀ cell ∈ rowsOf entry.2,
    entry.1.2.AffinitySupported cell)) fun _ =>
  .ok e

/-- Extract the trees, in the order of `Extracted`'s fields, stopping at the
first unmet condition with its gap. -/
def extract? (interp : Interpretation) (file : Bytes) : Except Gap Extraction :=
  need .header (decodeHeader? file) fun header =>
  ensure .header (decide (Gates header)) fun _ =>
  need .frame (frame? file) fun frame =>
  ensure .frame (decide (FrameAdmitted header frame)) fun _ =>
  need .freelist (freelist? file) fun freelist =>
  need .schemaTree (Tree.walk? file header 1) fun schema =>
  ensure .text (decide (∀ cell ∈ rowsOf schema, cell.Decoded)) fun _ =>
  ensure .schema (decide (∀ cell ∈ rowsOf schema, SchemaCellSupported interp cell)) fun _ =>
  ensure .index (indexesOf (schemaObjects interp schema)).isEmpty fun _ =>
  ensure .coherence (decide (∀ object ∈ schemaObjects interp schema,
    object.Coherent (schemaObjects interp schema))) fun _ =>
  match walkTables file header (tablesOf (schemaObjects interp schema)) with
  | .error gap => .error gap
  | .ok tables => finish interp ⟨header, frame, freelist, schema, tables⟩

/-- The first failed check of either profile, in `Checks`'s field order. -/
def quickFailure? (interp : Interpretation) (e : Extraction) : Option Failure :=
  match Ownership.scan e.frame e.claims with
  | _ :: _ => some (.ownership (Ownership.scan e.frame e.claims))
  | [] =>
    match (e.trees.flatMap nodesOf).find? (fun entry =>
        !decide (Covered e.header.usableSize entry.2)) with
    | some entry => some (.coverage entry.1)
    | none =>
      if !decide ((e.objects interp).map fun object => nameKey object.row.name).Nodup then
        some .names
      else if !decide (∀ object ∈ e.objects interp, object.Agrees) then some .agrees
      else if !decide (∀ entry ∈ e.tableTrees interp, ∀ cell ∈ rowsOf entry.2,
          entry.1.2.NotNull (entry.1.2.row cell)) then some .notNull
      else none

/-- The full profile's checks: the quick ones, then the full-only ones. -/
def fullFailure? (interp : Interpretation) (e : Extraction) : Option Failure :=
  match quickFailure? interp e with
  | some failure => some failure
  | none => if (indexesOf (e.objects interp)).isEmpty then none else some .fullOnly

def failure? : Profile → Interpretation → Extraction → Option Failure
  | .quick => quickFailure?
  | .full => fullFailure?

/-- Extraction (admission) first, then the profile's checks. -/
def check (profile : Profile) (interp : Interpretation) (file : Bytes) : Verdict :=
  match extract? interp file with
  | .error gap => .unsupported gap
  | .ok e =>
    match failure? profile interp e with
    | some failure => .invalid failure
    | none => .pass

/-! ## Checking a recorded extraction

`extract?` walks the file. `certify` instead checks an extraction supplied
from elsewhere (for instance recorded as data), the way `checkFile` checks a
decoder's output against `Realizes`. It reads each page once, against the
supplied page, so the kernel can evaluate it on a small stock file, where
evaluating the walker is out of reach. `Integrated/Thms.lean` proves it sound
for `Extracted`. -/

/-- `Tree.PageAt`, decided on a supplied page. -/
def pageAtOk (file : Bytes) (header : Header) (number : Nat) : TablePage → Bool
  | .leaf contents => decide (contents.kind = .table) &&
      match pageView? file header number with
      | some page => decide (LeafAt page header.usableSize number contents)
      | none => false
  | .interior node => decide (node.kind = .table) &&
      match pageView? file header number with
      | some page => decide (Interior.NodeAt page header.usableSize number node)
      | none => false

/-- The child links of `BTree.At`, within `fuel` levels: each interior
node's subtrees are rooted at its children, in order. -/
def linksOk : Nat → BTree → Bool
  | 0, _ => false
  | _ + 1, .leaf .. => true
  | fuel + 1, .node _ node children =>
    children.map BTree.number == node.children && children.all (linksOk fuel)

/-- Every page of the tree is `Tree.PageAt` its number. With `linksOk`, this
is `BTree.At`. -/
def pagesOk (file : Bytes) (header : Header) (tree : BTree) : Bool :=
  (nodesOf tree).all fun entry => pageAtOk file header entry.1 entry.2

/-- `BTree.Uniform height`, decided. -/
def uniformOk : Nat → BTree → Bool
  | 0, .leaf .. => true
  | height + 1, .node _ _ children => children.all (uniformOk height)
  | _, _ => false

/-- `TableTree` without reading the tree's pages: the scope, the root, the
links, the depth, and the page-set, per-page and order conditions. -/
def shapeOk (file : Bytes) (header : Header) (root : Nat) (tree : BTree) : Bool :=
  decide (Tree.Scope file header) && tree.number == root && linksOk Tree.maxLevels tree &&
    (List.range Tree.maxLevels).any (fun height => uniformOk height tree) &&
    decide ((pagesOf tree).Nodup ∧
      (∀ number ∈ pagesOf tree, 1 ≤ number ∧ number ≤ header.pageCount) ∧
      (∀ entry ∈ nodesOf tree, entry.2.Valid header entry.1)) && orderedOk tree

/-- Every condition of `Extracted` on a supplied extraction, except that each
tree page is the page its number denotes (`pagesOk`). -/
def certifyShape (interp : Interpretation) (file : Bytes) (e : Extraction) : Bool :=
  decide (Gates e.header) && decide (frame? file = some e.frame) &&
    decide (FrameAdmitted e.header e.frame) && decide (freelist? file = some e.freelist) &&
    shapeOk file e.header 1 e.schema &&
    decide (∀ cell ∈ rowsOf e.schema, cell.Decoded) &&
    decide (∀ cell ∈ rowsOf e.schema, SchemaCellSupported interp cell) &&
    (indexesOf (e.objects interp)).isEmpty &&
    decide (∀ object ∈ e.objects interp, object.Coherent (e.objects interp)) &&
    (tablesOf (e.objects interp)).length == e.tables.length &&
    ((tablesOf (e.objects interp)).zip e.tables).all
      (fun entry => shapeOk file e.header entry.1.1.row.rootPage entry.2) &&
    decide (∀ tree ∈ e.trees, ∀ entry ∈ nodesOf tree, NoInteriorFreeblock entry.2) &&
    decide (∀ tree ∈ e.tables, ∀ cell ∈ rowsOf tree, cell.Decoded) &&
    decide (∀ entry ∈ e.tableTrees interp, ∀ cell ∈ rowsOf entry.2,
      entry.1.2.RecordSupported cell) &&
    decide (∀ entry ∈ e.tableTrees interp, ∀ cell ∈ rowsOf entry.2,
      entry.1.2.AffinitySupported cell)

/-- Check a supplied extraction against the file: its shape, then each tree
page against the bytes. -/
def certify (interp : Interpretation) (file : Bytes) (e : Extraction) : Bool :=
  certifyShape interp file e && e.trees.all (pagesOk file e.header)

end Silmaril.Formats.Sqlite.Integrity.Integrated
