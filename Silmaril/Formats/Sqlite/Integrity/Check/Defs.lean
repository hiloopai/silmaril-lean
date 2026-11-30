module
public import Silmaril.Formats.Sqlite.Integrity.Index.Defs

/-! # The quick and full integrity profiles

`check profile policy interp db` returns one of three verdicts:

* `unsupported gap`: `db` lies outside the physically supported domain, or
  is physically valid but outside the logically supported domain. No claim is
  made about it, valid or not.
* `pass`: `db` satisfies the profile's specification (`QuickSpec`,
  `FullSpec`).
* `invalid failure`: `db` is supported and violates the specification.

`Check/Thms.lean` proves these three cases exhaustive and exact for every
decoded database, and that a full pass implies a quick pass. The profiles
follow SQLite 3.54.1's `PRAGMA quick_check`/`integrity_check` (`sqlite3.c`
line 147017): both run the b-tree page checks, compare each non-partial
index's entry count with its table's row count (lines 147113–147139) and
check NOT NULL and column types (which cannot fail in the supported domain,
`Rows/Defs.lean`); only the full profile checks that each row's entry is in each
index and that UNIQUE indexes hold no duplicate (the `if( !isQuick )` block at
line 147379). Foreign keys belong
to neither profile (`ForeignKey/Defs.lean`). -/
@[expose] public section
namespace Silmaril.Formats.Sqlite.Integrity

/-- The physically supported domain: a rollback-journal, UTF-8 database
whose header page count is authoritative, without freelist, pointer-map,
interior, overflow or freeblock structure. Its pages end at or before the
lock-byte page: stock SQLite marks the page holding byte offset 2^30
(`PENDING_BYTE_PAGE`) as used without reading it (`sqlite3.c` 83990–83991),
which the ownership statement does not model. -/
structure PhysicalSupported (db : Database) : Prop where
  pageCount : db.header.pageCount ≠ 0 ∧ db.header.changeCounter = db.header.versionValidFor
  lockByte : db.header.logicalLength ≤ 1073741824
  journal : db.header.readVersion = 1 ∧ db.header.writeVersion = 1
  freelist : db.header.freelistTrunk = 0 ∧ db.header.freelistCount = 0
  autoVacuum : db.header.largestRoot = 0 ∧ db.header.incrementalVacuum = 0
  encoding : db.header.encoding = 1
  schemaFormat : 1 ≤ db.header.schemaFormat ∧ db.header.schemaFormat ≤ 4
  leafOnly : ∀ page ∈ db.pages, ¬ page.IsInterior
  freeblocks : ∀ leaf ∈ db.leaves, leaf.firstFreeblock = 0
  onPage : ∀ leaf ∈ db.leaves, ∀ cell ∈ leaf.cells,
    cell.payloadLength ≤ leaf.kind.maxLocal db.header.usableSize

/-- The logically supported domain: every record's values decode, the
interpretation reads every schema row coherently, and table rows and index
records have the shapes, affinities and key domain the checks read. -/
structure LogicalSupported (interp : Interpretation) (db : Database) : Prop where
  decoded : ∀ leaf ∈ db.leaves, ∀ cell ∈ leaf.cells, cell.Decoded
  schema : ∀ cell ∈ db.schemaCells, SchemaCellSupported interp cell
  coherent : ∀ object ∈ objects interp db, object.Coherent (objects interp db)
  records : ∀ table ∈ tablesOf (objects interp db),
    ∀ cell ∈ db.cellsAt .table table.1.row.rootPage, table.2.RecordSupported cell
  affinity : ∀ table ∈ tablesOf (objects interp db),
    ∀ cell ∈ db.cellsAt .table table.1.row.rootPage, table.2.AffinitySupported cell
  keys : ∀ index ∈ indexesOf (objects interp db), KeysSupported db (objects interp db) index

/-- Why a database is outside the supported domain. -/
inductive Gap where
  | headerPageCount | lockBytePage | journalMode | freelist | autoVacuum | encoding
  | schemaFormat | interiorPage | freeblock | overflow
  | text | schema | coherence | record | affinity | keyDomain
  deriving DecidableEq, Repr

/-- The first unmet physical support condition, in field order. -/
def physicalGap? (db : Database) : Option Gap :=
  let conditions : List (Bool × Gap) := [
    (decide (db.header.pageCount ≠ 0 ∧ db.header.changeCounter = db.header.versionValidFor),
      .headerPageCount),
    (decide (db.header.logicalLength ≤ 1073741824), .lockBytePage),
    (decide (db.header.readVersion = 1 ∧ db.header.writeVersion = 1), .journalMode),
    (decide (db.header.freelistTrunk = 0 ∧ db.header.freelistCount = 0), .freelist),
    (decide (db.header.largestRoot = 0 ∧ db.header.incrementalVacuum = 0), .autoVacuum),
    (decide (db.header.encoding = 1), .encoding),
    (decide (1 ≤ db.header.schemaFormat ∧ db.header.schemaFormat ≤ 4), .schemaFormat),
    (decide (∀ page ∈ db.pages, ¬ page.IsInterior), .interiorPage),
    (decide (∀ leaf ∈ db.leaves, leaf.firstFreeblock = 0), .freeblock),
    (decide (∀ leaf ∈ db.leaves, ∀ cell ∈ leaf.cells,
      cell.payloadLength ≤ leaf.kind.maxLocal db.header.usableSize), .overflow)]
  (conditions.find? fun condition => !condition.1).map Prod.snd

/-- The first unmet logical support condition, in field order. -/
def logicalGap? (interp : Interpretation) (db : Database) : Option Gap :=
  let objs := objects interp db
  let conditions : List (Bool × Gap) := [
    (decide (∀ leaf ∈ db.leaves, ∀ cell ∈ leaf.cells, cell.Decoded), .text),
    (decide (∀ cell ∈ db.schemaCells, SchemaCellSupported interp cell), .schema),
    (decide (∀ object ∈ objs, object.Coherent objs), .coherence),
    (decide (∀ table ∈ tablesOf objs, ∀ cell ∈ db.cellsAt .table table.1.row.rootPage,
      table.2.RecordSupported cell), .record),
    (decide (∀ table ∈ tablesOf objs, ∀ cell ∈ db.cellsAt .table table.1.row.rootPage,
      table.2.AffinitySupported cell), .affinity),
    (decide (∀ index ∈ indexesOf objs, KeysSupported db objs index), .keyDomain)]
  (conditions.find? fun condition => !condition.1).map Prod.snd

/-- The physical checks: geometry and trailing data, and one valid leaf per
page. They do not depend on the schema. -/
structure PhysicalSpec (policy : Policy) (db : Database) : Prop where
  geometry : db.header.GeometryValid db.fileLength
  trailing : policy.trailing.Allows db.header db.fileLength
  pageList : db.pages.length = db.header.pageCount
  pages : ∀ entry ∈ db.pages.zipIdx 1, PageValid policy db.header entry.2 entry.1

/-- The quick profile: the physical checks, the catalog with global page
ownership, NOT NULL, and the index entry counts, on a supported database. -/
structure QuickSpec (policy : Policy) (interp : Interpretation) (db : Database) : Prop where
  physicalSupported : PhysicalSupported db
  physical : PhysicalSpec policy db
  logicalSupported : LogicalSupported interp db
  catalog : CatalogValid db (objects interp db)
  notNull : NotNullHolds db (objects interp db)
  counts : ∀ index ∈ indexesOf (objects interp db), IndexCountMatches db (objects interp db) index

/-- The full profile adds per-row index membership and UNIQUE. -/
structure FullSpec (policy : Policy) (interp : Interpretation) (db : Database) : Prop where
  quick : QuickSpec policy interp db
  membership : ∀ index ∈ indexesOf (objects interp db), IndexMembership db (objects interp db) index
  unique : ∀ index ∈ indexesOf (objects interp db), UniqueHolds db (objects interp db) index

inductive Profile where
  | quick
  | full
  deriving DecidableEq, Repr

def Profile.Spec : Profile → Policy → Interpretation → Database → Prop
  | .quick => QuickSpec
  | .full => FullSpec

/-- Which check failed. Diagnostics are informative only: the theorems are
about the verdict. -/
inductive Failure where
  | geometry | trailing | pageList
  | page (number : Nat)
  | catalog | notNull
  | indexCount (name : String)
  | index (name : String)
  | unique (name : String)
  deriving DecidableEq, Repr

inductive Verdict where
  | pass
  | invalid (failure : Failure)
  | unsupported (gap : Gap)
  deriving DecidableEq, Repr

/-- The first page, by number, that is not a valid leaf. -/
def firstBadPage? (policy : Policy) (header : Header) (pages : List Page) : Option Nat :=
  ((pages.zipIdx 1).find? fun entry => !pageOk policy header entry.2 entry.1).map Prod.snd

def physicalFailure? (policy : Policy) (db : Database) : Option Failure :=
  if !db.header.geometryOk db.fileLength then some .geometry
  else if !decide (policy.trailing.Allows db.header db.fileLength) then some .trailing
  else if db.pages.length != db.header.pageCount then some .pageList
  else (firstBadPage? policy db.header db.pages).map Failure.page

/-- The quick profile's checks after the physical ones. -/
def quickFailure? (interp : Interpretation) (db : Database) : Option Failure :=
  let objs := objects interp db
  if !catalogOk db objs then some .catalog
  else if !decide (NotNullHolds db objs) then some .notNull
  else ((indexesOf objs).find? fun index => !decide (IndexCountMatches db objs index)).map
    fun index => .indexCount index.1.row.name

/-- The full profile's checks after the physical ones. -/
def fullFailure? (interp : Interpretation) (db : Database) : Option Failure :=
  let objs := objects interp db
  match quickFailure? interp db with
  | some failure => some failure
  | none =>
    match (indexesOf objs).find? (fun index => !decide (IndexMembership db objs index)) with
    | some index => some (.index index.1.row.name)
    | none =>
      match (indexesOf objs).find? (fun index => !uniqueOk db objs index) with
      | some index => some (.unique index.1.row.name)
      | none => none

def Profile.failure? : Profile → Interpretation → Database → Option Failure
  | .quick => quickFailure?
  | .full => fullFailure?

/-- Physical support, then the physical checks, then logical support, then
the profile's logical checks. A physically corrupt page is `invalid` even when
its records could not be read; schema and record support are consulted only
for a physically valid database. -/
def check (profile : Profile) (policy : Policy) (interp : Interpretation) (db : Database) : Verdict :=
  match physicalGap? db with
  | some gap => .unsupported gap
  | none =>
    match physicalFailure? policy db with
    | some failure => .invalid failure
    | none =>
      match logicalGap? interp db with
      | some gap => .unsupported gap
      | none =>
        match profile.failure? interp db with
        | some failure => .invalid failure
        | none => .pass

end Silmaril.Formats.Sqlite.Integrity
