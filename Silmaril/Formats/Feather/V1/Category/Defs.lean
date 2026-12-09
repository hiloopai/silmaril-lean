module

public import Silmaril.Formats.Feather.V1.Plain.Defs

@[expose] public section

/-! # Feather V1: CATEGORY columns with `utf8` levels

This extends the nullable PLAIN profile (`V1.Plain`) with CATEGORY columns, as
written and read by Arrow 0.16.0 (commit
`05b0e4d30b8d6d09b071d7393d1c592573eabc6b`).

The pinned IDL (`feather.fbs`) defines `union TypeMetadata { CategoryMetadata,
TimestampMetadata, DateMetadata, TimeMetadata }`, stored in `Column` slots 2
(`metadata_type`, a `ubyte` tag where `NONE = 0` and `CategoryMetadata = 1`)
and 3 (`metadata`). It also defines `table CategoryMetadata { levels:
PrimitiveArray; ordered: bool = false; }`. The writer
(`TableWriter::Impl::Visit(const DictionaryArray&)`) writes the dictionary
indices as the column's `values` PrimitiveArray, typed by the index type, and
then the dictionary as the `levels` PrimitiveArray directly after them.

What this profile admits, with metadata bound through the FlatBuffers
witnesses:

* every column has union tag `NONE` (a PLAIN column) or `CategoryMetadata`
  (tag 1, with a `CategoryMetadata` table whose `ordered` byte is 0 or 1).
  `NONE` may be the elided default or a stored 0, and then the union value
  slot must be absent. The metadata relation also reads tags 2–4
  (`TimestampMetadata`, `DateMetadata`, `TimeMetadata`, as `Kind.temporal`),
  but this profile's column relation admits no temporal column (`V1.Physical`
  does). Any other tag has no witness;
* a CATEGORY column's `values` are signed integer indices (`INT8`, `INT16`,
  `INT32` or `INT64`, width `w` bytes), PLAIN, with a validity bitmap exactly
  when `null_count > 0` and `paddedLength (w * length)` bytes of values. Every
  valid index, read as `w` little-endian bytes, is non-negative (below
  `2^(8w-1)`) and less than the number of levels;
* its `levels` are a PLAIN `utf8` array with no nulls, placed directly after
  the indices. They obey the same offset and UTF-8 obligations as a PLAIN
  `utf8` column;
* the column occupies the indices' `total_bytes` followed by the levels'
  `total_bytes`.

The relation is indexed by each column's `Kind`, which records the `levels`
PrimitiveArray and the `ordered` flag, so the physical category metadata is
kept. The table view projects each valid slot to the `utf8` level it names
and each null slot to `none`; the field is a nullable `utf8` field.

Not admitted: unsigned index types (`UINT8`–`UINT64`, which the IDL defines),
level types other than `utf8`, levels with nulls, any other levels placement,
and timestamp, date and time columns.
The `ordered` flag is not reflected in the table view. -/

namespace Silmaril.Formats.Feather.V1.Category

open Silmaril Silmaril.Formats.Arrow Silmaril.Formats.Feather.V1.FlatBuffers
open Silmaril.Formats.Feather.V1.Metadata (PrimitiveArrayAt)
open Silmaril.Formats.Feather.V1.Int32 (paddedLength dataStart)

/-- The physical category metadata of one column. -/
structure Levels where
  levels : PrimitiveArray
  ordered : Bool
  deriving DecidableEq, Repr

/-- The temporal union members of `TypeMetadata`. A `unit` is the `TimeUnit`
code: 0 `SECOND`, 1 `MILLISECOND`, 2 `MICROSECOND`, 3 `NANOSECOND`. An absent
`timezone` is the empty string, as `feather.cc`'s reader reads it. -/
inductive Temporal where
  | timestamp (unit : Nat) (timezone : String)
  | date
  | time (unit : Nat)
  deriving DecidableEq, Repr

inductive Kind where
  | plain
  | category (metadata : Levels)
  /-- `TimestampMetadata` (tag 2), `DateMetadata` (tag 3) or `TimeMetadata`
  (tag 4). The CATEGORY profile reads this metadata but admits no such
  column; `V1.Physical` does. -/
  | temporal (metadata : Temporal)
  deriving DecidableEq, Repr

/-- The `CategoryMetadata` table: `levels` (slot 0) and `ordered` (slot 1). -/
structure CategoryTable (bytes : KBytes) (table : FBTable) (metadata : Levels) : Prop where
  shape : table.slots ≤ 2
  levels : ∃ position, RefField bytes table 0 (some position) ∧
    PrimitiveArrayAt bytes position metadata.levels
  ordered : ∃ code, ScalarField bytes table 1 1 code ∧ code ≤ 1 ∧ metadata.ordered = (code == 1)

/-- The `TimestampMetadata` (`unit`, `timezone`), `DateMetadata` (no fields)
and `TimeMetadata` (`unit`) tables. -/
def TemporalTable (bytes : KBytes) (table : FBTable) : Temporal → Prop
  | .timestamp unit timezone => table.slots ≤ 2 ∧ ScalarField bytes table 0 1 unit ∧ unit ≤ 3 ∧
      StringField bytes table 1 timezone
  | .date => table.slots ≤ 0
  | .time unit => table.slots ≤ 1 ∧ ScalarField bytes table 0 1 unit ∧ unit ≤ 3

/-- The union tag of a temporal member. -/
def Temporal.tag : Temporal → Nat
  | .timestamp _ _ => 2
  | .date => 3
  | .time _ => 4

/-- The stored values type `feather.cc` (`ToFlatbufferType`) writes for each
temporal member: `INT64` for timestamps, `INT32` for `date32` and `time32`. -/
def Temporal.valuesType : Temporal → ValueType
  | .timestamp _ _ => .int64
  | .date => .int32
  | .time _ => .int32

/-- The temporal metadata the pinned writer emits. It writes `TimeMetadata`
only for `time32` (its `time64` visitor returns `NotImplemented`), whose unit
is `SECOND` or `MILLISECOND`. -/
def Temporal.written : Temporal → Bool
  | .time unit => unit ≤ 1
  | _ => true

/-- The union slots of a `Column` table for one kind. A `plain` column has tag
`NONE`: either the tag slot is elided (the FlatBuffers default) or it stores 0.
In both cases the union value slot must be absent. -/
def UnionWire (bytes : KBytes) (table : FBTable) : Kind → Prop
  | .plain => ScalarField bytes table 2 1 0 ∧ FieldAbsent bytes table 3
  | .category metadata => ScalarField bytes table 2 1 1 ∧
      ∃ position, RefField bytes table 3 (some position) ∧
        ∃ category, category.start = position ∧ TableAt bytes category ∧
          CategoryTable bytes category metadata
  | .temporal metadata => ScalarField bytes table 2 1 metadata.tag ∧
      ∃ position, RefField bytes table 3 (some position) ∧
        ∃ member, member.start = position ∧ TableAt bytes member ∧
          TemporalTable bytes member metadata

structure ColumnTable (bytes : KBytes) (table : FBTable) (column : Column) (kind : Kind) :
    Prop where
  shape : table.slots ≤ 5
  union : UnionWire bytes table kind
  values : ∃ position, RefField bytes table 1 (some position) ∧
    PrimitiveArrayAt bytes position column.values
  name : StringField bytes table 0 column.name
  userMetadata : StringField bytes table 4 column.userMetadata

def ColumnAt (bytes : KBytes) (position : Nat) (column : Column) (kind : Kind) : Prop :=
  ∃ table, table.start = position ∧ TableAt bytes table ∧ ColumnTable bytes table column kind

def ColumnsAt (bytes : KBytes) (first : Nat) (columns : List Column) (kinds : List Kind) :
    Prop :=
  kinds.length = columns.length ∧
    ∀ k (h : k < columns.length) (h' : k < kinds.length), ∃ target,
      UOffset bytes (first + 4 * k) target ∧ ColumnAt bytes target columns[k] kinds[k]

structure CTableTable (bytes : KBytes) (root : FBTable) (table : Table) (kinds : List Kind) :
    Prop where
  shape : root.slots ≤ 5
  version : NonnegativeField bytes root 3 4 table.version
  versionSupported : table.version = metadataVersion
  columns : ∃ first, VectorField bytes root 2 4 first table.columns.length ∧
    ColumnsAt bytes first table.columns kinds
  description : StringField bytes root 0 table.description
  numRows : NonnegativeField bytes root 1 8 table.numRows
  metadata : StringField bytes root 4 table.metadata

def MetadataAt {input : KBytes} (framing : LegacyFraming input) (table : Table)
    (kinds : List Kind) : Prop :=
  ∃ root, UOffset framing.metadataBytes 0 root.start ∧ TableAt framing.metadataBytes root ∧
    CTableTable framing.metadataBytes root table kinds

/-! ## Physical layout -/

/-- The signed integer index types CATEGORY indices may use: `INT8`, `INT16`,
`INT32` and `INT64`. -/
def indexType : ValueType → Bool
  | .int8 | .int16 | .int32 | .int64 => true
  | _ => false

def indexWidth (array : PrimitiveArray) : Nat := Plain.intWidth array.type

def indexAt (input : KBytes) (array : PrimitiveArray) (start index : Nat) : Nat :=
  input.read (start + Plain.bitmapLength array + indexWidth array * index) (indexWidth array)

def levelsStart (array : PrimitiveArray) (start : Nat) : Nat := start + array.totalBytes

def categoryCell (input : KBytes) (indices : PrimitiveArray) (levels : PrimitiveArray)
    (start index : Nat) : Option Value :=
  if Plain.validAt input indices start index then
    (Plain.utf8Text input levels (levelsStart indices start)
      (indexAt input indices start index)).map .utf8
  else none

structure CategoryColumnWire (input : KBytes) (numRows start : Nat) (column : Column)
    (metadata : Levels) (cells : List (Option Value)) : Prop where
  indexType : indexType column.values.type = true
  encoding : column.values.encoding = .plain
  length : column.values.length = numRows
  offset : column.values.offset = start
  aligned : start % 8 = 0
  totalBytes : column.values.totalBytes = Plain.totalBytesOf input column.values start
  nullCount : column.values.nullCount =
    ((List.range numRows).filter fun index => !Plain.validAt input column.values start index).length
  indices : ∀ index, index < numRows → Plain.validAt input column.values start index = true →
    indexAt input column.values start index < 2 ^ (8 * indexWidth column.values - 1) ∧
      indexAt input column.values start index < metadata.levels.length
  levelsType : metadata.levels.type = .utf8
  levelsEncoding : metadata.levels.encoding = .plain
  levelsNullFree : metadata.levels.nullCount = 0
  levelsOffset : metadata.levels.offset = levelsStart column.values start
  levelsTotal : metadata.levels.totalBytes =
    Plain.totalBytesOf input metadata.levels (levelsStart column.values start)
  levelsUtf8 : Plain.Utf8Wire input metadata.levels (levelsStart column.values start)
  cells : cells = (List.range numRows).map
    (categoryCell input column.values metadata.levels start)

/-- The bytes a column occupies, from its start. -/
def extent (column : Column) : Kind → Nat
  | .plain | .temporal _ => column.values.totalBytes
  | .category metadata => column.values.totalBytes + metadata.levels.totalBytes

def ColumnWire (input : KBytes) (numRows start : Nat) (column : Column) :
    Kind → List (Option Value) → Prop
  | .plain, cells => Plain.ColumnWire input numRows start column cells
  | .category metadata, cells => CategoryColumnWire input numRows start column metadata cells
  | .temporal _, _ => False

inductive ColumnsWire (input : KBytes) (numRows : Nat) :
    Nat → List Column → List Kind → List (List (Option Value)) → Nat → Prop
  | nil (cursor : Nat) : ColumnsWire input numRows cursor [] [] [] cursor
  | cons {cursor stop : Nat} {column : Column} {columns : List Column} {kind : Kind}
      {kinds : List Kind} {cells : List (Option Value)} {rest : List (List (Option Value))} :
      ColumnWire input numRows cursor column kind cells →
      ColumnsWire input numRows (cursor + extent column kind) columns kinds rest stop →
      ColumnsWire input numRows cursor (column :: columns) (kind :: kinds) (cells :: rest) stop

def fieldOf (column : Column) : Kind → Field
  | .plain | .temporal _ => Plain.fieldOf column
  | .category _ => ⟨column.name, true, .utf8⟩

/-- The whole-file relation: metadata with per-column kinds, physical layout,
and the projected table. -/
structure Wire {input : KBytes} (framing : LegacyFraming input) (table : Table)
    (kinds : List Kind) (columns : List (List (Option Value))) (observation : V2.FlatTable) :
    Prop where
  metadata : MetadataAt framing table kinds
  headerPadding : input.read 4 4 = 0
  layout : ColumnsWire input table.numRows dataStart table.columns kinds columns
    framing.metadataStart
  fields : observation.fields = (table.columns.zip kinds).map fun pair => fieldOf pair.1 pair.2
  rows : observation.rows = Body.rowsOfColumns table.numRows columns

/-! ## A checker

`readFile` establishes witnesses. `Category/Thms.lean` proves it sound; the
relation above does not mention it. -/

def requireSome {α : Type} : Option α → Except Error α
  | some value => .ok value
  | none => .error .malformed

def checkCode (condition : Bool) (error : Error) : Except Error Unit :=
  if condition then .ok () else .error error

def readCategory (bytes : KBytes) (position : Nat) : Except Error Levels := do
  let table ← readFBTable bytes position
  tableShape table 2
  let levelsPosition ← requireSome (← reference bytes table 0)
  let levels ← readPrimitiveArray bytes levelsPosition
  let code ← scalar bytes table 1 1
  checkCode (code ≤ 1) .malformed
  return ⟨levels, code == 1⟩

def readCategoryUnion (bytes : KBytes) (table : FBTable) : Except Error Kind := do
  let tag ← scalar bytes table 2 1
  checkCode (tag = 1) (.unsupportedUnion tag)
  let position ← requireSome (← reference bytes table 3)
  let metadata ← readCategory bytes position
  return .category metadata

def readTimeUnit (bytes : KBytes) (table : FBTable) : Except Error Nat := do
  let unit ← scalar bytes table 0 1
  checkCode (unit ≤ 3) .malformed
  return unit

def readTemporalTable (bytes : KBytes) (table : FBTable) : Nat → Except Error Temporal
  | 2 => do
    tableShape table 2
    let unit ← readTimeUnit bytes table
    let timezone ← optionalString bytes table 1
    return .timestamp unit timezone
  | 3 => do
    tableShape table 0
    return .date
  | 4 => do
    tableShape table 1
    let unit ← readTimeUnit bytes table
    return .time unit
  | tag => .error (.unsupportedUnion tag)

def readTemporalUnion (bytes : KBytes) (table : FBTable) (tag : Nat) : Except Error Kind := do
  checkCode (2 ≤ tag ∧ tag ≤ 4) (.unsupportedUnion tag)
  let position ← requireSome (← reference bytes table 3)
  let member ← readFBTable bytes position
  let metadata ← readTemporalTable bytes member tag
  return .temporal metadata

def readTaggedUnion (bytes : KBytes) (table : FBTable) : Except Error Kind := do
  let tag ← scalar bytes table 2 1
  if tag = 0 then (absent bytes table 3).map fun _ => .plain
  else if tag = 1 then readCategoryUnion bytes table
  else readTemporalUnion bytes table tag

def readUnion (bytes : KBytes) (table : FBTable) : Except Error Kind :=
  match slot bytes table 2 1 with
  | .error error => .error error
  | .ok none => (absent bytes table 3).map fun _ => .plain
  | .ok (some _) => readTaggedUnion bytes table

def readColumnKind (bytes : KBytes) (position : Nat) : Except Error (Column × Kind) := do
  let table ← readFBTable bytes position
  tableShape table 5
  let kind ← readUnion bytes table
  let valuesPosition ← requireSome (← reference bytes table 1)
  let name ← optionalString bytes table 0
  let values ← readPrimitiveArray bytes valuesPosition
  let userMetadata ← optionalString bytes table 4
  return (⟨name, values, userMetadata⟩, kind)

def readColumnKinds (bytes : KBytes) (first : Nat) :
    Nat → Nat → Except Error (List (Column × Kind))
  | _, 0 => .ok []
  | index, remaining + 1 => do
    let position ← target bytes (first + index * 4)
    let column ← readColumnKind bytes position
    let columns ← readColumnKinds bytes first (index + 1) remaining
    return column :: columns

def readMetadata {input : KBytes} (framing : LegacyFraming input) :
    Except Error (Table × List Kind) := do
  let bytes := framing.metadataBytes
  let root ← target bytes 0
  let table ← readFBTable bytes root
  tableShape table 5
  let version ← signedScalar bytes table 3 4
  checkCode (version = metadataVersion) (.unsupportedVersion version)
  let vectorField ← vector bytes table 2 4
  let description ← optionalString bytes table 0
  let numRows ← signedScalar bytes table 1 8
  let columns ← readColumnKinds bytes vectorField.1 0 vectorField.2
  let metadata ← optionalString bytes table 4
  return (⟨description, numRows, columns.map Prod.fst, version, metadata⟩, columns.map Prod.snd)

inductive ProfileError where
  | metadata (error : Error)
  | headerPadding
  | plain (error : Plain.ProfileError)
  | category (column : Nat)
  | temporal (column : Nat)
  | trailingBytes (cursor : Nat)
  deriving DecidableEq, Repr

def ensure (condition : Prop) [Decidable condition] (error : ProfileError) :
    Except ProfileError Unit :=
  if condition then .ok () else .error error

def checkCategoryColumn (input : KBytes) (numRows index cursor : Nat) (column : Column)
    (metadata : Levels) : Except ProfileError (List (Option Value)) := do
  let array := column.values
  let levels := metadata.levels
  let levelStart := levelsStart array cursor
  ensure (indexType array.type = true ∧ array.encoding = .plain ∧ array.length = numRows ∧
    array.offset = cursor ∧ cursor % 8 = 0 ∧
    array.totalBytes = Plain.totalBytesOf input array cursor ∧
    array.nullCount =
      ((List.range numRows).filter fun i => !Plain.validAt input array cursor i).length)
    (.category index)
  ensure ((List.range numRows).all fun i => !Plain.validAt input array cursor i ||
    (decide (indexAt input array cursor i < 2 ^ (8 * indexWidth array - 1)) &&
      decide (indexAt input array cursor i < levels.length))) (.category index)
  ensure (levels.type = .utf8 ∧ levels.encoding = .plain ∧ levels.nullCount = 0 ∧
    levels.offset = levelStart ∧ levels.totalBytes = Plain.totalBytesOf input levels levelStart)
    (.category index)
  (Plain.checkUtf8 input levels levelStart index).mapError .plain
  return (List.range numRows).map (categoryCell input array levels cursor)

def checkColumnKind (input : KBytes) (numRows index cursor : Nat) (column : Column) :
    Kind → Except ProfileError (List (Option Value))
  | .plain => (Plain.checkColumn input numRows index cursor column).mapError .plain
  | .category metadata => checkCategoryColumn input numRows index cursor column metadata
  | .temporal _ => .error (.temporal index)

def checkColumns (input : KBytes) (limit numRows : Nat) :
    Nat → Nat → List Column → List Kind → Except ProfileError (List (List (Option Value)))
  | _, cursor, [], [] => if cursor = limit then .ok [] else .error (.trailingBytes cursor)
  | index, cursor, column :: columns, kind :: kinds => do
    let cells ← checkColumnKind input numRows index cursor column kind
    let rest ← checkColumns input limit numRows (index + 1) (cursor + extent column kind) columns
      kinds
    return cells :: rest
  | _, cursor, _, _ => .error (.trailingBytes cursor)

def readFile {input : KBytes} (framing : LegacyFraming input) :
    Except ProfileError (Table × List Kind × V2.FlatTable) := do
  let (table, kinds) ← (readMetadata framing).mapError .metadata
  ensure (input.read 4 4 = 0) .headerPadding
  let columns ← checkColumns input framing.metadataStart table.numRows 0 dataStart table.columns
    kinds
  return (table, kinds, ⟨(table.columns.zip kinds).map fun pair => fieldOf pair.1 pair.2,
    Body.rowsOfColumns table.numRows columns⟩)

end Silmaril.Formats.Feather.V1.Category
