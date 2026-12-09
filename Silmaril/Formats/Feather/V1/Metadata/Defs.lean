module

public import Silmaril.Formats.Feather.V1.FlatBuffers.Defs

@[expose] public section

/-! # Feather V1: declarative legacy metadata relation

`MetadataAt framing table` relates the exact framed metadata bytes to the
legacy `CTable` AST. It is built from the FlatBuffers witnesses in
`FlatBuffers/Defs.lean` and follows the pinned legacy IDL (`feather.fbs`, Arrow
commit `05b0e4d30b8d6d09b071d7393d1c592573eabc6b`):

* `CTable`: description (0), num_rows (1, signed 64-bit), columns (2), version
  (3, signed 32-bit), metadata (4);
* `Column`: name (0), values (1), metadata_type (2, union tag),
  metadata (3, union value), user_metadata (4);
* `PrimitiveArray`: type (0), encoding (1), offset (2), length (3),
  null_count (4), total_bytes (5). The last four are signed 64-bit.

This bounded profile additionally requires:

* each table's vtable has at most as many slots as the IDL declares;
* both Column union slots are absent. Category, timestamp, date and time
  column metadata are outside the profile;
* every signed scalar is non-negative;
* `type` is `INT32` (3) or `UTF8` (11), and `encoding` is `PLAIN` (0) or
  `DICTIONARY` (1). The IDL's other types and encodings are not admitted;
* `version` is 2;
* `values` is present.

Columns are listed in vector order: element `k` is the `uoffset` at
`first + 4 * k`. `Metadata/Thms.lean` proves `readTableMetadata` succeeds
exactly on this relation. -/

namespace Silmaril.Formats.Feather.V1.Metadata

open Silmaril Silmaril.Formats.Feather.V1.FlatBuffers

/-- The legacy `Type` codes this profile admits. -/
def typeOfCode : Nat → Option ValueType
  | 0 => some .bool
  | 1 => some .int8
  | 2 => some .int16
  | 3 => some .int32
  | 4 => some .int64
  | 5 => some .uint8
  | 6 => some .uint16
  | 7 => some .uint32
  | 8 => some .uint64
  | 9 => some .float32
  | 10 => some .float64
  | 11 => some .utf8
  | 12 => some .binary
  | 17 => some .largeUtf8
  | 18 => some .largeBinary
  | _ => none

/-- The legacy `Encoding` codes this profile admits. -/
def encodingOfCode : Nat → Option Encoding
  | 0 => some .plain
  | 1 => some .dictionary
  | _ => none

/-- The fields of a `PrimitiveArray` table. -/
structure PrimitiveArrayTable (bytes : KBytes) (table : FBTable) (array : PrimitiveArray) :
    Prop where
  shape : table.slots ≤ 6
  type : ∃ code, ScalarField bytes table 0 1 code ∧ typeOfCode code = some array.type
  encoding : ∃ code, ScalarField bytes table 1 1 code ∧
    encodingOfCode code = some array.encoding
  offset : NonnegativeField bytes table 2 8 array.offset
  length : NonnegativeField bytes table 3 8 array.length
  nullCount : NonnegativeField bytes table 4 8 array.nullCount
  totalBytes : NonnegativeField bytes table 5 8 array.totalBytes

/-- A `PrimitiveArray` table at `position`. -/
def PrimitiveArrayAt (bytes : KBytes) (position : Nat) (array : PrimitiveArray) : Prop :=
  ∃ table, table.start = position ∧ TableAt bytes table ∧ PrimitiveArrayTable bytes table array

/-- The fields of a `Column` table. -/
structure ColumnTable (bytes : KBytes) (table : FBTable) (column : Column) : Prop where
  shape : table.slots ≤ 5
  metadataTypeAbsent : FieldAbsent bytes table 2
  metadataAbsent : FieldAbsent bytes table 3
  values : ∃ position, RefField bytes table 1 (some position) ∧
    PrimitiveArrayAt bytes position column.values
  name : StringField bytes table 0 column.name
  userMetadata : StringField bytes table 4 column.userMetadata

/-- A `Column` table at `position`. -/
def ColumnAt (bytes : KBytes) (position : Nat) (column : Column) : Prop :=
  ∃ table, table.start = position ∧ TableAt bytes table ∧ ColumnTable bytes table column

/-- The column vector elements from `first`, in order. -/
def ColumnsAt (bytes : KBytes) (first : Nat) (columns : List Column) : Prop :=
  ∀ k (h : k < columns.length), ∃ target,
    UOffset bytes (first + 4 * k) target ∧ ColumnAt bytes target columns[k]

/-- The fields of the root `CTable`. -/
structure CTableTable (bytes : KBytes) (root : FBTable) (table : Table) : Prop where
  shape : root.slots ≤ 5
  version : NonnegativeField bytes root 3 4 table.version
  versionSupported : table.version = metadataVersion
  columns : ∃ first, VectorField bytes root 2 4 first table.columns.length ∧
    ColumnsAt bytes first table.columns
  description : StringField bytes root 0 table.description
  numRows : NonnegativeField bytes root 1 8 table.numRows
  metadata : StringField bytes root 4 table.metadata

/-- The framed metadata bytes hold `table`: a root `uoffset` at 0 selects the
`CTable`. -/
def MetadataAt {input : KBytes} (framing : LegacyFraming input) (table : Table) : Prop :=
  ∃ root, UOffset framing.metadataBytes 0 root.start ∧ TableAt framing.metadataBytes root ∧
    CTableTable framing.metadataBytes root table

end Silmaril.Formats.Feather.V1.Metadata
