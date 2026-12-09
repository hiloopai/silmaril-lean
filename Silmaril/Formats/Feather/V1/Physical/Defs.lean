module

public import Silmaril.Formats.Feather.V1.Fixed.Defs
public import Silmaril.Formats.Feather.V1.Binary.Defs
public import Silmaril.Formats.Feather.V1.Category.Defs

@[expose] public section

/-! # Feather V1: mixed physical columns

This layer relates framed `FEA1` files to their physical columns when
fixed-width, variable-width and CATEGORY columns share one file. It adds no
decoder of its own. Each column is related by the existing per-column relation
of its kind, tagged with that kind:

* `Fixed.ColumnWire` for `BOOL`, `INT8`–`INT64`, `UINT8`–`UINT64`, `FLOAT`
  and `DOUBLE`, with `Fixed.Scalar` cells;
* `Binary.ColumnWire` for `UTF8`, `BINARY`, `LARGE_UTF8` and `LARGE_BINARY`,
  with raw byte cells (UTF-8 checked for the `UTF8` types);
* `Category.CategoryColumnWire` for CATEGORY columns. The physical cells are
  not the projected labels: they are the signed index scalars (read by
  `Fixed.cellAt`) and the `utf8` levels as byte cells (read by
  `Binary.cellAt` from the separate levels buffer), together with the
  `CategoryMetadata` (`levels` array and `ordered`);
* `Fixed.ColumnWire` again for columns with `TimestampMetadata`,
  `DateMetadata` or `TimeMetadata`, tagged with that metadata. The stored type
  must be the one the writer uses (`INT64` for timestamps, `INT32` for dates
  and `time32`), and a time unit must be `SECOND` or `MILLISECOND`. The cells
  are the raw stored integers. This layer does not convert them to dates,
  times or instants, and does not interpret the unit or the timezone.

The metadata walk is the CATEGORY profile's: `Category.MetadataAt` /
`Category.readMetadata`, with each column's `Category.Kind` given by its
cells (`Cells.kind`). So the union tag `NONE` may be elided or stored, as in
that profile. The spans are contiguous from offset 8 in metadata column order:
a column spans its `total_bytes`, and a CATEGORY column also its levels'
`total_bytes` right after the indices (`Category.extent`). The last span ends
at the metadata. The physical columns keep that order.

`Fixed.Wire`, `Binary.Wire` and `Category.Wire` all embed into `Wire`
(`of_fixed`, `of_binary`, `of_category` in `Physical.Thms`). Like those
layers, this one uses no table carrier. -/

namespace Silmaril.Formats.Feather.V1.Physical

open Silmaril Silmaril.Formats.Arrow
open Silmaril.Formats.Feather.V1.Int32 (dataStart)

/-- The cells of one physical column, tagged with its kind. -/
inductive Cells where
  | fixed (cells : List (Option Fixed.Scalar))
  | variable (cells : List (Option ByteArray))
  /-- A CATEGORY column: its category metadata, its index cells and its
  levels, in their own order. -/
  | category (metadata : Category.Levels) (indices : List (Option Fixed.Scalar))
      (levels : List (Option ByteArray))
  /-- A column with temporal metadata: the metadata and the raw stored
  integers. No logical date or time value is derived from them. -/
  | temporal (metadata : Category.Temporal) (cells : List (Option Fixed.Scalar))
  deriving DecidableEq

/-- The union kind the cells stand for. -/
def Cells.kind : Cells → Category.Kind
  | .category metadata _ _ => .category metadata
  | .temporal metadata _ => .temporal metadata
  | _ => .plain

/-- The index cells of a CATEGORY column, as fixed-width scalars. -/
def indexCells (input : KBytes) (numRows start : Nat) (column : Column) :
    List (Option Fixed.Scalar) :=
  (List.range numRows).map (Fixed.cellAt input column.values start)

/-- The levels of a CATEGORY column, as byte cells from the levels buffer. -/
def levelCells (input : KBytes) (start : Nat) (column : Column) (metadata : Category.Levels) :
    List (Option ByteArray) :=
  (List.range metadata.levels.length).map
    (Binary.cellAt input metadata.levels (Category.levelsStart column.values start))

/-- One column at `start`, related by the relation of its kind. -/
inductive ColumnWire (input : KBytes) (numRows start : Nat) (column : Column) : Cells → Prop
  | fixed {cells : List (Option Fixed.Scalar)} :
      Fixed.ColumnWire input numRows start column cells →
      ColumnWire input numRows start column (.fixed cells)
  | variable {cells : List (Option ByteArray)} :
      Binary.ColumnWire input numRows start column cells →
      ColumnWire input numRows start column (.variable cells)
  | category {metadata : Category.Levels} {labels : List (Option Value)} :
      Category.CategoryColumnWire input numRows start column metadata labels →
      ColumnWire input numRows start column
        (.category metadata (indexCells input numRows start column)
          (levelCells input start column metadata))
  | temporal {metadata : Category.Temporal} {cells : List (Option Fixed.Scalar)} :
      column.values.type = metadata.valuesType → metadata.written = true →
      Fixed.ColumnWire input numRows start column cells →
      ColumnWire input numRows start column (.temporal metadata cells)

inductive ColumnsWire (input : KBytes) (numRows : Nat) :
    Nat → List Column → List Cells → Nat → Prop
  | nil (cursor : Nat) : ColumnsWire input numRows cursor [] [] cursor
  | cons {cursor stop : Nat} {column : Column} {columns : List Column}
      {cells : Cells} {rest : List Cells} :
      ColumnWire input numRows cursor column cells →
      ColumnsWire input numRows (cursor + Category.extent column cells.kind) columns rest stop →
      ColumnsWire input numRows cursor (column :: columns) (cells :: rest) stop

/-- One physical column: its name, its legacy type and its tagged cells. -/
structure PhysicalColumn where
  name : String
  type : ValueType
  cells : Cells
  deriving DecidableEq

def physical (columns : List Column) (cells : List Cells) : List PhysicalColumn :=
  (columns.zip cells).map fun pair => ⟨pair.1.name, pair.1.values.type, pair.2⟩

/-- The whole-file relation: metadata, layout and the physical columns. -/
structure Wire {input : KBytes} (framing : LegacyFraming input) (table : Table)
    (cells : List Cells) (observation : List PhysicalColumn) : Prop where
  metadata : Category.MetadataAt framing table (cells.map Cells.kind)
  headerPadding : input.read 4 4 = 0
  layout : ColumnsWire input table.numRows dataStart table.columns cells framing.metadataStart
  observed : observation = physical table.columns cells

def PhysicalColumn.ofFixed (column : Fixed.PhysicalColumn) : PhysicalColumn :=
  ⟨column.name, column.type, .fixed column.cells⟩

def PhysicalColumn.ofBinary (column : Binary.PhysicalColumn) : PhysicalColumn :=
  ⟨column.name, column.type, .variable column.cells⟩

/-! ## A checker

It dispatches each column to the checker of its kind. -/

inductive ProfileError where
  | metadata (error : Error)
  | headerPadding
  | fixed (error : Fixed.ProfileError)
  | variable (error : Binary.ProfileError)
  | category (error : Category.ProfileError)
  | temporal (index : Nat)
  | unsupportedType (index : Nat)
  | trailingBytes (cursor : Nat)
  deriving DecidableEq, Repr

def ensure (condition : Prop) [Decidable condition] (error : ProfileError) :
    Except ProfileError Unit :=
  if condition then .ok () else .error error

def checkPlainColumn (input : KBytes) (numRows index cursor : Nat) (column : Column) :
    Except ProfileError Cells :=
  if Fixed.fixedWidth column.values.type then
    match Fixed.checkColumn input numRows index cursor column with
    | .ok cells => .ok (.fixed cells)
    | .error error => .error (.fixed error)
  else if Binary.variableWidth column.values.type then
    match Binary.checkColumn input numRows index cursor column with
    | .ok cells => .ok (.variable cells)
    | .error error => .error (.variable error)
  else .error (.unsupportedType index)

def checkColumn (input : KBytes) (numRows index cursor : Nat) (column : Column) :
    Category.Kind → Except ProfileError Cells
  | .plain => checkPlainColumn input numRows index cursor column
  | .category metadata =>
    match Category.checkCategoryColumn input numRows index cursor column metadata with
    | .ok _ => .ok (.category metadata (indexCells input numRows cursor column)
        (levelCells input cursor column metadata))
    | .error error => .error (.category error)
  | .temporal metadata =>
    if column.values.type = metadata.valuesType ∧ metadata.written = true then
      match Fixed.checkColumn input numRows index cursor column with
      | .ok cells => .ok (.temporal metadata cells)
      | .error error => .error (.fixed error)
    else .error (.temporal index)

def checkColumns (input : KBytes) (limit numRows : Nat) :
    Nat → Nat → List Column → List Category.Kind → Except ProfileError (List Cells)
  | _, cursor, [], [] => if cursor = limit then .ok [] else .error (.trailingBytes cursor)
  | index, cursor, column :: columns, kind :: kinds => do
    let cells ← checkColumn input numRows index cursor column kind
    let rest ← checkColumns input limit numRows (index + 1)
      (cursor + Category.extent column kind) columns kinds
    return cells :: rest
  | _, cursor, _, _ => .error (.trailingBytes cursor)

def readFile {input : KBytes} (framing : LegacyFraming input) :
    Except ProfileError (List PhysicalColumn) := do
  let (table, kinds) ← (Category.readMetadata framing).mapError .metadata
  ensure (input.read 4 4 = 0) .headerPadding
  let cells ← checkColumns input framing.metadataStart table.numRows 0 dataStart table.columns
    kinds
  return physical table.columns cells

end Silmaril.Formats.Feather.V1.Physical
