module

public import Silmaril.Formats.Feather.V1.Fixed.Defs
public import Silmaril.Formats.Feather.V1.Binary.Defs

@[expose] public section

/-! # Feather V1: mixed physical columns

This layer relates framed `FEA1` files to their physical columns when
fixed-width and variable-width columns share one file. It adds no decoder of
its own. Each column is related by the existing per-column relation of its
kind, tagged with that kind:

* `Fixed.ColumnWire` for `BOOL`, `INT8`–`INT64`, `UINT8`–`UINT64`, `FLOAT`
  and `DOUBLE`, with `Fixed.Scalar` cells;
* `Binary.ColumnWire` for `UTF8`, `BINARY`, `LARGE_UTF8` and `LARGE_BINARY`,
  with raw byte cells (UTF-8 checked for the `UTF8` types).

The metadata walk is `Metadata.MetadataAt` / `readTableMetadata`. The spans
are the same contiguous ones: the columns follow each other from offset 8,
in metadata column order, each at `offset` and spanning `total_bytes`, and the
last ends at the metadata. The physical columns keep that order.

`Fixed.Wire` and `Binary.Wire` embed into `Wire` (`of_fixed`, `of_binary` in
`Physical.Thms`), so files with only one kind of column are related as before.
Like those layers, this one uses no table carrier and only the elided union
tag; CATEGORY and temporal metadata are not admitted here. -/

namespace Silmaril.Formats.Feather.V1.Physical

open Silmaril Silmaril.Formats.Arrow
open Silmaril.Formats.Feather.V1.Int32 (dataStart)

/-- The cells of one physical column, tagged with its kind. -/
inductive Cells where
  | fixed (cells : List (Option Fixed.Scalar))
  | variable (cells : List (Option ByteArray))
  deriving DecidableEq

/-- One column at `start`, related by the relation of its kind. -/
inductive ColumnWire (input : KBytes) (numRows start : Nat) (column : Column) : Cells → Prop
  | fixed {cells : List (Option Fixed.Scalar)} :
      Fixed.ColumnWire input numRows start column cells →
      ColumnWire input numRows start column (.fixed cells)
  | variable {cells : List (Option ByteArray)} :
      Binary.ColumnWire input numRows start column cells →
      ColumnWire input numRows start column (.variable cells)

inductive ColumnsWire (input : KBytes) (numRows : Nat) :
    Nat → List Column → List Cells → Nat → Prop
  | nil (cursor : Nat) : ColumnsWire input numRows cursor [] [] cursor
  | cons {cursor stop : Nat} {column : Column} {columns : List Column}
      {cells : Cells} {rest : List Cells} :
      ColumnWire input numRows cursor column cells →
      ColumnsWire input numRows (cursor + column.values.totalBytes) columns rest stop →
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
  metadata : Metadata.MetadataAt framing table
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
  | unsupportedType (index : Nat)
  | trailingBytes (cursor : Nat)
  deriving DecidableEq, Repr

def ensure (condition : Prop) [Decidable condition] (error : ProfileError) :
    Except ProfileError Unit :=
  if condition then .ok () else .error error

def checkColumn (input : KBytes) (numRows index cursor : Nat) (column : Column) :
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

def checkColumns (input : KBytes) (limit numRows : Nat) :
    Nat → Nat → List Column → Except ProfileError (List Cells)
  | _, cursor, [] => if cursor = limit then .ok [] else .error (.trailingBytes cursor)
  | index, cursor, column :: columns => do
    let cells ← checkColumn input numRows index cursor column
    let rest ← checkColumns input limit numRows (index + 1) (cursor + column.values.totalBytes)
      columns
    return cells :: rest

def readFile {input : KBytes} (framing : LegacyFraming input) :
    Except ProfileError (List PhysicalColumn) := do
  let table ← (readTableMetadata framing).mapError .metadata
  ensure (input.read 4 4 = 0) .headerPadding
  let cells ← checkColumns input framing.metadataStart table.numRows 0 dataStart table.columns
  return physical table.columns cells

end Silmaril.Formats.Feather.V1.Physical
