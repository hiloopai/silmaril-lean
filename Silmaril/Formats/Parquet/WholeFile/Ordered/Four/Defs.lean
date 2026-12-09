module

public import Silmaril.Data.IncludeBytes
public import Silmaril.Formats.Parquet.WholeFile.Ordered.Defs

/-! The generated four-leaf fixture `ordered-four-v1.parquet` and its exact
expected ordered schema and cells.

The bytes are `data/parquet-ordered-leaves/ordered-four-v1.parquet` (1183 bytes,
SHA-256 `baf64a40…df8908`), written by `scripts/parquet-ordered-leaves/Generate.py`
with PyArrow 26.0.1. `scripts/parquet-ordered-leaves/Check.py` independently
checks the same schema and rows. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.Four

open Silmaril.Formats
open Silmaril.Relational

def bytes : Bytes :=
  ⟨include_bytes "../../../../../../data/parquet-ordered-leaves/ordered-four-v1.parquet"⟩

/-- A cell with its physical kind made explicit. -/
inductive Cell where
  | int32 (value : Int32)
  | bytes (value : Bytes)
  deriving DecidableEq

def encodeCell : (kind : Kind) → Option (Value kind) → Option Cell
  | .int32 _, value => value.map Cell.int32
  | .byteArray _, value => value.map Cell.bytes

/-- The ordered schema and the row-major cells of an observation. -/
def normalized (table : Scan.Observation String Value) :
    List (String × Kind) × List (List (Option Cell)) :=
  let positions := List.finRange table.schema.width
  (positions.map table.schema.kind,
    table.rows.map fun row => positions.map fun i => encodeCell (table.schema.kind i).2 (row i))

def text (bytes : List UInt8) : Option Cell := some (.bytes (Bytes.ofList bytes))
def int (value : Int32) : Option Cell := some (.int32 value)

/-- `label`, `count`, `note`, `delta` and all five rows, in file order. -/
def expected : List (String × Kind) × List (List (Option Cell)) :=
  ([("label", .byteArray .optional), ("count", .int32 .required),
      ("note", .byteArray .required), ("delta", .int32 .optional)],
    [[text [97], int 7, text [110, 48], none],
     [none, int (-1), text [], int 5],
     [text [], int 0, text [110, 50], none],
     [text [0xFF, 0], int 2147483647, text [110, 51], int (-3)],
     [none, int (-2147483648), text [110, 52], int 0]])

end Silmaril.Formats.Parquet.WholeFile.Ordered.Four
