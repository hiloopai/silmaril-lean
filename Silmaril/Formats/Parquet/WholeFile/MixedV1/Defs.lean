module

public import Silmaril.Data.IncludeBytes
public import Silmaril.Formats.Parquet.WholeFile.Defs

/-! The checked-in two-leaf PLAIN Parquet fixture `mixed-v1.parquet` and its
exact expected observation.

The bytes are `data/parquet-mixed-row-window/mixed-v1.parquet` (1796 bytes,
one row group). The expected schema and cells are the ones independently
checked by the PyArrow 26.0.1 and Thrift 0.25.0 oracle in
`scripts/parquet-int32-byte-array-group/Check.py`; here they are stated for the
kernel-checked validity theorem in `Thms.lean`. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.WholeFile.MixedV1

open Silmaril.Formats
open Silmaril.Relational
open Silmaril.Formats.Parquet.Int32ByteArrayGroup

/-- The exact fixture file bytes. -/
def bytes : Bytes :=
  ⟨include_bytes "../../../../../data/parquet-mixed-row-window/mixed-v1.parquet"⟩

/-- Leaf 0: the optional PLAIN INT32 column. -/
def number : Field := ⟨"number", .optional⟩

/-- Leaf 1: the optional PLAIN BYTE_ARRAY column. -/
def text : Field := ⟨"text", .optional⟩

def numbers : List (Option Int32) :=
  [none, some (-5), some (-2), some 0, some 3, none, some 7, some 8,
    none, none, none, none]

def texts : List (Option Bytes) :=
  [some (Bytes.ofList (List.replicate 24 [0xCE, 0xB1] |>.flatten)),
    some (Bytes.ofList (List.replicate 12 [115, 107, 105, 112] |>.flatten)), none,
    some (Bytes.ofList (List.replicate 12 [115, 107, 105, 112] |>.flatten)), none,
    some (Bytes.ofList [108, 97, 116, 101, 114]),
    some (Bytes.ofList (List.replicate 20 [0xE9, 0x9B, 0xAA] |>.flatten)),
    some (Bytes.ofList (List.replicate 12 [108, 97, 115, 116] |>.flatten)),
    some (Bytes.ofList (List.replicate 12 [111, 109, 105, 116] |>.flatten)), none,
    some (Bytes.ofList (List.replicate 12 [111, 109, 105, 116] |>.flatten)),
    some (Bytes.ofList (List.replicate 12 [111, 109, 105, 116] |>.flatten))]

/-- The twelve rows of the single row group, in file order. -/
def rows : List Row := numbers.zip texts

/-- The expected observation: ordered schema `number`, `text` and the twelve rows. -/
def table : Scan.Observation String Value := observation number text [rows]

end Silmaril.Formats.Parquet.WholeFile.MixedV1
