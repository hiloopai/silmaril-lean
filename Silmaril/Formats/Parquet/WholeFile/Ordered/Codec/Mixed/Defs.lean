module

public import Silmaril.Data.IncludeBytes
public import Silmaril.Formats.Parquet.WholeFile.Ordered.Four.Defs

/-! The pinned mixed-codec fixture `mixed-codecs-v1.parquet` and its exact
expected ordered schema and cells.

The bytes are `data/parquet-ordered-codecs/mixed-codecs-v1.parquet`, SHA-256
`14d85ef1…64cc6dcfc`, written by `scripts/parquet-ordered-codecs/Generate.py`
with PyArrow 26.0.1. Its chunks are `label` SNAPPY, `count` UNCOMPRESSED, `note`
SNAPPY and `delta` SNAPPY, in two row groups. `scripts/parquet-ordered-codecs/Check.py`
independently checks the same schema, codecs and rows. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.Codec.Mixed

open Silmaril.Formats
open Silmaril.Formats.Parquet.WholeFile.Ordered.Four (Cell text int)

def bytes : Bytes :=
  ⟨include_bytes "../../../../../../../data/parquet-ordered-codecs/mixed-codecs-v1.parquet"⟩

/-- `label`, `count`, `note`, `delta` and all five rows, in file order. -/
def expected : List (String × Kind) × List (List (Option Cell)) :=
  ([("label", .byteArray .optional), ("count", .int32 .required),
      ("note", .byteArray .required), ("delta", .int32 .optional)],
    [[text (List.replicate 12 97), int 7, text [110, 111, 116, 101, 45, 48], none],
     [none, int (-1), text [], int 5],
     [text [], int 0, text [110, 111, 116, 101, 45, 50, 32, 110, 111, 116, 101, 45, 50], none],
     [text ((List.replicate 8 [0xFF, 0]).flatten), int 2147483647, text [110, 51], int (-3)],
     [none, int (-2147483648), text ((List.replicate 6 [110, 52]).flatten), int 0]])

end Silmaril.Formats.Parquet.WholeFile.Ordered.Codec.Mixed
