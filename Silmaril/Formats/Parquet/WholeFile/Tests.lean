module

import Batteries.Data.Except
import Silmaril.Data.IncludeBytes
import Silmaril.Formats.Parquet.WholeFile.Thms
meta import Silmaril.Data.IncludeBytes
meta import Silmaril.Formats.Parquet.Int32ByteArrayGroup.Defs
meta import Silmaril.Formats.Parquet.WholeFile.Defs

/-! Executable controls for the fixed two-leaf PLAIN profile.

The positive bytes and malformed referenced-chunk bytes are independently
checked by the PyArrow 26.0.1 and Thrift 0.25.0 oracle in
`scripts/parquet-int32-byte-array-group/Check.py`. -/

namespace Silmaril.Formats.Parquet.WholeFile

open Silmaril.Formats
open Silmaril.Formats.Parquet.Int32ByteArrayGroup

private def v1 : Bytes :=
  ⟨include_bytes "../../../../data/parquet-plain-byte-array-file/plain-byte-array-v1.parquet"⟩

private def badV1 : Bytes :=
  ⟨include_bytes "../../../../data/parquet-plain-byte-array-file/plain-byte-array-v1-bad-length.parquet"⟩

private def reversedV1 : Bytes :=
  ⟨include_bytes "../../../../data/parquet-plain-byte-array-file/reversed-plain-v1.parquet"⟩

private def extraColumnV1 : Bytes :=
  ⟨include_bytes "../../../../data/parquet-plain-byte-array-file/extra-column-v1.parquet"⟩

private def ordinal : Field := ⟨"ordinal", .required⟩
private def payload : Field := ⟨"payload", .optional⟩

private def payloadSlots (group : Nat) : List (Option Bytes) :=
  if group = 0 then
    [some .empty, none, some (Bytes.ofList [0xFF, 0, 0x80, 0]),
      some (Bytes.ofList (List.replicate 48 120 ++ [0]))] ++
      List.replicate 4 none ++
      [some (Bytes.ofList [0, 0]), some (Bytes.ofList [0xC3, 0xA9, 0]), none,
        some (Bytes.ofList (List.replicate 36 121 ++ [0]))]
  else
    [some .empty, none, some (Bytes.ofList [0xFF, 0, 0x80, 1]),
      some (Bytes.ofList (List.replicate 48 120 ++ [1]))] ++
      List.replicate 4 none ++
      [some (Bytes.ofList [0, 1]), some (Bytes.ofList [0xC3, 0xA9, 1]), none,
        some (Bytes.ofList (List.replicate 36 121 ++ [1]))]

private def expectedRows (group : Nat) : List Row :=
  (payloadSlots group).zipIdx.map fun (value, row) =>
    (some (Int32.ofNat (12 * group + row)), value)

#guard match openFileOrdered {} v1 ordinal payload with
  | .ok checked => checked.int32Binding.columnOrdinal = 0 && checked.byteArrayBinding.columnOrdinal = 1
  | .error _ => False

#guard readFileRowGroup {} v1 ordinal payload 0 = .ok (expectedRows 0)
#guard readFileRowGroup {} v1 ordinal payload 1 = .ok (expectedRows 1)

#guard match readFileOrdered {} extraColumnV1 ordinal payload with
  | .error (.inr (.schemaLength 4)) => True
  | _ => False

#guard match openFileOrdered {} v1 payload ordinal with
  | .error (.inl (.bind .int32 (.leafMismatch 1 _))) => True
  | _ => False

#guard match openFileOrdered {} reversedV1 ordinal payload with
  | .error (.inr (.int32Position 1)) => True
  | _ => False

#guard match openFileOrdered {} badV1 ordinal payload with
  | .ok checked => checked.readGroup {} 1 ==
      .error (.byteArray (.page 1 1 "payload" 1 608
        (.decode (.scalar (.plain .truncated)))))
  | .error _ => False

end Silmaril.Formats.Parquet.WholeFile
