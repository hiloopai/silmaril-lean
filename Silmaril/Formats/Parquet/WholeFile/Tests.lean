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

private def ordinal : Field := ⟨"ordinal", .required⟩
private def payload : Field := ⟨"payload", .optional⟩

#guard match openFileOrdered {} v1 ordinal payload with
  | .ok checked =>
      checked.int32Binding.columnOrdinal = 0 && checked.byteArrayBinding.columnOrdinal = 1
  | .error _ => False

#guard match openFileOrdered {} v1 payload ordinal with
  | .error (.inl (.bind .int32 (.leafMismatch 1 _))) => True
  | _ => False

#guard match openFileOrdered {} badV1 ordinal payload with
  | .ok checked => match checked.readGroup {} 1 with
      | .error _ => True
      | .ok _ => False
  | .error _ => False

end Silmaril.Formats.Parquet.WholeFile
