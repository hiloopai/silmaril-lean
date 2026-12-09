module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.Gzip.Defs
public import Silmaril.Formats.Parquet.WholeFile.Ordered.Reader.Defs

/-! An executable reader for the uncompressed/GZIP/Snappy/ZSTD/LZ4_RAW point.

It opens and binds the file with the unchanged `Ordered.openFile`. For every
footer group and leaf it dispatches on that chunk's footer codec (0, 1, 2, 6
or 7), rejects any other codec, and reads the chunk with `FlatColumn.readColumnFor`
under that codec. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.Gzip

open Silmaril.Relational
open Silmaril.Formats.Parquet

inductive Error where
  | openFile (reason : Ordered.Error)
  | groupIndex (group : Nat)
  | missingChunk (group ordinal : Nat)
  | unsupportedCodec (group ordinal : Nat) (codec : Int)
  | int32 (group ordinal : Nat) (reason : FlatColumn.Error Int32Error)
  | byteArray (group ordinal : Nat) (reason : FlatColumn.Error ByteArrayError)
  | alignment (group : Nat)
  deriving DecidableEq, Repr

/-- The supported codec declared by the footer for one chunk. -/
def chunkCodec (snapshot : Snapshot.Checked) (index ordinal : Nat) : Except Error ChunkCodec :=
  match snapshot.groupAt index with
  | none => .error (.groupIndex index)
  | some group =>
    match group.columns[ordinal]? with
    | none => .error (.missingChunk index ordinal)
    | some column =>
      match ChunkCodec.ofId? column.metadata.codec with
      | none => .error (.unsupportedCodec index ordinal column.metadata.codec)
      | some codec => .ok codec

def readBound {snapshot : Snapshot.Checked} (limits : Limits) (index : Nat) :
    (bound : Ordered.Bound snapshot) → Except Error (List (Option (Value bound.column.2)))
  | ⟨(_, .int32 layout), binding⟩ => do
    let codec ← chunkCodec snapshot index binding.columnOrdinal
    (FlatColumn.readColumnFor codec.profile binding limits.base.base.column Plain.ByteArray.File.policy
      (decodeInt32 limits layout codec) index).mapError (.int32 index binding.columnOrdinal)
  | ⟨(_, .byteArray layout), binding⟩ => do
    let codec ← chunkCodec snapshot index binding.columnOrdinal
    (FlatColumn.readColumnFor codec.profile binding limits.base.base.column Plain.ByteArray.File.policy
      (decodeByteArray limits layout codec) index).mapError (.byteArray index binding.columnOrdinal)

def readGroup (checked : Ordered.Checked) (limits : Limits) (index : Nat) :
    Except Error (Scan.Columns checked.schema Value) := do
  let some group := checked.snapshot.groupAt index | throw (.groupIndex index)
  let rows := group.numRows.toNat
  let values ← Ordered.sequenceFin (β := fun i => List (Option (Value (checked.schema.kind i).2)))
    fun i => readBound limits index (checked.bound.get i)
  if aligned : ∀ i, (values i).length = rows then pure ⟨rows, values, aligned⟩
  else throw (.alignment index)

def readFile (limits : Limits) (source : Silmaril.Formats.Bytes) :
    Except Error (Scan.Observation String Value) := do
  let checked ← (Ordered.openFile limits.base.base source).mapError .openFile
  let groups ← (List.range checked.snapshot.groupCount).mapM (readGroup checked limits)
  pure ⟨checked.schema, (groups.map AlignedColumns.toRows).flatten⟩

end Silmaril.Formats.Parquet.WholeFile.Ordered.Gzip
