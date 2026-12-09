module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.Codec.Defs
public import Silmaril.Formats.Parquet.WholeFile.Ordered.Reader.Defs

/-! An executable reader for the per-chunk codec relation.

It opens and binds the file with the unchanged `Ordered.openFile`. For every
footer group and every leaf it looks up that chunk's footer codec, rejects any
codec other than 0 or 1, and reads the chunk with `FlatColumn.readColumnFor`
under that codec. `readColumnFor` checks the codec again against the chunk
metadata and verifies Snappy page checksums. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered.Codec

open Silmaril.Relational
open Silmaril.Formats.Parquet
open Silmaril.Formats.Parquet.Int32ByteArrayGroup

inductive Error where
  | ordered (reason : Ordered.Error)
  | missingChunk (group ordinal : Nat)
  | unsupportedCodec (group ordinal : Nat) (codec : Int)
  deriving DecidableEq, Repr

/-- The supported codec declared by the footer for one chunk. -/
def chunkCodec (snapshot : Snapshot.Checked) (index ordinal : Nat) : Except Error ChunkCodec :=
  match snapshot.groupAt index with
  | none => .error (.ordered (.groupIndex index))
  | some group =>
    match group.columns[ordinal]? with
    | none => .error (.missingChunk index ordinal)
    | some column =>
      match ChunkCodec.ofId? column.metadata.codec with
      | none => .error (.unsupportedCodec index ordinal column.metadata.codec)
      | some codec => .ok codec

/-- Read one leaf chunk of one group under its footer codec. -/
def readBound {snapshot : Snapshot.Checked} (limits : Limits) (index : Nat) :
    (bound : Ordered.Bound snapshot) → Except Error (List (Option (Value bound.column.2)))
  | ⟨(_, .int32 layout), binding⟩ => do
    let codec ← chunkCodec snapshot index binding.columnOrdinal
    (FlatColumn.readColumnFor codec.profile binding limits.column Plain.ByteArray.File.policy
      (decodeInt32 limits layout codec) index).mapError
        (fun reason => .ordered (.int32 index binding.columnOrdinal reason))
  | ⟨(_, .byteArray layout), binding⟩ => do
    let codec ← chunkCodec snapshot index binding.columnOrdinal
    (FlatColumn.readColumnFor codec.profile binding limits.column Plain.ByteArray.File.policy
      (decodeByteArray limits layout) index).mapError
        (fun reason => .ordered (.byteArray index binding.columnOrdinal reason))

/-- Read every leaf of footer group `index`, aligned to the footer row count. -/
def readGroup (checked : Ordered.Checked) (limits : Limits) (index : Nat) :
    Except Error (Scan.Columns checked.schema Value) := do
  let some group := checked.snapshot.groupAt index | throw (.ordered (.groupIndex index))
  let rows := group.numRows.toNat
  let values ← Ordered.sequenceFin (β := fun i => List (Option (Value (checked.schema.kind i).2)))
    fun i => readBound limits index (checked.bound.get i)
  if aligned : ∀ i, (values i).length = rows then pure ⟨rows, values, aligned⟩
  else throw (.ordered (.alignment index))

def readFile (limits : Limits) (source : Silmaril.Formats.Bytes) :
    Except Error (Scan.Observation String Value) := do
  let checked ← (Ordered.openFile limits source).mapError .ordered
  let groups ← (List.range checked.snapshot.groupCount).mapM (readGroup checked limits)
  pure ⟨checked.schema, (groups.map AlignedColumns.toRows).flatten⟩

end Silmaril.Formats.Parquet.WholeFile.Ordered.Codec
