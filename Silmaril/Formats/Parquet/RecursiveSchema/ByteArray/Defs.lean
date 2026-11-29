module

public import Silmaril.Formats.Parquet.RecursiveSchema.Repeated.PlainLeaf.Chunk.Defs
public import Silmaril.Formats.Parquet.Plain.ByteArray.Defs

/-! Read one original opaque BYTE_ARRAY leaf in an unindexed UNCOMPRESSED
PLAIN V1 or V2 chunk. Optional slots keep empty bytes distinct from absence. -/

namespace Silmaril.Formats.Parquet.RecursiveSchema.ByteArray

open Repeated

@[expose] public section

abbrev Source := PlainLeaf.Source .byteArray
abbrev openFile := PlainLeaf.openFile .byteArray
abbrev CarrierFor := PlainLeaf.Chunk.CarrierFor .byteArray
abbrev Carrier := @PlainLeaf.Chunk.Carrier .byteArray
abbrev bindFor := PlainLeaf.Chunk.bindFor .byteArray
abbrev bind := @PlainLeaf.Chunk.bind .byteArray
abbrev Observation := PlainLeaf.Chunk.Observation Bytes

structure Limits where
  chunk : PlainLeaf.Chunk.Limits := {}
  /-- Bounds on the encoded value section of each page and on each value. -/
  values : Plain.ByteArray.Limits := ⟨16 * 1024 * 1024, 16 * 1024 * 1024⟩

variable {snapshot : Snapshot.Checked} {column group : Nat}

def readFor (limits : Limits) {plan : PlainLeaf.Plan} (carrier : CarrierFor snapshot plan group column) :
    Except PlainLeaf.Chunk.Error Observation :=
  PlainLeaf.Chunk.read (Plain.ByteArray.decode limits.values) limits.chunk carrier

abbrev WireFor (limits : Limits) {plan : PlainLeaf.Plan} (carrier : CarrierFor snapshot plan group column)
    (output : Observation) : Prop :=
  PlainLeaf.Chunk.Wire (Plain.ByteArray.decode limits.values) limits.chunk carrier output

variable {schemaLimits : Snapshot.Limits}
variable {binding : PlainLeaf.Binding .byteArray schemaLimits snapshot column}

def read (limits : Limits) (carrier : Carrier binding group) :
    Except PlainLeaf.Chunk.Error Observation :=
  readFor limits carrier

abbrev Wire (limits : Limits) (carrier : Carrier binding group) (output : Observation) : Prop :=
  WireFor limits carrier output

/-- The original absolute payload span consists of ordered little-endian
length prefixes and opaque octets for the fully defined slots. -/
structure PayloadWire (limits : Limits) (plan : PlainLeaf.Plan) (source : Bytes)
    (decoded : PlainLeaf.Chunk.Decoded Bytes) : Prop where
  original : ∃ suffix, let span := decoded.sections.values
    let values := decoded.values.filterMap id
    decoded.sections.origin = .file ∧
    source.slice? span.start (some span.stop) = some suffix ∧
    suffix.toList = Plain.ByteArray.wire values ∧
    span.stop - span.start = Plain.ByteArray.encodedSize values ∧
    span.stop - span.start ≤ limits.values.totalBytes ∧
    decoded.values.map Option.isSome = PlainLeaf.Chunk.mask plan decoded.definitions ∧
    values.length = (PlainLeaf.Chunk.mask plan decoded.definitions).count true ∧
    ∀ value ∈ values, value.length < Plain.ByteArray.lengthLimit ∧ value.length ≤ limits.values.valueBytes

end

end Silmaril.Formats.Parquet.RecursiveSchema.ByteArray
