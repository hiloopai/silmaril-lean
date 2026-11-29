module

public import Silmaril.Formats.Parquet.RecursiveSchema.ByteArray.Defs
public import Silmaril.Formats.Parquet.RecursiveSchema.Repeated.PlainLeaf.Schema.Thms
public import Silmaril.Formats.Parquet.RecursiveSchema.Repeated.PlainLeaf.Chunk.Thms
import Silmaril.Proofs.Formats.Parquet.RecursiveSchema.ByteArray.Read

namespace Silmaril.Formats.Parquet.RecursiveSchema.ByteArray

open Repeated

public section

variable {schemaLimits : Snapshot.Limits} {snapshot : Snapshot.Checked} {column group : Nat}
variable {binding : PlainLeaf.Binding .byteArray schemaLimits snapshot column}

theorem read_wire {limits : Limits} {carrier : Carrier binding group} {output : Observation}
    (accepted : read limits carrier = .ok output) : Wire limits carrier output :=
  PlainLeaf.Chunk.read_wire accepted

/-- Each accepted page retains the original stored span and the exact
opaque value sequence, including the separate prefixes of empty values. -/
theorem Wire.payload {limits : Limits} {carrier : Carrier binding group} {output : Observation}
    (wire : Wire limits carrier output) {page : PlainLeaf.Chunk.ObservedPage Bytes}
    (member : page ∈ output.pages) : PayloadWire limits binding.plan snapshot.bytes page.decoded :=
  Proofs.Formats.Parquet.RecursiveSchema.ByteArray.payload_on_wire (PlainLeaf.Chunk.Wire.page_wire wire member)

/-- Locate a present value's four-byte length word and value octets directly
in the original file. The prefix list counts only earlier defined slots. -/
theorem PayloadWire.value_at {limits : Limits} {plan : PlainLeaf.Plan} {source : Bytes}
    {decoded : PlainLeaf.Chunk.Decoded Bytes} (wire : PayloadWire limits plan source decoded)
    {before after : List Bytes} {value : Bytes}
    (position : decoded.values.filterMap id = before ++ value :: after) :
    let span := decoded.sections.values
    let start := span.start + (Plain.ByteArray.wire before).length
    start + 4 + value.length ≤ span.stop ∧
    source.slice? start (some (start + 4)) = some (Bytes.ofList (KBytes.unpack 4 value.length)) ∧
    source.slice? (start + 4) (some (start + 4 + value.length)) = some value :=
  Proofs.Formats.Parquet.RecursiveSchema.ByteArray.value_at wire position

end

end Silmaril.Formats.Parquet.RecursiveSchema.ByteArray
