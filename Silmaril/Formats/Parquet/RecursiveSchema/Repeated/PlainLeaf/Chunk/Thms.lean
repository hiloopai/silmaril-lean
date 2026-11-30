module

public import Silmaril.Formats.Parquet.RecursiveSchema.Repeated.PlainLeaf.Chunk.Defs
import Silmaril.Formats.Parquet.Page.Thms
import Silmaril.Formats.Parquet.Footer.Thms
import Silmaril.Proofs.Formats.Parquet.RecursiveSchema.Repeated.PlainLeaf.Chunk.Page
import Silmaril.Proofs.Formats.Parquet.RecursiveSchema.Repeated.PlainLeaf.Chunk.Read

namespace Silmaril.Formats.Parquet.RecursiveSchema.Repeated.PlainLeaf.Chunk

open ListPath.Chunk (State)

public section

variable {α : Type} {decode : ValueDecoder α} {physicalType : Footer.PhysicalType}

theorem Carrier.original_span {snapshot : Snapshot.Checked} {plan : Plan}
    {column group : Nat} (carrier : CarrierFor physicalType snapshot plan group column) :
    (carrier.span.start : Int) = carrier.chunk.metadata.dataPageOffset ∧
      (carrier.span.stop : Int) = carrier.chunk.metadata.dataPageOffset + carrier.chunk.metadata.totalCompressedSize ∧
      carrier.span.start < carrier.span.stop ∧ carrier.span.stop ≤ snapshot.footer.start := by
  obtain ⟨start, stop, _, bounds⟩ := Footer.checkDataSpan_some_iff.mp carrier.originalSpan
  simpa only [carrier.offsets.1, Option.getD_none] using And.intro start (And.intro stop bounds)

theorem decodeV1_wire {limits : Limits} {plan : Plan} {source : Bytes} {frame : Page.Frame}
    {start : State} {remaining ceiling : Nat} {decoded : Decoded α}
    (read : decodeV1 decode limits plan source frame start remaining ceiling = .ok decoded) :
    V1Wire decode limits plan source frame start remaining ceiling decoded :=
  Proofs.Formats.Parquet.RecursiveSchema.Repeated.PlainLeaf.Chunk.decode_v1_wire read

theorem decodeV2_wire {limits : Limits} {plan : Plan} {source : Bytes} {frame : Page.Frame}
    {start : State} {remaining ceiling : Nat} {decoded : Decoded α}
    (read : decodeV2 decode limits plan source frame start remaining ceiling = .ok decoded) :
    V2Wire decode limits plan source frame start remaining ceiling decoded :=
  Proofs.Formats.Parquet.RecursiveSchema.Repeated.PlainLeaf.Chunk.decode_v2_wire read

theorem read_wire {snapshot : Snapshot.Checked} {plan : Plan} {column group : Nat}
    {limits : Limits}
    {carrier : CarrierFor physicalType snapshot plan group column} {output : Observation α}
    (accepted : Parquet.RecursiveSchema.Repeated.PlainLeaf.Chunk.read decode limits carrier = .ok output) : Wire decode limits carrier output :=
  Proofs.Formats.Parquet.RecursiveSchema.Repeated.PlainLeaf.Chunk.read_wire accepted

/-- Each observed page retains its original level, payload and cursor witness. -/
theorem Wire.page_wire {snapshot : Snapshot.Checked} {plan : Plan} {column group : Nat}
    {limits : Limits}
    {carrier : CarrierFor physicalType snapshot plan group column} {output : Observation α}
    (wire : Wire decode limits carrier output) {page : ObservedPage α} (member : page ∈ output.pages) :
    DataWire decode limits plan snapshot.bytes page.frame page.start
      (carrier.chunk.metadata.numValues.toNat - page.start.slots) carrier.rowGroup.numRows.toNat page.decoded :=
  Proofs.Formats.Parquet.RecursiveSchema.Repeated.PlainLeaf.Chunk.chain_page wire.checked member

/-- Each observed page is checked at its original absolute header offset. -/
theorem Wire.original_page {snapshot : Snapshot.Checked} {plan : Plan} {column group : Nat}
    {limits : Limits}
    {carrier : CarrierFor physicalType snapshot plan group column} {output : Observation α}
    (wire : Wire decode limits carrier output) {page : ObservedPage α} (member : page ∈ output.pages) :
    Page.readPage limits.framing snapshot.bytes carrier.span page.frame.header.start = .ok page.frame :=
  Page.readChunk_readPage wire.original _ (List.mem_map_of_mem member)

end

end Silmaril.Formats.Parquet.RecursiveSchema.Repeated.PlainLeaf.Chunk
