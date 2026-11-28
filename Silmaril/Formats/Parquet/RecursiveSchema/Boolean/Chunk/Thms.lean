module

public import Silmaril.Formats.Parquet.RecursiveSchema.Boolean.Chunk.Defs
import Silmaril.Formats.Parquet.Page.Thms
import Silmaril.Formats.Parquet.Footer.Thms
import Silmaril.Formats.Parquet.Plain.Thms
import Silmaril.Proofs.Formats.Parquet.RecursiveSchema.Boolean.Chunk.Page
import Silmaril.Proofs.Formats.Parquet.RecursiveSchema.Boolean.Chunk.Read

namespace Silmaril.Formats.Parquet.RecursiveSchema.Boolean.Chunk

open ListPath.Chunk (Sections State)

public section

theorem Carrier.original_span {schemaLimits : Snapshot.Limits} {snapshot : Snapshot.Checked}
    {column group : Nat} {binding : Binding schemaLimits snapshot column} (carrier : Carrier binding group) :
    (carrier.span.start : Int) = carrier.chunk.metadata.dataPageOffset ∧
      (carrier.span.stop : Int) = carrier.chunk.metadata.dataPageOffset + carrier.chunk.metadata.totalCompressedSize ∧
      carrier.span.start < carrier.span.stop ∧ carrier.span.stop ≤ snapshot.footer.start := by
  obtain ⟨start, stop, _, bounds⟩ := Footer.checkDataSpan_some_iff.mp carrier.originalSpan
  simpa only [carrier.offsets.1, Option.getD_none] using And.intro start (And.intro stop bounds)

theorem decodeV1_wire {limits : Limits} {plan : Plan} {source : Bytes} {frame : Page.Frame}
    {start : State} {remaining ceiling : Nat} {decoded : Decoded}
    (read : decodeV1 limits plan source frame start remaining ceiling = .ok decoded) :
    V1Wire limits plan source frame start remaining ceiling decoded :=
  Proofs.Formats.Parquet.RecursiveSchema.Boolean.Chunk.decode_v1_wire read

theorem decodeV2_wire {limits : Limits} {plan : Plan} {source : Bytes} {frame : Page.Frame}
    {start : State} {remaining ceiling : Nat} {decoded : Decoded}
    (read : decodeV2 limits plan source frame start remaining ceiling = .ok decoded) :
    V2Wire limits plan source frame start remaining ceiling decoded :=
  Proofs.Formats.Parquet.RecursiveSchema.Boolean.Chunk.decode_v2_wire read

/-- The packed suffix is exactly sized, with one LSB-first bit for each
present Boolean, including false. Absent slots consume no bits. -/
theorem SlotsWire.packed_bits {plan : Plan} {suffix : Bytes} {start : State} {ceiling : Nat}
    {sections : Sections} {reps defs : List Nat} {decoded : Decoded}
    (wire : SlotsWire plan suffix start ceiling sections reps defs decoded) :
    suffix.length = Plain.booleanByteCount ((mask plan defs).count true) ∧
      (decoded.values.filterMap id).length = (mask plan defs).count true ∧
      ∀ index, (bound : index < (decoded.values.filterMap id).length) →
        (suffix.toList[index / 8]?).map (fun byte => byte.toNat.testBit (index % 8)) =
          some ((decoded.values.filterMap id)[index]'bound) :=
  Plain.decodeBoolean_ok_iff.mp wire.packed

theorem read_wire {schemaLimits : Snapshot.Limits} {snapshot : Snapshot.Checked} {column group : Nat}
    {binding : Binding schemaLimits snapshot column} {limits : Limits}
    {carrier : Carrier binding group} {output : Observation}
    (accepted : Parquet.RecursiveSchema.Boolean.Chunk.read limits carrier = .ok output) : Wire limits carrier output :=
  Proofs.Formats.Parquet.RecursiveSchema.Boolean.Chunk.read_wire accepted

/-- Each observed page is checked at its original absolute header offset. -/
theorem Wire.original_page {schemaLimits : Snapshot.Limits} {snapshot : Snapshot.Checked} {column group : Nat}
    {binding : Binding schemaLimits snapshot column} {limits : Limits}
    {carrier : Carrier binding group} {output : Observation}
    (wire : Wire limits carrier output) {page : ObservedPage} (member : page ∈ output.pages) :
    Page.readPage limits.framing snapshot.bytes carrier.span page.frame.header.start = .ok page.frame :=
  Page.readChunk_readPage wire.original _ (List.mem_map_of_mem member)

end

end Silmaril.Formats.Parquet.RecursiveSchema.Boolean.Chunk
