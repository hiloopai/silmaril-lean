module

public import Silmaril.Formats.Parquet.Int32ByteArrayGroup.V2Plain.Frame.Defs
public import Silmaril.Formats.Parquet.Int32ByteArrayGroup.V2Plain.Thms
public import Silmaril.Formats.Parquet.Int32ByteArrayGroup.V2Plain.ByteArray.Defs
import Silmaril.Proofs.Formats.Parquet.Int32ByteArrayGroup.V2Plain.Frame

public section

namespace Silmaril.Formats.Parquet.Int32ByteArrayGroup.V2Plain

variable {layout : FlatColumn.Layout} {source : Bytes} {frame : Page.Frame} {slots : List (Option Int32)}

/-- The codec-0 witness fixes both page sizes, the V2 counts and required presence. -/
theorem FrameSlots.facts (witness : FrameSlots layout 0 source frame slots) :
    ∃ info, FrameFacts layout frame.value slots info :=
  Proofs.Formats.Parquet.Int32ByteArrayGroup.V2Plain.Frame.facts witness

/-- Null slots contribute to the column reader's declared count. -/
theorem FrameSlots.length (witness : FrameSlots layout 0 source frame slots) :
    slots.length = FlatColumn.pageSlots frame.value := by
  obtain ⟨_, h⟩ := witness.facts
  simpa only [FlatColumn.pageSlots, h.kind] using h.length

/-- The definition mask accounts for every BYTE_ARRAY null and forces
required slots to be present, even when a payload has zero length. -/
theorem ByteArray.FrameSlots.facts {xs : List (Option Bytes)}
    (witness : ByteArray.FrameSlots layout source frame xs) :
    ∃ info, FrameFacts layout frame.value xs info :=
  Proofs.Formats.Parquet.Int32ByteArrayGroup.V2Plain.Frame.byteArray_facts witness

namespace FrameFacts

variable {α ε : Type} {xs : List (Option α)} {info : Page.DataV2}

theorem admitPage_iff_no_crc {limits : FlatColumn.Limits} (h : FrameFacts layout frame.value xs info)
    (fits : PageFits limits frame.value) :
    FlatColumn.admitPage (ε := ε) .uncompressed limits Plain.ByteArray.File.policy layout frame.value = .ok () ↔
      frame.value.crc = none :=
  Proofs.Formats.Parquet.Int32ByteArrayGroup.V2Plain.Frame.admitPage_iff_no_crc h fits

theorem runPage_ok {limits : FlatColumn.Limits} {leaf : Footer.SchemaElement} {metadata : Footer.ColumnMetadata}
    {decode : FlatColumn.DecodePage α ε} (h : FrameFacts layout frame.value xs info)
    (rep : leaf.repetition = some layout.repetition)
    (decoded : decode leaf metadata frame.value (FlatColumn.frameBody source frame) = .ok xs) :
    FlatColumn.runPage .uncompressed limits decode leaf metadata source frame = .ok xs :=
  Proofs.Formats.Parquet.Int32ByteArrayGroup.V2Plain.Frame.runPage_ok h rep decoded

end FrameFacts

/-- For a witnessed page within bounds, the codec-0 PLAIN policy admits
the header exactly when the CRC is absent. -/
theorem admitPage_iff_no_crc {limits : FlatColumn.Limits} {ε : Type}
    (witness : FrameSlots layout 0 source frame slots)
    (fits : PageFits limits frame.value) :
    FlatColumn.admitPage (ε := ε) .uncompressed limits Plain.ByteArray.File.policy layout frame.value = .ok () ↔
      frame.value.crc = none := by
  obtain ⟨_, h⟩ := witness.facts
  exact h.admitPage_iff_no_crc fits

/-- The checked callback returns all witnessed slots. For codec 0 the
CRC restriction belongs to the separate header admission step. -/
theorem runPage_ok {limits : Limits} {leaf : Footer.SchemaElement} {metadata : Footer.ColumnMetadata}
    (codec : metadata.codec = 0) (witness : FrameSlots layout metadata.codec source frame slots)
    (fits : PageFits limits.column frame.value) (rep : leaf.repetition = some layout.repetition) :
    FlatColumn.runPage .uncompressed limits.column (decodeInt32 limits layout) leaf metadata source frame =
      .ok slots := by
  obtain ⟨_, h⟩ := (codec ▸ witness).facts
  exact h.runPage_ok rep (decodeInt32_complete codec witness fits)

end Silmaril.Formats.Parquet.Int32ByteArrayGroup.V2Plain
