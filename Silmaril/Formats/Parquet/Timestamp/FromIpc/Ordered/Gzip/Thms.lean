module

public import Silmaril.Formats.Parquet.Timestamp.FromIpc.Ordered.Gzip.Defs
import Silmaril.Proofs.Formats.Parquet.Timestamp.FromIpc.Ordered.Gzip.Readback

public section

namespace Silmaril.Formats.Parquet.Timestamp.FromIpc.Ordered.Gzip

open Arrow.TimestampStream.Ordered (Stream)

/-- The emitted file reads back to the complete ordered input observation. -/
theorem emit_readback {limits : Limits} {source : Stream} {wire : Bytes}
    (written : emit limits source = .ok wire) :
    ∃ projection : Leaf.Projection.Checked, Ordered.FooterMatches projection source ∧
      Leaf.Projection.readAll (Ordered.readbackLimits limits.ordered) wire (Ordered.ordinals source) =
        .ok ⟨projection.schema, projection.trace (Ordered.readbackLimits limits.ordered)⟩ ∧
      (projection.trace (Ordered.readbackLimits limits.ordered)).termination = .eos ∧
      Leaf.Projection.ToIpc.observation (projection.trace (Ordered.readbackLimits limits.ordered)) = source :=
  Proofs.Formats.Parquet.Timestamp.FromIpc.Ordered.Gzip.emit_readback written

/-- Within the input byte cap, the original IPC error precedes every Parquet writer decision. -/
theorem convert_source_error {ipc : Arrow.Limits} {limits : Limits} {input : KBytes}
    {cause : Arrow.TimestampStream.Ordered.Error}
    (fits : input.len ≤ limits.ordered.writer.maxInputBytes)
    (failed : Arrow.TimestampStream.Ordered.read ipc input = .error cause) :
    convert ipc limits input = .error (.ordered (.source cause)) :=
  Proofs.Formats.Parquet.Timestamp.FromIpc.Ordered.Gzip.convert_source_error fits failed

/-- Successful reverse conversion preserves input IPC through exact EOS and recovers the exact ordered Parquet observation. -/
theorem convert_readback {ipc : Arrow.Limits} {limits : Limits} {input : KBytes} {wire : Bytes}
    (written : convert ipc limits input = .ok wire) :
    ∃ (source : Stream) (projection : Leaf.Projection.Checked) (start : Nat),
      Arrow.TimestampStream.Ordered.read ipc input = .ok source ∧
      Arrow.TimestampStream.Ordered.readSchema ipc input = .ok (source.fields, start) ∧
      Arrow.TimestampStream.Ordered.BatchesWire ipc input source.fields ipc.batches start source.batches ∧
      Ordered.FooterMatches projection source ∧
      Leaf.Projection.readAll (Ordered.readbackLimits limits.ordered) wire (Ordered.ordinals source) =
        .ok ⟨projection.schema, projection.trace (Ordered.readbackLimits limits.ordered)⟩ ∧
      (projection.trace (Ordered.readbackLimits limits.ordered)).termination = .eos ∧
      Leaf.Projection.ToIpc.observation (projection.trace (Ordered.readbackLimits limits.ordered)) = source :=
  Proofs.Formats.Parquet.Timestamp.FromIpc.Ordered.Gzip.convert_readback written

end Silmaril.Formats.Parquet.Timestamp.FromIpc.Ordered.Gzip
