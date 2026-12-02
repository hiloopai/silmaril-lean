module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Writer.Defs
public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Thms
import Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Writer.Readback

public section

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Writer

open Values.Writer (observeBase reference)
open Signed.Writer (RecordColumn)

/-- The chosen physical form recovers the exact original typed buffer by
ordinal, including when a uniform run replaced its logical bytes. -/
theorem buffer_at {limits : BodyCompression.Zstd.Writer.Limits} {policy : Policy}
    {buffers : List KBytes} {body : BodyCompression.Zstd.Writer.Body}
    (written : BodyCompression.Zstd.Writer.emit limits (buffers.map (Internal.selectBuffer policy)) = .ok body)
    {ordinal : Nat} {logical : KBytes} (selected : buffers[ordinal]? = some logical) (wf : logical.wf = true) :
    ∃ descriptor decoded expanded,
      body.descriptors[ordinal]? = some descriptor ∧
      BodyCompression.readBuffers limits.body body.bytes.len body.bytes body.descriptors = .ok decoded ∧
      decoded[ordinal]? = some expanded ∧ expanded.plan.wire = descriptor ∧
      (body.bytes.slice descriptor.offset descriptor.length).toList =
        (BodyCompression.Zstd.Writer.Internal.piece (Internal.selectBuffer policy logical)).toList ∧
      expanded.bytes.toList = logical.toList ∧ BodyCompression.BufferWire limits.body body.bytes expanded :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Writer.buffer_at written selected wf

/-- The public compressed reader recovers the advertised schema, ordered
typed bases, original optional indices and reference-expanded batches
through exact EOS. Its wire witness relates logical buffers to the
original frame spans and preserves the separate null routes. -/
theorem emit_roundtrip {limits : Limits} {policy : Policy} {input : Values.Writer.Input} {wire : KBytes}
    (written : emit limits policy input = .ok wire) :
    ∃ bases batches, bases.Perm (input.bases.map observeBase) ∧ bases.map Prod.fst = input.baseOrder ∧
      reference input = some batches ∧
      batches.map (List.map Values.Writer.ObservedColumn.indices?) = input.records.map (List.map RecordColumn.indices?) ∧
      Stream.Internal.openWith (Values.Zstd.Internal.readNormalizedSchema limits.body.schemaNameBytes)
        limits.typed.stream wire =
        .ok (Compressed.Writer.schemaSize input.fields, (true, input.fields)) ∧
      Zstd.read limits wire = .ok ⟨input.fields, bases, batches, .eos (wire.len - 8)⟩ ∧
      TraceWire limits wire ⟨input.fields, bases, batches, .eos (wire.len - 8)⟩ :=
  Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Writer.emit_roundtrip written

end Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Writer
