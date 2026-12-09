module

public import Silmaril.Formats.Arrow.BodyCompression.CodecEntry.Body.Defs
import Silmaril.Proofs.Formats.Arrow.BodyCompression.CodecEntry.Body

/-! # Codec entries over a RecordBatch body: soundness and the defaults

* `readBodyWith_sound`, `readPlainBody_sound`, `readRecordBody_sound`: with
  every entry of the collection sound, the checked readers are sound.
* `readRecordBody_expanded`, `readRecordBody_plain`: exactly when the
  dispatcher returns each view.
* `readRecordBody_unsupported`, `RecordBodyWire.unsupported`: a record naming
  a codec with no entry is rejected by the reader and has no witness.
  `RecordBodyWire.codec`: a witness's view names the record's own codec.
* `lz4_bodyWire_iff`, `lz4_readBodyWith_iff`, `lz4_recordBodyWire_iff`,
  `lz4_readRecordBody_iff`: under `standardCodecs`, codec 0 is exactly the
  existing LZ4 body relation and reader, after `readLz4Metadata`.
* `zstd_buffersWire_iff`, `zstd_bufferWire_toEntry`: the existing ZSTD
  descriptor relation is the `zstdEntry` relation buffer by buffer.
  `zstd_expandBuffers_toEntry`, `zstd_expandBuffers_ofEntry`: on plans whose
  length words are related, the existing ZSTD expander and expansion under
  `zstdEntry` succeed together with the same buffers. The ZSTD body reader's
  own budgets and frame-work preflight are not the generic ones; the ZSTD
  equivalence is stated below them. None of this uses ZSTD completeness. -/

public section

namespace Silmaril.Formats.Arrow.BodyCompression

open Silmaril Silmaril.Formats.Arrow

theorem readBodyWith_sound {entry : CodecEntry} (sound : entry.Sound) {limits : BodyLimits}
    {declared : Nat} {body : KBytes} {wires : List Buffer} {buffers : List EntryExpanded}
    (success : readBodyWith entry limits declared body wires = .ok buffers) :
    EntryBodyWire entry limits declared body wires buffers :=
  Proofs.Formats.Arrow.BodyCompression.CodecEntry.Body.readBodyWith_sound sound success

theorem readPlainBody_sound {limits : BodyLimits} {declared : Nat} {body : KBytes}
    {wires : List Buffer} {buffers : List KBytes}
    (success : readPlainBody limits declared body wires = .ok buffers) :
    PlainBodyWire limits declared body wires buffers :=
  Proofs.Formats.Arrow.BodyCompression.CodecEntry.Body.readPlainBody_sound success

theorem readRecordBody_expanded {collection : CodecCollection} {limits : BodyLimits}
    {ipc : Silmaril.Formats.Arrow.Limits} {fields : List Field} {record body : KBytes} {codec : Nat}
    {buffers : List EntryExpanded} :
    readRecordBody collection limits ipc fields record body = .ok (.expanded codec buffers) ↔
      ∃ entry metadata, collection.lookup codec = some entry ∧
        readMetadataWith codec ipc fields record = .ok metadata ∧
        readBodyWith entry limits metadata.bodyLength body metadata.batch.buffers =
          .ok buffers :=
  Proofs.Formats.Arrow.BodyCompression.CodecEntry.Body.readRecordBody_expanded

theorem readRecordBody_plain {collection : CodecCollection} {limits : BodyLimits}
    {ipc : Silmaril.Formats.Arrow.Limits} {fields : List Field} {record body : KBytes}
    {buffers : List KBytes} :
    readRecordBody collection limits ipc fields record body = .ok (.plain buffers) ↔
      ∃ batch bodyLength, readMessage ipc record = .ok ⟨.recordBatch batch, bodyLength⟩ ∧
        readPlainBody limits bodyLength body batch.buffers = .ok buffers :=
  Proofs.Formats.Arrow.BodyCompression.CodecEntry.Body.readRecordBody_plain

/-- With every entry of the collection sound, the checked dispatcher is sound. -/
theorem readRecordBody_sound {collection : CodecCollection}
    (sound : ∀ entry ∈ collection, entry.Sound) {limits : BodyLimits}
    {ipc : Silmaril.Formats.Arrow.Limits}
    {fields : List Field} {record body : KBytes} {view : BodyView}
    (success : readRecordBody collection limits ipc fields record body = .ok view) :
    RecordBodyWire collection limits ipc fields record body view :=
  Proofs.Formats.Arrow.BodyCompression.CodecEntry.Body.readRecordBody_sound sound success

/-- The checked dispatcher rejects a named codec with no entry. -/
theorem readRecordBody_unsupported {collection : CodecCollection} {limits : BodyLimits}
    {ipc : Silmaril.Formats.Arrow.Limits} {fields : List Field} {record body : KBytes} {codec : Nat}
    (named : readBodyCodec ipc record = .ok (some codec))
    (missing : collection.lookup codec = none) :
    readRecordBody collection limits ipc fields record body = .error (.unsupportedCodec codec) :=
  Proofs.Formats.Arrow.BodyCompression.CodecEntry.Body.readRecordBody_unsupported named missing

/-- The codec of a witness is the one its record names. -/
theorem RecordBodyWire.codec {collection : CodecCollection} {limits : BodyLimits}
    {ipc : Silmaril.Formats.Arrow.Limits} {fields : List Field} {record body : KBytes}
    {view : BodyView}
    (wire : RecordBodyWire collection limits ipc fields record body view) :
    readBodyCodec ipc record = .ok (match view with
      | .plain _ => none
      | .expanded codec _ => some codec) :=
  Proofs.Formats.Arrow.BodyCompression.CodecEntry.Body.RecordBodyWire.codec wire

/-- A record naming a codec with no entry has no witness. -/
theorem RecordBodyWire.unsupported {collection : CodecCollection} {limits : BodyLimits}
    {ipc : Silmaril.Formats.Arrow.Limits} {fields : List Field} {record body : KBytes} {codec : Nat}
    (named : readBodyCodec ipc record = .ok (some codec))
    (missing : collection.lookup codec = none) {view : BodyView} :
    ¬ RecordBodyWire collection limits ipc fields record body view :=
  Proofs.Formats.Arrow.BodyCompression.CodecEntry.Body.RecordBodyWire.unsupported named missing

theorem lz4_bodyWire_iff {limits : BodyLimits} {declared : Nat} {body : KBytes}
    {wires : List Buffer} {buffers : List EntryExpanded} :
    EntryBodyWire (lz4Entry limits) limits declared body wires buffers ↔
      Lz4Frame.BodyWire limits declared body wires buffers :=
  Proofs.Formats.Arrow.BodyCompression.CodecEntry.Body.lz4_bodyWire_iff

/-- The checked body reader under the default LZ4_FRAME entry succeeds
exactly when the existing LZ4 body reader does, with the same buffers. -/
theorem lz4_readBodyWith_iff {limits : BodyLimits} {declared : Nat} {body : KBytes}
    {wires : List Buffer} {buffers : List EntryExpanded} :
    readBodyWith (lz4Entry limits) limits declared body wires = .ok buffers ↔
      Lz4Frame.readBody limits declared body wires = .ok buffers :=
  Proofs.Formats.Arrow.BodyCompression.CodecEntry.Body.lz4_readBodyWith_iff

theorem lz4_recordBodyWire_iff {limits : BodyLimits} {zstd : BodyCompression.Limits}
    {ipc : Silmaril.Formats.Arrow.Limits} {fields : List Field} {record body : KBytes}
    {buffers : List EntryExpanded} :
    RecordBodyWire (standardCodecs limits zstd) limits ipc fields record body
        (.expanded 0 buffers) ↔
      ∃ metadata, readLz4Metadata ipc fields record = .ok metadata ∧
        Lz4Frame.BodyWire limits metadata.bodyLength body metadata.batch.buffers buffers :=
  Proofs.Formats.Arrow.BodyCompression.CodecEntry.Body.lz4_recordBodyWire_iff

theorem lz4_readRecordBody_iff {limits : BodyLimits} {zstd : BodyCompression.Limits}
    {ipc : Silmaril.Formats.Arrow.Limits} {fields : List Field} {record body : KBytes}
    {buffers : List EntryExpanded} :
    readRecordBody (standardCodecs limits zstd) limits ipc fields record body =
        .ok (.expanded 0 buffers) ↔
      ∃ metadata, readLz4Metadata ipc fields record = .ok metadata ∧
        Lz4Frame.readBody limits metadata.bodyLength body metadata.batch.buffers =
          .ok buffers :=
  Proofs.Formats.Arrow.BodyCompression.CodecEntry.Body.lz4_readRecordBody_iff

theorem zstd_bufferWire_toEntry {limits : BodyCompression.Limits} {body : KBytes}
    {buffer : ExpandedBuffer} (source : body.wf = true)
    (inside : buffer.plan.wire.offset + buffer.plan.wire.length ≤ body.len) :
    BufferWire limits body buffer ↔
      EntryBufferWire (zstdEntry limits) body buffer.plan.wire buffer.plan.encoding.lengthPrefix
        buffer.bytes :=
  Proofs.Formats.Arrow.BodyCompression.CodecEntry.Body.zstd_bufferWire_toEntry source inside

/-- The existing ZSTD descriptor-list relation is the entry relation of
`zstdEntry` on every buffer, with the same body, layout, descriptor and
aggregate expansion obligations. -/
theorem zstd_buffersWire_iff {limits : BodyCompression.Limits} {body : KBytes}
    {wires : List Buffer} {buffers : List ExpandedBuffer} :
    BuffersWire limits body wires buffers ↔
      body.wf = true ∧ BuffersFit body.len 0 wires ∧ buffers.map (·.plan.wire) = wires ∧
        (∀ buffer ∈ buffers, EntryBufferWire (zstdEntry limits) body buffer.plan.wire
          buffer.plan.encoding.lengthPrefix buffer.bytes) ∧
        (buffers.map (·.bytes.len)).sum ≤ limits.expandedBytes :=
  Proofs.Formats.Arrow.BodyCompression.CodecEntry.Body.zstd_buffersWire_iff

/-- Each successful expansion by the existing ZSTD expander is the expansion
under `zstdEntry`, buffer by buffer. -/
theorem zstd_expandBuffers_toEntry {limits : BodyCompression.Limits} {body : KBytes}
    {plans : List BufferPlan} {index : Nat} {buffers : List ExpandedBuffer}
    (source : body.wf = true)
    (valid : ∀ plan ∈ plans, plan.wire.offset + plan.wire.length ≤ body.len ∧
      EncodingWire body plan.wire plan.encoding)
    (success : Internal.expandBuffers limits body index plans = .ok buffers) :
    Internal.expandAllWith (zstdEntry limits) body index (plans.map (·.toEntry)) =
      .ok (buffers.map (·.toEntry)) :=
Proofs.Formats.Arrow.BodyCompression.CodecEntry.Body.zstd_expandBuffers_toEntry source valid success

/-- Each successful expansion under `zstdEntry` of the plans is produced by
the existing ZSTD expander. -/
theorem zstd_expandBuffers_ofEntry {limits : BodyCompression.Limits} {body : KBytes}
    {plans : List BufferPlan} {index : Nat} {out : List EntryExpanded}
    (source : body.wf = true)
    (valid : ∀ plan ∈ plans, plan.wire.offset + plan.wire.length ≤ body.len ∧
      EncodingWire body plan.wire plan.encoding)
    (success : Internal.expandAllWith (zstdEntry limits) body index (plans.map (·.toEntry)) =
      .ok out) :
    ∃ buffers, Internal.expandBuffers limits body index plans = .ok buffers ∧
      buffers.map (·.toEntry) = out :=
Proofs.Formats.Arrow.BodyCompression.CodecEntry.Body.zstd_expandBuffers_ofEntry source valid success

end Silmaril.Formats.Arrow.BodyCompression

