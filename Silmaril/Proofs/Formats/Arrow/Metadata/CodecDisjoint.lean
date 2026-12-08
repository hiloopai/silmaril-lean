module

public import Silmaril.Formats.Arrow.Metadata.Defs
import all Silmaril.Formats.Arrow.Metadata.Defs

public section

/-! One record-batch message has one body codec: the uncompressed reader
requires the `compression` slot (RecordBatch field 3) to be absent, and the
BUFFER/LZ4_FRAME and BUFFER/ZSTD readers require it present with codec 0 and
codec 1 respectively. All three read the same physical slot. -/

namespace Silmaril.Proofs.Formats.Arrow.Metadata.CodecDisjoint

open Silmaril Silmaril.Formats.Arrow

theorem bindOk {ε α β : Type} {x : Except ε α} {next : α → Except ε β} {b : β} :
    (x >>= next) = .ok b ↔ ∃ a, x = .ok a ∧ next a = .ok b := by
  cases x <;> simp [bind, Except.bind]

private theorem noTable_ok {bytes : KBytes} {value : Table} {index : Nat} {reason : Unsupported}
    {u : Unit}
    (ok : noTable bytes value index reason = .ok u) : reference bytes value index = .ok none := by
  unfold noTable at ok
  cases h : reference bytes value index with
  | error e => simp [h, bind, Except.bind] at ok
  | ok slot =>
    cases slot with
    | none => rfl
    | some pos =>
      cases t : table bytes pos <;>
        simp [h, t, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at ok

private theorem batch_none {limits : Limits} {bytes : KBytes} {value : Table} {result : RecordBatch}
    (ok : batch limits bytes value none = .ok result) : reference bytes value 3 = .ok none := by
  unfold batch at ok
  simp only [bindOk] at ok
  obtain ⟨vectors, _, rest⟩ := ok
  split at rest
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at rest
  · simp only [bindOk] at rest
    obtain ⟨u, compression, _⟩ := rest
    exact noTable_ok compression

private theorem readMessage_record {limits : Limits} {bytes : KBytes} {metadata : RecordBatch}
    {bodyLength : Nat} (ok : readMessage limits bytes = .ok ⟨.recordBatch metadata, bodyLength⟩) :
    ∃ parts, messageParts limits bytes = .ok parts ∧ reference bytes parts.2.1 3 = .ok none := by
  unfold readMessage at ok
  simp only [bindOk] at ok
  obtain ⟨⟨tag, payload, length⟩, parts, rest⟩ := ok
  refine ⟨_, parts, ?_⟩
  split at rest
  · cases h : schema limits bytes payload <;>
      simp [h, Functor.map, Except.map, bind, Except.bind, pure, Except.pure] at rest
  · cases h : batch limits bytes payload with
    | error e => simp [h, Functor.map, Except.map, bind, Except.bind] at rest
    | ok rb => exact batch_none h
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at rest

private theorem checkCompression_ok {codec : Nat} {bytes : KBytes} {value : Table} {u : Unit}
    (ok : BodyCompression.checkCompression codec bytes value = .ok u) :
    ∃ pos compression, reference bytes value 3 = .ok (some pos) ∧
      table bytes pos = .ok compression ∧ scalar bytes compression 0 1 = .ok codec := by
  unfold BodyCompression.checkCompression at ok
  simp only [bindOk] at ok
  obtain ⟨slot, hSlot, rest⟩ := ok
  cases slot with
  | none => simp [throw, throwThe, MonadExceptOf.throw] at rest
  | some compression =>
    simp only [bindOk] at rest
    obtain ⟨found, hFound, rest⟩ := rest
    have same : found = codec := by
      by_cases h : found ≠ codec
      · simp [h, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at rest
      · simpa using h
    subst same
    cases hb : bodyCompression bytes value with
    | error e => simp [hb, Except.mapError] at hSlot
    | ok o =>
      simp only [hb, Except.mapError, Except.ok.injEq] at hSlot
      subst hSlot
      unfold bodyCompression at hb
      simp only [bindOk] at hb
      obtain ⟨tableOpt, hTable, rest'⟩ := hb
      cases hr : reference bytes value 3 with
      | error e => simp [hr] at hTable
      | ok r =>
        cases r with
        | none =>
          simp [hr] at hTable
          subst hTable
          simp [pure, Except.pure] at rest'
        | some pos =>
          simp [hr] at hTable
          subst hTable
          obtain ⟨a, ha, hm⟩ := rest'
          cases ht : table bytes pos with
          | error e => simp [Option.mapM, ht, Functor.map, Except.map] at ha
          | ok t =>
          simp [Option.mapM, ht, Functor.map, Except.map] at ha
          subst ha
          have : t = compression := by
            simp only [bindOk] at hm
            obtain ⟨_, _, r2⟩ := hm
            simpa [pure, Except.pure] using r2
          subst this
          cases hs : scalar bytes t 0 1 with
          | error e => simp [hs, Except.mapError] at hFound
          | ok v =>
            simp only [hs, Except.mapError, Except.ok.injEq] at hFound
            subst hFound
            exact ⟨pos, t, rfl, ht, hs⟩

private theorem readMetadataFor_ok {codec : Nat} {limits : Limits} {fields : List Field}
    {bytes : KBytes} {metadata : BodyCompression.Metadata}
    (ok : BodyCompression.readMetadataFor codec limits fields bytes = .ok metadata) :
    ∃ parts, messageParts limits bytes = .ok parts ∧ ∃ pos compression,
      reference bytes parts.2.1 3 = .ok (some pos) ∧ table bytes pos = .ok compression ∧
      scalar bytes compression 0 1 = .ok codec := by
  unfold BodyCompression.readMetadataFor at ok
  simp only [bindOk] at ok
  obtain ⟨⟨tag, payload, n⟩, hParts, ok⟩ := ok
  have parts : messageParts limits bytes = .ok (tag, payload, n) := by
    have h : BodyCompression.compressedMessageParts limits bytes = .ok (tag, payload, n) := by
      cases h : BodyCompression.compressedMessageParts limits bytes with
      | error e => rw [h] at hParts; exact absurd hParts (by simp [Except.mapError])
      | ok r => rw [h] at hParts; simpa [Except.mapError] using hParts
    unfold BodyCompression.compressedMessageParts at h
    by_cases large : bytes.len > limits.metadataBytes
    · rw [ite_eq_left large] at h
      exact absurd h (by simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind])
    · rw [ite_eq_right large] at h
      simpa [pure, Except.pure, bind, Except.bind] using h
  refine ⟨_, parts, ?_⟩
  by_cases h1 : tag ≠ 3
  · simp [h1, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at ok
  simp only [h1, ite_false, bindOk] at ok
  obtain ⟨vectors, _, ok⟩ := ok
  split at ok
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at ok
  split at ok
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at ok
  simp only [bindOk] at ok
  obtain ⟨u, check, -⟩ := ok
  exact checkCompression_ok check

private theorem compressed_codec {limits : Limits} {fields fields' : List Field} {bytes : KBytes}
    {codec codec' : Nat} {metadata metadata' : BodyCompression.Metadata}
    (ok : BodyCompression.readMetadataFor codec limits fields bytes = .ok metadata)
    (ok' : BodyCompression.readMetadataFor codec' limits fields' bytes = .ok metadata') :
    codec = codec' := by
  obtain ⟨parts, hParts, pos, compression, hRef, hTable, hScalar⟩ := readMetadataFor_ok ok
  obtain ⟨parts', hParts', pos', compression', hRef', hTable', hScalar'⟩ := readMetadataFor_ok ok'
  rw [hParts] at hParts'
  cases hParts'
  rw [hRef] at hRef'
  cases hRef'
  rw [hTable] at hTable'
  cases hTable'
  rw [hScalar] at hScalar'
  exact Except.ok.inj hScalar'

private theorem plain_not_compressed {limits : Limits} {fields : List Field} {bytes : KBytes}
    {codec : Nat} {metadata : BodyCompression.Metadata} {batch : RecordBatch} {bodyLength : Nat}
    (plain : readMessage limits bytes = .ok ⟨.recordBatch batch, bodyLength⟩)
    (compressed : BodyCompression.readMetadataFor codec limits fields bytes = .ok metadata) :
    False := by
  obtain ⟨parts, hParts, hNone⟩ := readMessage_record plain
  obtain ⟨parts', hParts', pos, _, hSome, _⟩ := readMetadataFor_ok compressed
  rw [hParts] at hParts'
  cases hParts'
  rw [hNone] at hSome
  cases hSome

/-- An uncompressed record batch is not a BUFFER/LZ4_FRAME record. -/
theorem plain_not_lz4 {limits : Limits} {fields : List Field} {bytes : KBytes}
    {metadata : BodyCompression.Metadata} {batch : RecordBatch} {bodyLength : Nat}
    (plain : readMessage limits bytes = .ok ⟨.recordBatch batch, bodyLength⟩)
    (lz4 : BodyCompression.readLz4Metadata limits fields bytes = .ok metadata) : False :=
  plain_not_compressed plain lz4

/-- An uncompressed record batch is not a BUFFER/ZSTD record. -/
theorem plain_not_zstd {limits : Limits} {fields : List Field} {bytes : KBytes}
    {metadata : BodyCompression.Metadata} {batch : RecordBatch} {bodyLength : Nat}
    (plain : readMessage limits bytes = .ok ⟨.recordBatch batch, bodyLength⟩)
    (zstd : BodyCompression.readMetadata limits fields bytes = .ok metadata) : False :=
  plain_not_compressed plain zstd

/-- A BUFFER/LZ4_FRAME record is not a BUFFER/ZSTD record: both read the same
`BodyCompression.codec` field, as 0 and 1. -/
theorem lz4_not_zstd {limits : Limits} {fields fields' : List Field} {bytes : KBytes}
    {metadata metadata' : BodyCompression.Metadata}
    (lz4 : BodyCompression.readLz4Metadata limits fields bytes = .ok metadata)
    (zstd : BodyCompression.readMetadata limits fields' bytes = .ok metadata') : False := by
  have := compressed_codec lz4 zstd
  cases this

/-! ## The codec id of a record -/

private theorem compressed_of_parts {limits : Limits} {bytes : KBytes} {parts : Nat × Table × Nat}
    (ok : messageParts limits bytes = .ok parts) :
    BodyCompression.compressedMessageParts limits bytes = .ok parts := by
  unfold BodyCompression.compressedMessageParts
  by_cases large : bytes.len > limits.metadataBytes
  · exfalso
    unfold messageParts at ok
    cases wf : bytes.wf <;>
      simp [wf, large, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at ok
  · simpa [large, bind, Except.bind] using ok

private theorem checkCompression_parts {codec : Nat} {bytes : KBytes} {value : Table} {u : Unit}
    (ok : BodyCompression.checkCompression codec bytes value = .ok u) :
    ∃ compression, bodyCompression bytes value = .ok (some compression) ∧
      scalar bytes compression 0 1 = .ok codec ∧ scalar bytes compression 1 1 = .ok 0 := by
  unfold BodyCompression.checkCompression at ok
  cases hb : bodyCompression bytes value with
  | error e => simp [hb, Except.mapError, bind, Except.bind] at ok
  | ok slot =>
    cases slot with
    | none =>
      simp [hb, Except.mapError, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at ok
    | some compression =>
      refine ⟨compression, rfl, ?_⟩
      simp only [hb, Except.mapError, bind, Except.bind] at ok
      cases h0 : scalar bytes compression 0 1 with
      | error e => simp [h0] at ok
      | ok found =>
        simp only [h0] at ok
        by_cases differ : found ≠ codec
        · simp [differ, throw, throwThe, MonadExceptOf.throw] at ok
        · simp only [differ, ite_false] at ok
          refine ⟨by simpa using differ, ?_⟩
          cases h1 : scalar bytes compression 1 1 with
          | error e => simp [h1] at ok
          | ok method =>
            simp only [h1] at ok
            by_cases nonzero : method ≠ 0
            · simp [nonzero, throw, throwThe, MonadExceptOf.throw] at ok
            · simpa using nonzero

theorem readMetadataWith_lz4 :
    BodyCompression.readMetadataWith 0 = BodyCompression.readLz4Metadata := by
  funext limits fields bytes
  unfold BodyCompression.readMetadataWith BodyCompression.readLz4Metadata
  rfl

theorem readMetadataWith_zstd :
    BodyCompression.readMetadataWith 1 = BodyCompression.readMetadata := by
  funext limits fields bytes
  unfold BodyCompression.readMetadataWith BodyCompression.readMetadata
  rfl

/-- A record read under codec `codec` names exactly that codec. -/
theorem readBodyCodec_of_metadata {codec : Nat} {limits : Limits} {fields : List Field}
    {bytes : KBytes} {metadata : BodyCompression.Metadata}
    (ok : BodyCompression.readMetadataWith codec limits fields bytes = .ok metadata) :
    BodyCompression.readBodyCodec limits bytes = .ok (some codec) := by
  unfold BodyCompression.readMetadataWith BodyCompression.readMetadataFor at ok
  simp only [bindOk] at ok
  obtain ⟨⟨tag, payload, n⟩, hParts, ok⟩ := ok
  have parts : BodyCompression.compressedMessageParts limits bytes = .ok (tag, payload, n) := by
    cases h : BodyCompression.compressedMessageParts limits bytes with
    | error e => rw [h] at hParts; exact absurd hParts (by simp [Except.mapError])
    | ok r => rw [h] at hParts; simpa [Except.mapError] using hParts
  by_cases h1 : tag ≠ 3
  · simp [h1, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at ok
  simp only [h1, ite_false, bindOk] at ok
  obtain ⟨vectors, _, ok⟩ := ok
  split at ok
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at ok
  split at ok
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at ok
  simp only [bindOk] at ok
  obtain ⟨u, check, -⟩ := ok
  obtain ⟨compression, hb, h0, h1'⟩ := checkCompression_parts check
  have tag3 : tag = 3 := by simpa using h1
  subst tag3
  simp [BodyCompression.readBodyCodec, parts, hb, h0, h1', Except.mapError, bind, Except.bind,
    pure, Except.pure]

/-- An uncompressed record batch names no codec. -/
theorem readBodyCodec_of_plain {limits : Limits} {bytes : KBytes} {record : RecordBatch}
    {bodyLength : Nat} (ok : readMessage limits bytes = .ok ⟨.recordBatch record, bodyLength⟩) :
    BodyCompression.readBodyCodec limits bytes = .ok none := by
  unfold readMessage at ok
  simp only [bindOk] at ok
  obtain ⟨⟨tag, payload, length⟩, parts, rest⟩ := ok
  split at rest
  · cases h : schema limits bytes payload <;>
      simp [h, Functor.map, Except.map, bind, Except.bind, pure, Except.pure] at rest
  · rename_i tag3
    simp only at tag3
    cases h : batch limits bytes payload with
    | error e => simp [h, Functor.map, Except.map, bind, Except.bind] at rest
    | ok rb =>
      have none3 := batch_none h
      have hb : bodyCompression bytes payload = .ok none := by
        simp [bodyCompression, none3, Option.mapM, bind, Except.bind, pure, Except.pure]
      subst tag3
      simp [BodyCompression.readBodyCodec, compressed_of_parts parts, hb, Except.mapError, bind,
        Except.bind, pure, Except.pure]
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at rest

end Silmaril.Proofs.Formats.Arrow.Metadata.CodecDisjoint
