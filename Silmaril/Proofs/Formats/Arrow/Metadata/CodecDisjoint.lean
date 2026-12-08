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

end Silmaril.Proofs.Formats.Arrow.Metadata.CodecDisjoint
