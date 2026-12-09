module

public import Silmaril.Formats.Arrow.BodyCompression.CodecEntry.Defs
import Silmaril.Formats.Arrow.BodyCompression.Thms
import Silmaril.Formats.Compression.Lz4Frame.Thms
import Silmaril.Formats.Compression.Zstd.CheckedFrame.Huffman.Thms
import Silmaril.Prelude.Bytes.Thms
import Init.Omega

public section

namespace Silmaril.Proofs.Formats.Arrow.BodyCompression.CodecEntry

open Silmaril Silmaril.Formats.Arrow Silmaril.Formats.Arrow.BodyCompression

theorem lz4Entry_sound (limits : Lz4Frame.Limits) : (lz4Entry limits).Sound := by
  intro input size output decoded
  simp only [lz4Entry] at decoded ⊢
  cases h : Silmaril.Formats.Compression.Lz4Frame.decode
      ⟨input.length, limits.bufferBytes, size, limits.bufferBytes⟩ input with
  | error e => simp [h, Except.mapError] at decoded
  | ok out =>
    simp only [h, Except.mapError, Except.ok.injEq] at decoded
    subst decoded
    exact Silmaril.Formats.Compression.Lz4Frame.decode_eq_ok_iff.mp h

theorem zstdEntry_sound (limits : BodyCompression.Limits) : (zstdEntry limits).Sound := by
  intro input size output decoded
  simp only [zstdEntry] at decoded ⊢
  cases h : Silmaril.Formats.Compression.Zstd.CheckedFrame.Huffman.decode
      (zstdLimits limits input.length size) input with
  | error e => simp [h, Except.mapError] at decoded
  | ok out =>
    simp only [h, Except.mapError, Except.ok.injEq] at decoded
    subst decoded
    obtain ⟨header, frame, _, _, window⟩ :=
      Silmaril.Formats.Compression.Zstd.CheckedFrame.Huffman.decode_sound h
    exact ⟨header, frame, window⟩

theorem payload_list {body : KBytes} {wire : Buffer} (source : body.wf = true)
    (inside : wire.offset + wire.length ≤ body.len) (long : 8 ≤ wire.length) :
    (payload body wire).toList = (body.toList.drop (wire.offset + 8)).take (wire.length - 8) := by
  simp only [payload, payloadSpan]
  exact KBytes.toList_slice _ _ _ source (by omega)

theorem input_length {body : KBytes} {wire : Buffer} (source : body.wf = true)
    (inside : wire.offset + wire.length ≤ body.len) (long : 8 ≤ wire.length) :
    ((body.toList.drop (wire.offset + 8)).take (wire.length - 8)).length = wire.length - 8 := by
  rw [List.length_take, List.length_drop, KBytes.length_toList _ source]
  omega

/-- The checked expansion under a sound entry yields the entry relation. -/
theorem expandWith_sound {entry : CodecEntry} (sound : entry.Sound) {body : KBytes}
    {wire : Buffer} {mode : LengthPrefix} {bytes : KBytes} (source : body.wf = true)
    (inside : wire.offset + wire.length ≤ body.len) (wired : mode.Wire body wire)
    (expanded : expandWith entry body wire mode = .ok bytes) :
    EntryBufferWire entry body wire mode bytes := by
  cases mode with
  | empty =>
    simp only [expandWith, Except.ok.injEq] at expanded
    subst expanded
    exact ⟨wired, rfl, rfl, rfl⟩
  | literal =>
    simp only [expandWith, Except.ok.injEq] at expanded
    subst expanded
    have long := wired.1
    refine ⟨wired, KBytes.wf_slice _ _ _ source (by simp [payloadSpan]; omega), ?_,
      payload_list source inside long⟩
    simp only [payload, payloadSpan, LengthPrefix.expandedLength, KBytes.len_slice]
  | compressed size =>
    have long := wired.1
    simp only [expandWith, bind, Except.bind] at expanded
    cases h : entry.decode (payload body wire).toList size with
    | error e => simp [h] at expanded
    | ok out =>
      simp only [h] at expanded
      split at expanded
      · rename_i sized
        simp only [Except.ok.injEq] at expanded
        subst expanded
        have packed := Internal.pack_sound out
        refine ⟨wired, packed.1, ?_, ?_⟩
        · rw [← KBytes.length_toList _ packed.1, packed.2, sized]; rfl
        · show entry.Wire _ size (Internal.pack out).toList
          rw [packed.2, ← payload_list source inside long]
          exact sound _ _ _ h
      · cases expanded

/-- The LZ4_FRAME buffer relation is the entry relation of `lz4Entry`. -/
theorem lz4_bufferWire_iff {limits : Lz4Frame.Limits} {body : KBytes} {wire : Buffer}
    {mode : LengthPrefix} {bytes : KBytes} (source : body.wf = true)
    (inside : wire.offset + wire.length ≤ body.len) :
    Lz4Frame.BufferWire limits body ⟨⟨wire, mode⟩, bytes⟩ ↔
      EntryBufferWire (lz4Entry limits) body wire mode bytes := by
  have lengths : Lz4Frame.Plan.expandedLength ⟨wire, mode⟩ = mode.expandedLength wire := by
    cases mode <;> rfl
  simp only [Lz4Frame.BufferWire, EntryBufferWire, lengths]
  cases mode with
  | empty => exact Iff.rfl
  | literal => exact Iff.rfl
  | compressed size =>
    simp only [lz4Entry, Lz4Frame.frameBounds, payloadSpan]
    constructor
    · rintro ⟨wired, wf, len, frame⟩
      refine ⟨wired, wf, len, ?_⟩
      rw [input_length source inside wired.1]; exact frame
    · rintro ⟨wired, wf, len, frame⟩
      refine ⟨wired, wf, len, ?_⟩
      rw [input_length source inside wired.1] at frame; exact frame

/-- The ZSTD buffer relation is the entry relation of `zstdEntry`. -/
theorem zstd_bufferWire_iff {limits : BodyCompression.Limits} {body : KBytes} {wire : Buffer}
    {mode : LengthPrefix} {bytes : KBytes} (source : body.wf = true)
    (inside : wire.offset + wire.length ≤ body.len) :
    BufferWire limits body ⟨⟨wire, mode.zstdEncoding⟩, bytes⟩ ↔
      EntryBufferWire (zstdEntry limits) body wire mode bytes := by
  have lengths :
      BufferPlan.expandedLength ⟨wire, mode.zstdEncoding⟩ = mode.expandedLength wire := by
    cases mode <;> rfl
  simp only [BufferWire, EntryBufferWire, lengths]
  cases mode with
  | empty => exact Iff.rfl
  | literal => exact Iff.rfl
  | compressed size =>
    simp only [LengthPrefix.zstdEncoding, EncodingWire, zstdEntry]
    constructor
    · rintro ⟨wired, wf, len, frame⟩
      refine ⟨wired, wf, len, ?_⟩
      rw [input_length source inside wired.1]; exact frame
    · rintro ⟨wired, wf, len, frame⟩
      refine ⟨wired, wf, len, ?_⟩
      rw [input_length source inside wired.1] at frame; exact frame

theorem payload_toList_length {body : KBytes} {wire : Buffer} (source : body.wf = true)
    (inside : wire.offset + wire.length ≤ body.len) (long : 8 ≤ wire.length) :
    (payload body wire).toList.length = (payload body wire).len := by
  have span : (payloadSpan wire).offset + (payloadSpan wire).length ≤ body.len := by
    simp only [payloadSpan]; omega
  exact KBytes.length_toList _ (KBytes.wf_slice _ _ _ source span)

/-- The existing ZSTD buffer expander succeeds exactly when the checked
expansion under `zstdEntry` does, with the same bytes. -/
theorem zstd_expand_iff {limits : BodyCompression.Limits} {body : KBytes} {wire : Buffer}
    {mode : LengthPrefix} {bytes : KBytes} (source : body.wf = true)
    (inside : wire.offset + wire.length ≤ body.len) (long : 8 ≤ wire.length) :
    Internal.expandBuffer limits body ⟨wire, mode.zstdEncoding⟩ =
        .ok ⟨⟨wire, mode.zstdEncoding⟩, bytes⟩ ↔
      expandWith (zstdEntry limits) body wire mode = .ok bytes := by
  have lens := payload_toList_length (wire := wire) source inside long
  cases mode with
  | empty => simp [Internal.expandBuffer, expandWith, LengthPrefix.zstdEncoding]
  | literal => simp [Internal.expandBuffer, expandWith, LengthPrefix.zstdEncoding]
  | compressed size =>
    simp only [Internal.expandBuffer, expandWith, LengthPrefix.zstdEncoding, zstdEntry, lens]
    cases h : Silmaril.Formats.Compression.Zstd.CheckedFrame.Huffman.decode
        (zstdLimits limits (payload body wire).len size) (payload body wire).toList with
    | error e => simp [Except.mapError, bind, Except.bind]
    | ok out =>
      simp only [Except.mapError, bind, Except.bind]
      split <;> simp

/-- The existing LZ4_FRAME buffer expander succeeds exactly when the checked
expansion under `lz4Entry` does, with the same bytes. The announced-size check
of `expandWith` is implied by the frame's `outputLength` obligation. -/
theorem lz4_expand_iff {limits : Lz4Frame.Limits} {body : KBytes} {wire : Buffer}
    {mode : LengthPrefix} {bytes : KBytes} (source : body.wf = true)
    (inside : wire.offset + wire.length ≤ body.len) (long : 8 ≤ wire.length) :
    Lz4Frame.Internal.expandBuffer limits body ⟨wire, mode⟩ = .ok ⟨⟨wire, mode⟩, bytes⟩ ↔
      expandWith (lz4Entry limits) body wire mode = .ok bytes := by
  have lens := payload_toList_length (wire := wire) source inside long
  have bounds (size : Nat) : Lz4Frame.frameBounds limits wire size =
      ⟨(payload body wire).toList.length, limits.bufferBytes, size, limits.bufferBytes⟩ := by
    rw [lens]; simp [Lz4Frame.frameBounds, payload, payloadSpan, KBytes.len_slice]
  cases mode with
  | empty => simp [Lz4Frame.Internal.expandBuffer, expandWith]
  | literal => simp [Lz4Frame.Internal.expandBuffer, expandWith]
  | compressed size =>
    simp only [Lz4Frame.Internal.expandBuffer, expandWith, lz4Entry, bounds]
    cases h : Silmaril.Formats.Compression.Lz4Frame.decode
        ⟨(payload body wire).toList.length, limits.bufferBytes, size, limits.bufferBytes⟩
        (payload body wire).toList with
    | error e => simp [Except.mapError, bind, Except.bind]
    | ok out =>
      have sized := (Silmaril.Formats.Compression.Lz4Frame.decode_sound h).outputLength
      simp only [Except.mapError, bind, Except.bind, pure, Except.pure]
      simp [sized]

theorem lookup_lz4 (lz4 : Lz4Frame.Limits) (zstd : BodyCompression.Limits) :
    (standardCodecs lz4 zstd).lookup 0 = some (lz4Entry lz4) := rfl

theorem lookup_zstd (lz4 : Lz4Frame.Limits) (zstd : BodyCompression.Limits) :
    (standardCodecs lz4 zstd).lookup 1 = some (zstdEntry zstd) := rfl

theorem lookup_unsupported (lz4 : Lz4Frame.Limits) (zstd : BodyCompression.Limits) {codec : Nat}
    (other : 2 ≤ codec) : (standardCodecs lz4 zstd).lookup codec = none := by
  simp only [standardCodecs, CodecCollection.lookup, List.find?, lz4Entry, zstdEntry]
  have h0 : (0 == codec) = false := by simp; omega
  have h1 : (1 == codec) = false := by simp; omega
  simp [h0, h1]

end Silmaril.Proofs.Formats.Arrow.BodyCompression.CodecEntry
