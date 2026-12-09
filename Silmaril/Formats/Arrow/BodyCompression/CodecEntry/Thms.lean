module

public import Silmaril.Formats.Arrow.BodyCompression.CodecEntry.Defs
import Silmaril.Proofs.Formats.Arrow.BodyCompression.CodecEntry

/-! # Named codec entries: soundness and specialization

* `lz4Entry_sound`, `zstdEntry_sound`: each existing decoder entry is sound.
* `expandWith_sound`: checked expansion under any sound entry realizes the
  entry's buffer relation, with the shared length-word and framing checks.
* `lz4_bufferWire_iff`, `zstd_bufferWire_iff`: the existing per-codec buffer
  relations are exactly the entry relations of the concrete entries.
* `lz4_expand_iff`, `zstd_expand_iff`: the existing per-codec expanders
  agree with `expandWith` on the concrete entries. Neither needs ZSTD reader
  completeness.
* `lookup_lz4`, `lookup_zstd`, `lookup_unsupported`: `standardCodecs`
  answers ids 0 and 1, and no other id. -/

public section

namespace Silmaril.Formats.Arrow.BodyCompression

open Silmaril Silmaril.Formats.Arrow

theorem lz4Entry_sound (limits : Lz4Frame.Limits) : (lz4Entry limits).Sound :=
  Proofs.Formats.Arrow.BodyCompression.CodecEntry.lz4Entry_sound limits

theorem zstdEntry_sound (limits : Limits) : (zstdEntry limits).Sound :=
  Proofs.Formats.Arrow.BodyCompression.CodecEntry.zstdEntry_sound limits

theorem expandWith_sound {entry : CodecEntry} (sound : entry.Sound) {body : KBytes}
    {wire : Buffer} {mode : LengthPrefix} {bytes : KBytes} (source : body.wf = true)
    (inside : wire.offset + wire.length ≤ body.len) (wired : mode.Wire body wire)
    (expanded : expandWith entry body wire mode = .ok bytes) :
    EntryBufferWire entry body wire mode bytes :=
  Proofs.Formats.Arrow.BodyCompression.CodecEntry.expandWith_sound sound source inside wired
    expanded

theorem lz4_bufferWire_iff {limits : Lz4Frame.Limits} {body : KBytes} {wire : Buffer}
    {mode : LengthPrefix} {bytes : KBytes} (source : body.wf = true)
    (inside : wire.offset + wire.length ≤ body.len) :
    Lz4Frame.BufferWire limits body ⟨⟨wire, mode⟩, bytes⟩ ↔
      EntryBufferWire (lz4Entry limits) body wire mode bytes :=
  Proofs.Formats.Arrow.BodyCompression.CodecEntry.lz4_bufferWire_iff source inside

theorem zstd_bufferWire_iff {limits : Limits} {body : KBytes} {wire : Buffer}
    {mode : LengthPrefix} {bytes : KBytes} (source : body.wf = true)
    (inside : wire.offset + wire.length ≤ body.len) :
    BufferWire limits body ⟨⟨wire, mode.zstdEncoding⟩, bytes⟩ ↔
      EntryBufferWire (zstdEntry limits) body wire mode bytes :=
  Proofs.Formats.Arrow.BodyCompression.CodecEntry.zstd_bufferWire_iff source inside

theorem lz4_expand_iff {limits : Lz4Frame.Limits} {body : KBytes} {wire : Buffer}
    {mode : LengthPrefix} {bytes : KBytes} (source : body.wf = true)
    (inside : wire.offset + wire.length ≤ body.len) (long : 8 ≤ wire.length) :
    Lz4Frame.Internal.expandBuffer limits body ⟨wire, mode⟩ = .ok ⟨⟨wire, mode⟩, bytes⟩ ↔
      expandWith (lz4Entry limits) body wire mode = .ok bytes :=
  Proofs.Formats.Arrow.BodyCompression.CodecEntry.lz4_expand_iff source inside long

theorem zstd_expand_iff {limits : Limits} {body : KBytes} {wire : Buffer}
    {mode : LengthPrefix} {bytes : KBytes} (source : body.wf = true)
    (inside : wire.offset + wire.length ≤ body.len) (long : 8 ≤ wire.length) :
    Internal.expandBuffer limits body ⟨wire, mode.zstdEncoding⟩ =
        .ok ⟨⟨wire, mode.zstdEncoding⟩, bytes⟩ ↔
      expandWith (zstdEntry limits) body wire mode = .ok bytes :=
  Proofs.Formats.Arrow.BodyCompression.CodecEntry.zstd_expand_iff source inside long

theorem lookup_lz4 (lz4 : Lz4Frame.Limits) (zstd : Limits) :
    (standardCodecs lz4 zstd).lookup 0 = some (lz4Entry lz4) := rfl

theorem lookup_zstd (lz4 : Lz4Frame.Limits) (zstd : Limits) :
    (standardCodecs lz4 zstd).lookup 1 = some (zstdEntry zstd) := rfl

theorem lookup_unsupported (lz4 : Lz4Frame.Limits) (zstd : Limits) {codec : Nat}
    (other : 2 ≤ codec) : (standardCodecs lz4 zstd).lookup codec = none :=
  Proofs.Formats.Arrow.BodyCompression.CodecEntry.lookup_unsupported lz4 zstd other

end Silmaril.Formats.Arrow.BodyCompression
