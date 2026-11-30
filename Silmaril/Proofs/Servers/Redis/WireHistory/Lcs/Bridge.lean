module

public import Silmaril.Servers.Redis.WireHistory.Lcs.Defs
import Silmaril.Servers.Redis.WireHistory.HyperLogLog.Thms
import Silmaril.Servers.Redis.WireHistory.Thms
import Silmaril.Servers.Redis.LcsArgv.Thms
import Silmaril.Servers.Redis.Wire.Thms
import Mathlib.Data.List.Basic

public section

namespace Silmaril.Proofs.Servers.Redis.WireHistory.Lcs

open Silmaril.Servers.Redis
open Silmaril.Servers.Redis.WireHistory.Lcs

private theorem base_rejects {word : Bytes} (token : foldName word = LcsArgv.token)
    (args : List Bytes) (request : WireHistory.HyperLogLog.Request) :
    WireHistory.HyperLogLog.decode (word :: args) ≠ .ok request := by
  simp [WireHistory.HyperLogLog.decode, HllArgv.decode,
    show LcsArgv.token ≠ HllArgv.token from by decide,
    WireHistory.PackedBitfields.decode, PackedBitfieldArgv.decode,
    WireHistory.Arrays.decode, ArrayArgv.decode,
    WireHistory.Streams.decode, StreamArgv.decode,
    WireHistory.SortedSets.decode, SortedSetArgv.decode,
    WireHistory.Bitmaps.Extended.decode, WireHistory.Bitmaps.decode, BitmapArgv.Extended.decode,
    WireHistory.Keyspace.decode, WireHistory.Foundation.decode,
    WireHistory.Strings.decode, WireHistory.decode, WireHistory.routeWith,
    BitmapArgv.decode, KeyspaceArgv.decode, FoundationArgv.decode, StringArgv.decode,
    token, show PackedBitfieldArgv.name? LcsArgv.token = none from rfl,
    show ArrayArgv.name? LcsArgv.token = none from rfl,
    show StreamArgv.name? LcsArgv.token = none from rfl,
    show SortedSetArgv.name? LcsArgv.token = none from rfl,
    show BitmapArgv.Extended.name? LcsArgv.token = none from rfl,
    show BitmapArgv.name? LcsArgv.token = none from rfl,
    show KeyspaceArgv.name? LcsArgv.token = none from rfl,
    show FoundationArgv.select LcsArgv.token args = none from rfl,
    show StringArgv.Internal.name? LcsArgv.token = none from rfl,
    show WireHistory.dispatch? LcsArgv.token = none from rfl, Except.map, Except.mapError]

theorem inherited_unselected {argv : List Bytes} {request : WireHistory.HyperLogLog.Request}
    (h : WireHistory.HyperLogLog.Parses argv request) : LcsArgv.decode argv = none := by
  cases argv with
  | nil => rfl
  | cons word args =>
    by_cases token : foldName word = LcsArgv.token
    · exact (base_rejects token args request ((WireHistory.HyperLogLog.decode_iff ..).mpr h)).elim
    · simp [LcsArgv.decode, token]

theorem decode_iff (argv : List Bytes) (request : Request) :
    decode argv = .ok request ↔ Parses argv request := by
  rw [decode, WireHistory.routeWith_iff]
  constructor
  · rintro (⟨_, command, inherited, rfl⟩ | ⟨command, selected, rfl⟩)
    · exact .inherited ((WireHistory.HyperLogLog.decode_iff ..).mp inherited)
    · exact .lcs ((LcsArgv.decode_iff ..).mp selected)
  · rintro (⟨parsed⟩ | ⟨parsed⟩)
    · exact .inl ⟨inherited_unselected parsed, _, (WireHistory.HyperLogLog.decode_iff ..).mpr parsed, rfl⟩
    · exact .inr ⟨_, (LcsArgv.decode_iff ..).mpr parsed, rfl⟩

theorem decodeFrame_iff (config : Data.Lcs.Config) (bytes rest : Bytes) (result : Except Error Request) :
    decodeFrame config bytes = .ok (result, rest) ↔
      ∃ frame argv, Wire.FrameAt config.val.maxBulkLen frame argv ∧ bytes = frame ++ rest ∧ decode argv = result := by
  constructor
  · cases read : Wire.readFrameAt config.val.maxBulkLen bytes with
    | error reason => simp [WireHistory.decodeFrameWithAt, read]
    | ok pair =>
      obtain ⟨argv, suffix⟩ := pair
      intro decoded
      simp [WireHistory.decodeFrameWithAt, read] at decoded
      obtain ⟨parsed, rfl⟩ := decoded
      obtain ⟨frame, framed, joined⟩ := (Wire.readFrameAt_iff ..).mp read
      exact ⟨frame, argv, framed, joined, parsed⟩
  · rintro ⟨frame, argv, framed, joined, parsed⟩
    have read := (Wire.readFrameAt_iff config.val.maxBulkLen bytes argv rest).mpr ⟨frame, framed, joined⟩
    simp [WireHistory.decodeFrameWithAt, read, parsed]

private theorem matchReply_injective : Function.Injective matchReply := by
  rintro ⟨⟨a, b⟩, ⟨c, d⟩, m⟩ ⟨⟨a', b'⟩, ⟨c', d'⟩, m'⟩ same
  cases m <;> cases m' <;> simp_all [matchReply, rangeReply, Int.natCast_inj]

theorem reply_injective : Function.Injective reply := by
  intro a b same
  have spans := List.map_injective_iff.mpr matchReply_injective
  cases a <;> cases b <;> simp_all [reply, Int.natCast_inj, spans.eq_iff]

theorem response_injective : Function.Injective response := by
  intro a b same
  cases a <;> cases b <;> simp_all [response, Except.map, Except.mapError, reply_injective.eq_iff]

end Silmaril.Proofs.Servers.Redis.WireHistory.Lcs
