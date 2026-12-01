module

public import Silmaril.Servers.Redis.WireHistory.SortedScores.Defs
import Silmaril.Servers.Redis.SortedSetArgv.Scores.Thms
import Silmaril.Servers.Redis.WireHistory.Thms
import Silmaril.Servers.Redis.WireHistory.Lcs.Thms
import Silmaril.Servers.Redis.Wire.Thms

public section

namespace Silmaril.Proofs.Servers.Redis.WireHistory.SortedScores

open Silmaril.Servers.Redis
open Silmaril.Servers.Redis.WireHistory.SortedScores
open Silmaril.Servers.Redis.SortedSetArgv.Scores (Name)

private theorem base_rejects {word : Bytes} {name : Name} (token : foldName word = name.token)
    (args : List Bytes) (request : Request) :
    WireHistory.Lcs.decode (word :: args) ≠ .ok request := by
  cases name <;>
    simp [WireHistory.Lcs.decode, LcsArgv.decode, WireHistory.HyperLogLog.decode, HllArgv.decode,
      WireHistory.PackedBitfields.decode, PackedBitfieldArgv.decode, WireHistory.Arrays.decode, ArrayArgv.decode,
      WireHistory.Streams.decode, StreamArgv.decode, WireHistory.SortedSets.decode, SortedSetArgv.decode,
      WireHistory.Bitmaps.Extended.decode, BitmapArgv.Extended.decode,
      WireHistory.Bitmaps.decode, BitmapArgv.decode, WireHistory.Keyspace.decode, KeyspaceArgv.decode,
      WireHistory.Foundation.decode, FoundationArgv.decode, WireHistory.Strings.decode, StringArgv.decode,
      WireHistory.decode, WireHistory.routeWith, token, Except.map, Except.mapError,
      show Name.zscore.token ≠ LcsArgv.token from by decide,
      show Name.zmscore.token ≠ LcsArgv.token from by decide,
      show Name.zscore.token ≠ HllArgv.token from by decide,
      show Name.zmscore.token ≠ HllArgv.token from by decide,
      show ∀ n : Name, PackedBitfieldArgv.name? n.token = none from fun n => by cases n <;> rfl,
      show ∀ n : Name, ArrayArgv.name? n.token = none from fun n => by cases n <;> rfl,
      show ∀ n : Name, StreamArgv.name? n.token = none from fun n => by cases n <;> rfl,
      show ∀ n : Name, SortedSetArgv.name? n.token = none from fun n => by cases n <;> rfl,
      show ∀ n : Name, BitmapArgv.Extended.name? n.token = none from fun n => by cases n <;> rfl,
      show ∀ n : Name, BitmapArgv.name? n.token = none from fun n => by cases n <;> rfl,
      show ∀ n : Name, KeyspaceArgv.name? n.token = none from fun n => by cases n <;> rfl,
      show ∀ n : Name, FoundationArgv.select n.token args = none from fun n => by cases n <;> rfl,
      show ∀ n : Name, StringArgv.Internal.name? n.token = none from fun n => by cases n <;> rfl,
      show ∀ n : Name, WireHistory.dispatch? n.token = none from fun n => by cases n <;> rfl]

theorem inherited_unselected {argv : List Bytes} {request : Request}
    (h : WireHistory.Lcs.Parses argv request) : SortedSetArgv.Scores.decode argv = none := by
  cases argv with
  | nil => rfl
  | cons word args =>
    cases selected : SortedSetArgv.Scores.name? (foldName word) with
    | none => simp [SortedSetArgv.Scores.decode, selected]
    | some name =>
      exact (base_rejects ((SortedSetArgv.Scores.name_iff ..).mp selected) args request
        ((WireHistory.Lcs.decode_iff ..).mpr h)).elim

theorem decode_iff (argv : List Bytes) (request : Request) :
    decode argv = .ok request ↔ Parses argv request := by
  rw [decode, WireHistory.routeWith_iff]
  constructor
  · rintro (⟨_, command, inherited, rfl⟩ | ⟨command, selected, rfl⟩)
    · exact .inherited ((WireHistory.Lcs.decode_iff ..).mp inherited)
    · exact .score ((SortedSetArgv.Scores.decode_iff ..).mp selected)
  · rintro (⟨parsed⟩ | ⟨parsed⟩)
    · exact .inl ⟨inherited_unselected parsed, _, (WireHistory.Lcs.decode_iff ..).mpr parsed, rfl⟩
    · exact .inr ⟨_, (SortedSetArgv.Scores.decode_iff ..).mpr parsed, rfl⟩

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

theorem sortedSet_step_iff (config : Data.Lcs.Config) (sparseMaxBytes : Nat)
    (store next : Data.Store) (command : Data.SortedSets.Command) (result : Response) :
    observedStep config sparseMaxBytes store (ofSortedSet command) result next ↔
      ∃ typed, Data.SortedSets.atomic store command typed next ∧ response typed = result := by
  constructor
  · rintro ⟨_, ⟨_, ⟨typed, step, rfl⟩, rfl⟩, rfl⟩
    exact ⟨typed, step, rfl⟩
  · rintro ⟨typed, step, rfl⟩
    exact ⟨_, ⟨_, ⟨typed, step, rfl⟩, rfl⟩, rfl⟩

end Silmaril.Proofs.Servers.Redis.WireHistory.SortedScores
