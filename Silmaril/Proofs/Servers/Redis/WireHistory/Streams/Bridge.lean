module

public import Silmaril.Servers.Redis.WireHistory.Streams.Defs
import Silmaril.Servers.Redis.WireHistory.SortedSets.Thms
import Silmaril.Servers.Redis.StreamArgv.Thms
import Silmaril.Servers.Redis.WireHistory.Bitmaps.Extended.Thms
import Silmaril.Servers.Redis.WireHistory.Thms
import Silmaril.Servers.Redis.Wire.Thms

public section

namespace Silmaril.Proofs.Servers.Redis.WireHistory.Streams

open Silmaril.Servers.Redis
open Silmaril.Servers.Redis.WireHistory.Streams

theorem decode_nontrim (word : Bytes) (args : List Bytes)
    (h : foldName word ≠ StreamArgv.Name.xtrim.token)
    (hadd : foldName word = StreamArgv.Name.xadd.token → StreamArgv.decodeAddTrim args = none)
    (hnomk : foldName word = StreamArgv.Name.xadd.token → StreamArgv.decodeAddNoMkstream args = none) :
    decode (word :: args) = WireHistory.routeWith WireHistory.SortedSets.decode
      StreamArgv.decodeBase Sum.inl (Sum.inr ∘ StreamArgv.Request.base) (word :: args) := by
  rw [decode, WireHistory.routeWith, StreamArgv.decode_nontrim word args h hadd hnomk]
  cases base : StreamArgv.decodeBase (word :: args) with
  | none => simp [WireHistory.routeWith, base]
  | some result => cases result <;> simp [WireHistory.routeWith, base, Except.map, Except.mapError]

theorem decode_plainXadd {word key token : Bytes} {args : List Bytes} {id : Data.Stream.ID}
    (name : foldName word = StreamArgv.Name.xadd.token) (parsed : StreamArgv.id? token = some id) :
    decode (word :: key :: token :: args) =
      ((StreamArgv.decodeBaseArgs .xadd (key :: token :: args)).map
        (Sum.inr ∘ StreamArgv.Request.base)).mapError Sum.inr := by
  rw [decode, WireHistory.routeWith, StreamArgv.decode_plainXadd name parsed]
  cases StreamArgv.decodeBaseArgs .xadd (key :: token :: args) <;> rfl

private theorem base_rejects {word : Bytes} {name : StreamArgv.Name}
    (token : foldName word = name.token) (args : List Bytes) (request : WireHistory.SortedSets.Request) :
    WireHistory.SortedSets.decode (word :: args) ≠ .ok request := by
  have sortedSet : SortedSetArgv.name? name.token = none := by cases name <;> rfl
  have extended : BitmapArgv.Extended.name? name.token = none := by cases name <;> rfl
  have bitmap : BitmapArgv.name? name.token = none := by cases name <;> rfl
  have keyspace : KeyspaceArgv.name? name.token = none := by cases name <;> rfl
  have foundation : FoundationArgv.select name.token args = none := by cases name <;> rfl
  have strings : StringArgv.Internal.name? name.token = none := by cases name <;> rfl
  have legacy : WireHistory.dispatch? name.token = none := by cases name <;> rfl
  simp [WireHistory.SortedSets.decode, SortedSetArgv.decode, sortedSet,
    WireHistory.Bitmaps.Extended.decode, WireHistory.Bitmaps.decode, BitmapArgv.Extended.decode,
    WireHistory.Keyspace.decode, WireHistory.Foundation.decode,
    WireHistory.Strings.decode, WireHistory.decode, WireHistory.routeWith,
    BitmapArgv.decode, KeyspaceArgv.decode, FoundationArgv.decode, StringArgv.decode,
    token, extended, bitmap, keyspace, foundation, strings, legacy, Except.map, Except.mapError]

theorem inherited_unselected {argv : List Bytes} {request : WireHistory.SortedSets.Request}
    (h : WireHistory.SortedSets.Parses argv request) : StreamArgv.decode argv = none := by
  cases argv with
  | nil => rfl
  | cons word args =>
    cases selected : StreamArgv.name? (foldName word) with
    | none => simp [StreamArgv.decode, selected]
    | some name =>
      exact (base_rejects ((StreamArgv.name_iff ..).mp selected) args request
        ((WireHistory.SortedSets.decode_iff ..).mpr h)).elim

theorem decode_iff (argv : List Bytes) (request : Request) :
    decode argv = .ok request ↔ Parses argv request := by
  rw [decode, WireHistory.routeWith_iff]
  constructor
  · rintro (⟨_, command, inherited, rfl⟩ | ⟨command, selected, rfl⟩)
    · exact .inherited ((WireHistory.SortedSets.decode_iff ..).mp inherited)
    · exact .stream ((StreamArgv.decode_iff ..).mp selected)
  · rintro (⟨parsed⟩ | ⟨parsed⟩)
    · exact .inl ⟨inherited_unselected parsed, _, (WireHistory.SortedSets.decode_iff ..).mpr parsed, rfl⟩
    · exact .inr ⟨_, (StreamArgv.decode_iff ..).mpr parsed, rfl⟩

theorem decodeFrame_iff (bytes rest : Bytes) (result : Except Error Request) :
    decodeFrame bytes = .ok (result, rest) ↔
      ∃ frame argv, Wire.Frame frame argv ∧ bytes = frame ++ rest ∧ decode argv = result := by
  constructor
  · cases read : Wire.readFrame bytes with
    | error reason => simp [WireHistory.decodeFrameWith, read]
    | ok pair =>
      obtain ⟨argv, suffix⟩ := pair
      intro decoded
      simp [WireHistory.decodeFrameWith, read] at decoded
      obtain ⟨parsed, rfl⟩ := decoded
      obtain ⟨frame, framed, joined⟩ := (Wire.readFrame_iff ..).mp read
      exact ⟨frame, argv, framed, joined, parsed⟩
  · rintro ⟨frame, argv, framed, joined, parsed⟩
    have read := (Wire.readFrame_iff bytes argv rest).mpr ⟨frame, framed, joined⟩
    simp [WireHistory.decodeFrameWith, read, parsed]

/-! ### Generated-aware decoder composition boundary -/

theorem inherited_unselected_generated {argv : List Bytes} {request : WireHistory.SortedSets.Request}
    (h : WireHistory.SortedSets.Parses argv request) : StreamArgv.decodeWithGenerated argv = none := by
  cases argv with
  | nil => rfl
  | cons word args =>
    cases selected : StreamArgv.name? (foldName word) with
    | none => simp [StreamArgv.decodeWithGenerated, selected]
    | some name =>
      exact (base_rejects ((StreamArgv.name_iff ..).mp selected) args request
        ((WireHistory.SortedSets.decode_iff ..).mpr h)).elim

/-- Inherited routes pass through the generated decoder unchanged. -/
theorem decodeGenerated_inherited {argv : List Bytes}
    (h : StreamArgv.decodeWithGenerated argv = none) :
    decodeGenerated argv = ((WireHistory.SortedSets.decode argv).map Sum.inl).mapError Sum.inl := by
  simp [decodeGenerated, WireHistory.routeWith, h]

/-- On a matched XADD, the generated decoder selects exactly the `Generated.Spec` requests
    or falls back to the legacy `decodeArgs .xadd` decoder.  Non-circular, arbitrary-argv. -/
theorem decodeGenerated_xadd_iff (word : Bytes) (args : List Bytes) (request : StreamArgv.Request)
    (name : foldName word = StreamArgv.Name.xadd.token) :
    decodeGenerated (word :: args) = .ok (.inr request) ↔
      StreamArgv.Generated.Spec args request ∨
       (StreamArgv.Generated.decode args = none ∧ StreamArgv.decodeArgs .xadd args = .ok request) := by
  have selected : StreamArgv.name? (foldName word) = some .xadd :=
    (StreamArgv.name_iff ..).mpr name
  -- Reduce to the inner XADD decoder at the StreamArgv level
  suffices h : StreamArgv.decodeXaddWithGenerated args = .ok request ↔
      StreamArgv.Generated.Spec args request ∨
       (StreamArgv.Generated.decode args = none ∧ StreamArgv.decodeArgs .xadd args = .ok request) by
    rw [show decodeGenerated (word :: args) = .ok (.inr request) ↔
          StreamArgv.decodeXaddWithGenerated args = .ok request from by
      constructor
      · intro hd
        simp [decodeGenerated, WireHistory.routeWith, StreamArgv.decodeWithGenerated, selected] at hd
        cases hx : StreamArgv.decodeXaddWithGenerated args <;> simp [hx, Except.map, Except.mapError] at hd
        exact congrArg Except.ok hd
      · intro hx
        simp [decodeGenerated, WireHistory.routeWith, StreamArgv.decodeWithGenerated, selected,
          hx, Except.map, Except.mapError]]
    exact h
  simp only [StreamArgv.decodeXaddWithGenerated]
  constructor
  · intro h
    cases hgen : StreamArgv.Generated.decode args with
    | none =>
      simp [hgen] at h
      exact .inr ⟨rfl, h⟩
    | some result =>
      simp [hgen] at h
      cases result with
      | ok req =>
        cases h
        exact .inl ((StreamArgv.Generated.decode_iff ..).mp (by rw [hgen]))
      | error err => cases h
  · rintro (spec | ⟨unselected, legacy⟩)
    · have hd := (StreamArgv.Generated.decode_iff ..).mpr spec
      simp [hd]
    · simp [unselected, legacy]

/-- Complete frames retain their exact suffix on both admission and argv rejection
    through the generated-aware decoder. -/
theorem decodeFrameGenerated_iff (bytes rest : Bytes) (result : Except Error Request) :
    decodeFrameGenerated bytes = .ok (result, rest) ↔
      ∃ frame argv, Wire.Frame frame argv ∧ bytes = frame ++ rest ∧ decodeGenerated argv = result := by
  constructor
  · cases read : Wire.readFrame bytes with
    | error reason => simp [WireHistory.decodeFrameWith, read]
    | ok pair =>
      obtain ⟨argv, suffix⟩ := pair
      intro decoded
      simp [WireHistory.decodeFrameWith, read] at decoded
      obtain ⟨parsed, rfl⟩ := decoded
      obtain ⟨frame, framed, joined⟩ := (Wire.readFrame_iff ..).mp read
      exact ⟨frame, argv, framed, joined, parsed⟩
  · rintro ⟨frame, argv, framed, joined, parsed⟩
    have read := (Wire.readFrame_iff bytes argv rest).mpr ⟨frame, framed, joined⟩
    simp [WireHistory.decodeFrameWith, read, parsed]

end Silmaril.Proofs.Servers.Redis.WireHistory.Streams
