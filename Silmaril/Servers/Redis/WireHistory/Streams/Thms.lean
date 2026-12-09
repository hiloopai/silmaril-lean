module

public import Silmaril.Servers.Redis.WireHistory.Streams.Defs
import all Silmaril.Servers.Redis.Data.Stream.Defs
import Silmaril.Servers.Redis.StreamArgv.Thms
import Silmaril.Proofs.Servers.Redis.WireHistory.Streams.Bridge
import Silmaril.Servers.Redis.WireHistory.Thms
import Silmaril.Servers.Redis.WireHistory.SortedSets.Thms
import Silmaril.Proofs.Servers.Redis.StreamArgv.Generated

public section

namespace Silmaril.Servers.Redis.WireHistory.Streams

open Data (Limits Response)
open Data.AdmissibleHistory (Completed Outcome)

theorem decode_inherited {argv : List Bytes} (h : StreamArgv.decode argv = none) :
    decode argv = ((SortedSets.decode argv).map Sum.inl).mapError Sum.inl := by
  simp [decode, routeWith, h]

theorem decode_selected {word : Bytes} {name : StreamArgv.Name}
    (token : foldName word = name.token) (args : List Bytes) :
    decode (word :: args) = ((StreamArgv.decodeArgs name args).map Sum.inr).mapError Sum.inr := by
  simp [decode, routeWith, StreamArgv.decode, (StreamArgv.name_iff ..).mpr token]

theorem decode_nontrim (word : Bytes) (args : List Bytes)
    (h : foldName word ≠ StreamArgv.Name.xtrim.token)
    (hadd : foldName word = StreamArgv.Name.xadd.token → StreamArgv.decodeAddTrim args = none)
    (hnomk : foldName word = StreamArgv.Name.xadd.token → StreamArgv.decodeAddNoMkstream args = none) :
    decode (word :: args) = routeWith SortedSets.decode StreamArgv.decodeBase
      Sum.inl (Sum.inr ∘ StreamArgv.Request.base) (word :: args) :=
  Proofs.Servers.Redis.WireHistory.Streams.decode_nontrim word args h hadd hnomk

theorem decode_plainXadd {word key token : Bytes} {args : List Bytes} {id : Data.Stream.ID}
    (name : foldName word = StreamArgv.Name.xadd.token) (parsed : StreamArgv.id? token = some id) :
    decode (word :: key :: token :: args) =
      ((StreamArgv.decodeBaseArgs .xadd (key :: token :: args)).map
        (Sum.inr ∘ StreamArgv.Request.base)).mapError Sum.inr :=
  Proofs.Servers.Redis.WireHistory.Streams.decode_plainXadd name parsed

theorem decode_xadd_nonNomkstream {word key token : Bytes} (args : List Bytes)
    (name : foldName word = StreamArgv.Name.xadd.token)
    (h : ¬ ListArgv.Keyword token "NOMKSTREAM")
    (post : ∀ first second rest, args = first :: second :: rest →
      StreamArgv.decodeAddPostNoMkstream key token first second rest = none) :
    decode (word :: key :: token :: args) =
      Except.mapError Sum.inr (Except.map Sum.inr
        ((StreamArgv.decodeAddTrim (key :: token :: args)).getD
          ((StreamArgv.decodeBaseArgs .xadd (key :: token :: args)).map StreamArgv.Request.base))) := by
  rw [decode_selected name, StreamArgv.decode_xadd_nonNomkstream key token args h post]

theorem inherited_unselected {argv : List Bytes} {request : SortedSets.Request}
    (h : SortedSets.Parses argv request) : StreamArgv.decode argv = none :=
  Proofs.Servers.Redis.WireHistory.Streams.inherited_unselected h

theorem decode_iff (argv : List Bytes) (request : Request) :
    decode argv = .ok request ↔ Parses argv request :=
  Proofs.Servers.Redis.WireHistory.Streams.decode_iff argv request

theorem decodeGenerated_spec {argv : List Bytes} {request : StreamArgv.Request}
    (parsed : StreamArgv.Generated.Spec argv request) :
    decodeGenerated (ListArgv.ascii "XADD" :: argv) = .ok (.inr request) := by
  have selected : StreamArgv.name? (foldName (ListArgv.ascii "XADD")) = some .xadd := by
    rfl
  have selectedDecode : StreamArgv.decodeWithGenerated (ListArgv.ascii "XADD" :: argv) =
      some (.ok request) := by
    simp [StreamArgv.decodeWithGenerated, StreamArgv.decodeXaddWithGenerated,
      selected, Silmaril.Proofs.Servers.Redis.StreamArgv.Generated.decode_of_spec parsed]
  simp [decodeGenerated, routeWith, selectedDecode, Except.map, Except.mapError]

theorem decodeGenerated_generated_iff {argv : List Bytes} {request : StreamArgv.Request}
    (parsed : StreamArgv.Generated.Spec argv request) :
    decodeGenerated (ListArgv.ascii "XADD" :: argv) = .ok (.inr request) ↔
      GeneratedParses (ListArgv.ascii "XADD" :: argv) (.inr request) := by
  constructor
  · intro _
    exact .generated parsed
  · intro _
    exact decodeGenerated_spec parsed

/-! ### Non-circular generated-aware composition boundary -/

/-- Inherited routes (non-stream argv) pass through the generated decoder unchanged. -/
theorem decodeGenerated_inherited {argv : List Bytes}
    (h : StreamArgv.decodeWithGenerated argv = none) :
    decodeGenerated argv = ((SortedSets.decode argv).map Sum.inl).mapError Sum.inl :=
  Proofs.Servers.Redis.WireHistory.Streams.decodeGenerated_inherited h

/-- On a matched XADD, the generated decoder selects exactly the `Generated.Spec` requests
    or falls back to the legacy `decodeArgs .xadd` decoder.  Non-circular, arbitrary-argv. -/
theorem decodeGenerated_xadd_iff (word : Bytes) (args : List Bytes) (request : StreamArgv.Request)
    (name : foldName word = StreamArgv.Name.xadd.token) :
    decodeGenerated (word :: args) = .ok (.inr request) ↔
      StreamArgv.Generated.Spec args request ∨
       (StreamArgv.Generated.decode args = none ∧ StreamArgv.decodeArgs .xadd args = .ok request) :=
  Proofs.Servers.Redis.WireHistory.Streams.decodeGenerated_xadd_iff word args request name

/-- Complete frames retain their exact suffix on both admission and argv rejection
    through the generated-aware decoder. -/
theorem decodeFrameGenerated_iff (bytes rest : Bytes) (result : Except Error Request) :
    decodeFrameGenerated bytes = .ok (result, rest) ↔
      ∃ frame argv, Wire.Frame frame argv ∧ bytes = frame ++ rest ∧
        decodeGenerated argv = result :=
  Proofs.Servers.Redis.WireHistory.Streams.decodeFrameGenerated_iff bytes rest result

/-- Complete frames retain their exact suffix on both admission and argv rejection. -/
theorem decodeFrame_iff (bytes rest : Bytes) (result : Except Error Request) :
    decodeFrame bytes = .ok (result, rest) ↔
      ∃ frame argv, Wire.Frame frame argv ∧ bytes = frame ++ rest ∧ decode argv = result :=
  Proofs.Servers.Redis.WireHistory.Streams.decodeFrame_iff bytes rest result

/-- A rejected selected NOMKSTREAM request owns its XADD frame, leaving an arbitrary suffix. -/
theorem decodeFrame_xaddNoMkstream_error {frame rest word : Bytes} {args : List Bytes}
    {reason : StreamArgv.Error} (framed : Wire.Frame frame (word :: args))
    (name : foldName word = StreamArgv.Name.xadd.token)
    (rejected : StreamArgv.decodeAddNoMkstream args = some (.error reason)) :
    decodeFrame (frame ++ rest) = .ok (.error (.inr reason), rest) := by
  refine (decodeFrame_iff ..).mpr ⟨frame, _, framed, rfl, ?_⟩
  simp [decode_selected name, StreamArgv.decodeArgs, rejected, Except.map, Except.mapError]

theorem decodeLog_iff (client : Nat) (bytes : Bytes) (slots : List Slot) (calls : History Request) :
    decodeLog client bytes slots = some calls ↔ Decodes client bytes slots calls :=
  WireHistory.decodeLogWith_iff decode_iff client bytes slots calls

theorem observedStep_eq (limits : Limits) : observedStep limits = atomic limits := by
  simp [observedStep, atomic, SortedSets.observedStep_eq]

theorem inherited_step_iff (limits : Limits) (store next : Data.Store)
    (request : SortedSets.Request) (reply : Response) :
    observedStep limits store (.inl request) reply next ↔
      SortedSets.observedStep limits store request reply next := Iff.rfl

theorem stream_step_iff (limits : Limits) (store next : Data.Store)
    (request : Data.Stream.Command) (reply : Response) :
    observedStep limits store (.inr (.base request)) reply next ↔
      Data.Stream.step store request = (reply, next) := Iff.rfl

theorem xtrimMaxLen_step_iff (limits : Limits) (now : UInt64) (store next : Data.Store)
    (key : Key) (maxlen : Nat) (reply : Response) :
    observedStep limits store (.inr (.xtrimMaxLen key maxlen)) reply next ↔
      Data.Stream.Trim.step now store (.xtrimMaxLen key maxlen) = (reply, next) := Iff.rfl

theorem xtrimMinID_step_iff (limits : Limits) (now : UInt64) (store next : Data.Store)
    (key : Key) (cutoff : Data.Stream.ID) (reply : Response) :
    observedStep limits store (.inr (.xtrimMinID key cutoff)) reply next ↔
      Data.Stream.TrimMinID.step now store (.xtrimMinID key cutoff) = (reply, next) := Iff.rfl

theorem xaddMaxLen_step_iff (limits : Limits) (now : UInt64) (store next : Data.Store)
    (key : Key) (maxlen : Nat) (entry : Data.Stream.Entry) (reply : Response) :
    observedStep limits store (.inr (.xaddMaxLen key maxlen entry)) reply next ↔
      Data.Stream.AddMaxLen.step now store (.xaddMaxLen key maxlen entry) = (reply, next) := Iff.rfl

theorem xaddMinID_step_iff (limits : Limits) (now : UInt64) (store next : Data.Store)
    (key : Key) (cutoff : Data.Stream.ID) (entry : Data.Stream.Entry) (reply : Response) :
    observedStep limits store (.inr (.xaddMinID key cutoff entry)) reply next ↔
      Data.Stream.AddMinID.step now store (.xaddMinID key cutoff entry) = (reply, next) := Iff.rfl

theorem xaddNoMkstream_step_iff (limits : Limits) (store next : Data.Store)
    (key : Key) (trim : Data.Stream.AddNoMkstream.Trim) (entry : Data.Stream.Entry) (reply : Response) :
    observedStep limits store (.inr (.xaddNoMkstream key trim entry)) reply next ↔
      Data.Stream.AddNoMkstream.step 0 store (.xaddNoMkstream key trim entry) = (reply, next) := Iff.rfl

theorem wireReplay_iff (limits : Limits) (initial : Data.Store) (clients : List ClientLog)
    (reply : Nat → Response) (choices : List Nat) (outcome : Outcome Request Response)
    {history : Completed Request Response} (clean : complete clients reply = some history) :
    wireReplay limits initial clients reply choices outcome ↔
      Data.AdmissibleHistory.replay (atomic limits) initial (history, choices) outcome := by
  simp [wireReplay, wireReplayWith, clean, observedStep_eq]

theorem wireOutcomes_iff (limits : Limits) (initial : Data.Store) (clients : List ClientLog)
    (reply : Nat → Response) (outcome : Outcome Request Response) :
    (∃ choices, wireReplay limits initial clients reply choices outcome) ↔
      ∃ history, complete clients reply = some history ∧
        Data.AdmissibleHistory.admissible (atomic limits) initial history outcome :=
  WireHistory.wireOutcomesWith_iff _ _ (observedStep_eq limits) initial clients reply outcome

end Silmaril.Servers.Redis.WireHistory.Streams
