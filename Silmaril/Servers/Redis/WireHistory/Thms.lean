module

public import Silmaril.Servers.Redis.WireHistory.Defs
import Silmaril.Proofs.Servers.Redis.WireHistory.Router
import Silmaril.Proofs.Servers.Redis.WireHistory.Replay

public section

namespace Silmaril.Servers.Redis.WireHistory

open Data (Limits Response)
open Data.AdmissibleHistory (Completed Outcome)

/-- List, hash (including counted hash), and set command tokens are pairwise disjoint. -/
theorem names_disjoint (list : ListArgv.Name) (hash : HashArgv.Name) (set : SetArgv.Name) :
    list.token ≠ ListArgv.ascii hash.spelling ∧ list.token ≠ set.token ∧
      ListArgv.ascii hash.spelling ≠ set.token :=
  Proofs.Servers.Redis.WireHistory.names_disjoint list hash set

/-- The dispatch domain is exactly the existing family name tokens. -/
theorem dispatch_iff (word : Bytes) (name : Name) :
    dispatch? word = some name ↔ word = name.token :=
  Proofs.Servers.Redis.WireHistory.dispatch_iff word name

/-- A token outside the union of admitted names has no dispatch target. -/
theorem dispatch_none_iff (word : Bytes) :
    dispatch? word = none ↔ ∀ name : Name, word ≠ name.token :=
  Proofs.Servers.Redis.WireHistory.dispatch_none_iff word

/-- On a recognized list name, preserve the family decoder's request or exact diagnostic. -/
theorem decode_list {word : Bytes} {name : ListArgv.Name} (h : foldName word = name.token)
    (args : List Bytes) : decode (word :: args) =
      ((ListArgv.decode (word :: args)).map ofList).mapError Error.list :=
  Proofs.Servers.Redis.WireHistory.decode_list h args

/-- On a recognized hash name, preserve the family decoder's request or exact diagnostic. -/
theorem decode_hash {word : Bytes} {name : HashArgv.Name}
    (h : foldName word = ListArgv.ascii name.spelling) (args : List Bytes) :
    decode (word :: args) = ((HashArgv.decode (word :: args)).map ofHash).mapError Error.hash :=
  Proofs.Servers.Redis.WireHistory.decode_hash h args

/-- On a recognized set name, preserve the family decoder's request or exact diagnostic. -/
theorem decode_set {word : Bytes} {name : SetArgv.Name} (h : foldName word = name.token)
    (args : List Bytes) : decode (word :: args) =
      ((SetArgv.decode (word :: args)).map ofSet).mapError Error.set :=
  Proofs.Servers.Redis.WireHistory.decode_set h args

/-- The router accepts exactly the union of the admitted family argv grammars. -/
theorem decode_iff (argv : List Bytes) (request : Request) :
    decode argv = .ok request ↔ Parses argv request :=
  Proofs.Servers.Redis.WireHistory.decode_iff argv request

/-- Extension admission preserves the selected family's request injection. -/
theorem routeWith_iff {Base Added Req BaseErr AddedErr : Type}
    (base : List Bytes → Except BaseErr Base) (added : List Bytes → Option (Except AddedErr Added))
    (ofBase : Base → Req) (ofAdded : Added → Req) (argv : List Bytes) (request : Req) :
    routeWith base added ofBase ofAdded argv = .ok request ↔
      (added argv = none ∧ ∃ command, base argv = .ok command ∧ ofBase command = request) ∨
      (∃ command, added argv = some (.ok command) ∧ ofAdded command = request) := by
  cases selected : added argv with
  | none => cases inherited : base argv <;> simp [routeWith, selected, inherited, Except.map, Except.mapError]
  | some result => cases result <;> simp [routeWith, selected, Except.map, Except.mapError]

theorem stepWith_ofList (limits : Limits) (store : Data.Store)
    (request : Data.Lists.Request) (choice : List Bytes) :
    stepWith limits store (ofList request) choice =
      some (let (response, next) := Data.Lists.step limits store request
            (exactReply response, next)) := rfl

theorem stepWith_ofHash (limits : Limits) (store : Data.Store)
    (request : HashArgv.Request) (choice : List Bytes) :
    stepWith limits store (ofHash request) choice = some (HashArgv.step store request) := by
  cases request <;> rfl

theorem stepWith_ofSet (limits : Limits) (store : Data.Store)
    (request : Data.Sets.Command) (choice : List Bytes) :
    stepWith limits store (ofSet request) choice =
      (Data.Sets.stepWith store request choice).map
        (fun (response, next) => (exactReply response, next)) := rfl

/-- An accepted frame is a grammatical prefix with the same suffix and handler outcome. -/
theorem driveFrameWith_executed_iff (limits : Limits) (store next : Data.Store)
    (id : Nat) (bytes rest : Bytes) (choice : List Bytes) (request : Request)
    (spec : HashArgv.Response) :
    driveFrameWith limits store id bytes choice = some (.ok (.executed ⟨id, request, spec⟩, rest), next) ↔
      ∃ wire argv, Wire.Frame wire argv ∧ bytes = wire ++ rest ∧ Parses argv request ∧
        stepWith limits store request choice = some (spec, next) :=
  Proofs.Servers.Redis.WireHistory.driveFrameWith_executed_iff
    limits store next id bytes rest choice request spec

/-- An argv rejection consumes its complete frame and preserves the entire store. -/
theorem driveFrameWith_rejected_iff (limits : Limits) (store next : Data.Store)
    (id : Nat) (bytes rest : Bytes) (choice : List Bytes) (reason : Error) :
    driveFrameWith limits store id bytes choice = some (.ok (.rejected reason, rest), next) ↔
      ∃ wire argv, Wire.Frame wire argv ∧ bytes = wire ++ rest ∧
        decode argv = .error reason ∧ next = store :=
  Proofs.Servers.Redis.WireHistory.driveFrameWith_rejected_iff
    limits store next id bytes rest choice reason

/-- A framing failure retains all input bytes and the entire store. -/
theorem driveFrameWith_blocked_iff (limits : Limits) (store next : Data.Store)
    (id : Nat) (bytes retained : Bytes) (choice : List Bytes) (reason : Resp.FramingError) :
    driveFrameWith limits store id bytes choice = some (.error (reason, retained), next) ↔
      Wire.readFrame bytes = .error reason ∧ retained = bytes ∧ next = store :=
  Proofs.Servers.Redis.WireHistory.driveFrameWith_blocked_iff
    limits store next id bytes retained choice reason

/-- Concrete router observations are exactly the composed typed handler, including
hash reply order and set samples with their next stores. -/
theorem observedStep_eq (limits : Limits) :
    observedStep limits = Data.AdmissibleHistory.atomic limits :=
  Proofs.Servers.Redis.WireHistory.observedStep_eq limits

/-- Observing a successful dispatch retains precisely the typed concrete replies and stores. -/
theorem driveFrame_observed_iff (limits : Limits) (store next : Data.Store)
    (id : Nat) (bytes rest : Bytes) (request : Request) (reply : Response) :
    (∃ choice spec, driveFrameWith limits store id bytes choice =
        some (.ok (.executed ⟨id, request, spec⟩, rest), next) ∧ Allows spec reply) ↔
      ∃ wire argv, Wire.Frame wire argv ∧ bytes = wire ++ rest ∧ Parses argv request ∧
        Data.AdmissibleHistory.atomic limits store request reply next :=
  Proofs.Servers.Redis.WireHistory.driveFrame_observed_iff
    limits store next id bytes rest request reply

/-- A provenance-aware decoder receives the original input and the untouched
suffix. The grammar receives exactly the consumed frame. -/
theorem decodeLogUsingAt_iff {maxBulkLen : Nat} {Req Err : Type}
    {decode : List Bytes → Bytes → Bytes → Except Err Req} {parses : Bytes → List Bytes → Req → Prop}
    (agrees : ∀ argv frame rest request, decode argv (frame ++ rest) rest = .ok request ↔ parses frame argv request)
    (client : Nat) (bytes : Bytes) (slots : List Slot) (calls : History Req) :
    decodeLogUsingAt maxBulkLen decode client bytes slots = some calls ↔
      DecodesUsingAt maxBulkLen parses client bytes slots calls :=
  Proofs.Servers.Redis.WireHistory.decodeLogUsingAt_iff agrees client bytes slots calls

/-- Exact framed-log decoding for any argv decoder that agrees with its grammar. -/
theorem decodeLogWithAt_iff {maxBulkLen : Nat} {Req Err : Type} {decodeArgv : List Bytes → Except Err Req}
    {parses : List Bytes → Req → Prop}
    (agrees : ∀ argv request, decodeArgv argv = .ok request ↔ parses argv request)
    (client : Nat) (bytes : Bytes) (slots : List Slot) (calls : History Req) :
    decodeLogWithAt maxBulkLen decodeArgv client bytes slots = some calls ↔
      DecodesWithAt maxBulkLen parses client bytes slots calls :=
  Proofs.Servers.Redis.WireHistory.decodeLogWithAt_iff agrees client bytes slots calls

theorem decodeLogWith_iff {Req Err : Type} {decodeArgv : List Bytes → Except Err Req}
    {parses : List Bytes → Req → Prop}
    (agrees : ∀ argv request, decodeArgv argv = .ok request ↔ parses argv request)
    (client : Nat) (bytes : Bytes) (slots : List Slot) (calls : History Req) :
    decodeLogWith decodeArgv client bytes slots = some calls ↔
      DecodesWith parses client bytes slots calls :=
  decodeLogWithAt_iff (maxBulkLen := Silmaril.Servers.Redis.Resp.maxBulkLength) agrees client bytes slots calls

/-- A clean client log matches one admitted frame to each slot and preserves the metadata. -/
theorem decodeLog_iff (client : Nat) (bytes : Bytes) (slots : List Slot) (calls : History Request) :
    decodeLog client bytes slots = some calls ↔ Decodes client bytes slots calls :=
  Proofs.Servers.Redis.WireHistory.decodeLog_iff client bytes slots calls

/-- Each replayed operation retains its original frame ID, with the order chosen by replay. -/
theorem replayWith_occurrencesAt {maxBulkLen : Nat} {Req Err Resp : Type} {decodeArgv : List Bytes → Except Err Req}
    {step : State.Atomic Data.Store Req Resp} {initial final : Data.Store} {clients : List ClientLog}
    {reply : Nat → Resp} {choices : List Nat} {log : List (State.Op Req Resp)}
    (ran : wireReplayWithAt maxBulkLen decodeArgv step initial clients reply choices (log, final)) :
    (log.map State.Op.id).Perm (clients.flatMap (fun client => client.slots.map Slot.id)) :=
  Proofs.Servers.Redis.WireHistory.replayWith_occurrencesAt ran

theorem replayWith_occurrences {Req Err Resp : Type} {decodeArgv : List Bytes → Except Err Req}
    {step : State.Atomic Data.Store Req Resp} {initial final : Data.Store} {clients : List ClientLog}
    {reply : Nat → Resp} {choices : List Nat} {log : List (State.Op Req Resp)}
    (ran : wireReplayWith decodeArgv step initial clients reply choices (log, final)) :
    (log.map State.Op.id).Perm (clients.flatMap (fun client => client.slots.map Slot.id)) :=
  replayWith_occurrencesAt (maxBulkLen := Silmaril.Servers.Redis.Resp.maxBulkLength) ran

/-- A composed unbatched router and its typed handler admit the same identified
logs, concrete replies and entire final stores. -/
theorem wireOutcomesWithAt_iff {maxBulkLen : Nat} {Req Err Resp : Type} {decodeArgv : List Bytes → Except Err Req}
    (step typed : State.Atomic Data.Store Req Resp) (agrees : step = typed)
    (initial : Data.Store) (clients : List ClientLog) (reply : Nat → Resp)
    (outcome : Outcome Req Resp) :
    (∃ choices, wireReplayWithAt maxBulkLen decodeArgv step initial clients reply choices outcome) ↔
      ∃ history, completeWithAt maxBulkLen decodeArgv clients reply = some history ∧
        Data.AdmissibleHistory.admissible typed initial history outcome :=
  Proofs.Servers.Redis.WireHistory.wireOutcomesWithAt_iff step typed agrees initial clients reply outcome

theorem wireOutcomesWith_iff {Req Err Resp : Type} {decodeArgv : List Bytes → Except Err Req}
    (step typed : State.Atomic Data.Store Req Resp) (agrees : step = typed)
    (initial : Data.Store) (clients : List ClientLog) (reply : Nat → Resp)
    (outcome : Outcome Req Resp) :
    (∃ choices, wireReplayWith decodeArgv step initial clients reply choices outcome) ↔
      ∃ history, completeWith decodeArgv clients reply = some history ∧
        Data.AdmissibleHistory.admissible typed initial history outcome :=
  wireOutcomesWithAt_iff (maxBulkLen := Silmaril.Servers.Redis.Resp.maxBulkLength) step typed agrees initial clients reply outcome

/-- For every scheduler choice list, replay keeps the same identified log, concrete replies
and entire ending store as typed replay of the decoded completed history. -/
theorem wireReplay_iff (limits : Limits) (initial : Data.Store) (clients : List ClientLog)
    (reply : Nat → Response) (choices : List Nat) (outcome : Outcome Request Response)
    {history : Completed Request Response} (clean : complete clients reply = some history) :
    wireReplay limits initial clients reply choices outcome ↔
      Data.AdmissibleHistory.replay (Data.AdmissibleHistory.atomic limits)
        initial (history, choices) outcome :=
  Proofs.Servers.Redis.WireHistory.wireReplay_iff
    limits initial clients reply choices outcome clean

/-- Over all choice lists, the wire-originating outcomes are exactly the admissible typed
logs and final stores of the decoded completed history. -/
theorem wireOutcomes_iff (limits : Limits) (initial : Data.Store) (clients : List ClientLog)
    (reply : Nat → Response) (outcome : Outcome Request Response)
    {history : Completed Request Response} (clean : complete clients reply = some history) :
    (∃ choices, wireReplay limits initial clients reply choices outcome) ↔
      Data.AdmissibleHistory.admissible (Data.AdmissibleHistory.atomic limits)
        initial history outcome :=
  Proofs.Servers.Redis.WireHistory.wireOutcomes_iff
    limits initial clients reply outcome clean

end Silmaril.Servers.Redis.WireHistory
