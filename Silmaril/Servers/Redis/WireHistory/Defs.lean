module

public import Silmaril.Servers.Redis.HashArgv.Defs
public import Silmaril.Servers.Redis.SetArgv.Defs
public import Silmaril.Servers.Redis.Data.AdmissibleHistory.Defs

@[expose] public section

namespace Silmaril.Servers.Redis.WireHistory

open Data (Limits Response)
open Data.AdmissibleHistory (Completed Outcome)

abbrev Request := Data.AdmissibleHistory.Request

abbrev ofList (request : Data.Lists.Request) : Request := .inl (.inl (.inl request))

def ofHash : HashArgv.Request → Request
  | .inl request => .inl (.inl (.inr request))
  | .inr request => .inl (.inr request)

abbrev ofSet (request : Data.Sets.Command) : Request := .inr request

inductive Name where
  | list (name : ListArgv.Name)
  | hash (name : HashArgv.Name)
  | set (name : SetArgv.Name)
  deriving DecidableEq, Repr

def Name.token : Name → Bytes
  | .list name => name.token
  | .hash name => ListArgv.ascii name.spelling
  | .set name => name.token

/-- Dispatch an already ASCII-folded command name using the family lookups. -/
def dispatch? (word : Bytes) : Option Name :=
  match ListArgv.name? word with
  | some name => some (.list name)
  | none =>
    match HashArgv.name? word with
    | some name => some (.hash name)
    | none => (SetArgv.name? word).map Name.set

inductive Error where
  | missingCommand
  | unsupportedCommand
  | list (reason : ListArgv.Error)
  | hash (reason : HashArgv.Error)
  | set (reason : SetArgv.Error)
  deriving DecidableEq, Repr

/-- Only the selected family's argument reader is run. -/
def decode : List Bytes → Except Error Request
  | [] => .error .missingCommand
  | word :: args =>
    match dispatch? (foldName word) with
    | none => .error .unsupportedCommand
    | some (.list name) => ((ListArgv.decodeArgs name args).map ofList).mapError Error.list
    | some (.hash name) => ((HashArgv.decodeArgs name args).map ofHash).mapError Error.hash
    | some (.set name) => ((SetArgv.decodeArgs name args).map ofSet).mapError Error.set

/-- The union of the existing argv grammars, with their requests injected into the
completed-history handler. -/
inductive Parses : List Bytes → Request → Prop where
  | list {argv request} : ListArgv.Parses argv request → Parses argv (ofList request)
  | hash {argv request} : HashArgv.Parses argv request → Parses argv (ofHash request)
  | set {argv request} : SetArgv.Parses argv request → Parses argv (ofSet request)

/-- Compose an argv router with an extension. Only an absent route falls through.
A selected route owns both its successful requests and its rejections. -/
def routeWith {Base Added Req BaseErr AddedErr : Type}
    (base : List Bytes → Except BaseErr Base) (added : List Bytes → Option (Except AddedErr Added))
    (ofBase : Base → Req) (ofAdded : Added → Req) (argv : List Bytes) :
    Except (Sum BaseErr AddedErr) Req :=
  match added argv with
  | none => ((base argv).map ofBase).mapError Sum.inl
  | some result => (result.map ofAdded).mapError Sum.inr

/-- Read exactly one frame. Even an argv rejection comes with the frame's suffix. -/
def decodeFrameWithAt {Req Err : Type} (maxBulkLen : Nat) (decodeArgv : List Bytes → Except Err Req)
    (bytes : Bytes) : Except Resp.FramingError (Except Err Req × Bytes) :=
  match Wire.readFrameAt maxBulkLen bytes with
  | .error reason => .error reason
  | .ok (argv, rest) => .ok (decodeArgv argv, rest)

def decodeFrameWith {Req Err : Type} (decodeArgv : List Bytes → Except Err Req)
    (bytes : Bytes) : Except Resp.FramingError (Except Err Req × Bytes) :=
  match Wire.readFrame bytes with
  | .error reason => .error reason
  | .ok (argv, rest) => .ok (decodeArgv argv, rest)

def decodeFrame (bytes : Bytes) : Except Resp.FramingError (Except Error Request × Bytes) :=
  decodeFrameWith decode bytes

/-- Lift an exact typed reply into the hash handler's reply-specification type. -/
def exactReply (reply : Response) : HashArgv.Response :=
  reply.map Data.Hash.ReplySpec.exact

/-- The selected handler's reply specification and next store. Set choices are checked
by the existing handler. Hash enumeration remains a reply specification. -/
def stepWith (limits : Limits) (store : Data.Store) (request : Request) (choice : List Bytes) :
    Option (HashArgv.Response × Data.Store) :=
  match request with
  | .inl (.inl (.inl request)) =>
    let (reply, next) := Data.Lists.step limits store request
    some (exactReply reply, next)
  | .inl (.inl (.inr request)) => some (HashArgv.step store (.inl request))
  | .inl (.inr request) => some (HashArgv.step store (.inr request))
  | .inr request =>
    (Data.Sets.stepWith store request choice).map fun (reply, next) => (exactReply reply, next)

def Allows (spec : HashArgv.Response) (reply : Response) : Prop :=
  match spec, reply with
  | .error expected, .error observed => observed = expected
  | .ok expected, .ok observed => expected.Allows observed
  | _, _ => False

/-- An observation of the router's execution stage with its concrete reply and next store. -/
def observedStep (limits : Limits) : State.Atomic Data.Store Request Response :=
  fun store request reply next => ∃ choice spec,
    stepWith limits store request choice = some (spec, next) ∧ Allows spec reply

inductive Event where
  | executed (operation : State.Op Request HashArgv.Response)
  | rejected (reason : Error)
  deriving Repr

abbrev FrameResult := Except (Resp.FramingError × Bytes) (Event × Bytes)

/-- Framing failures retain the input, argv rejections consume the frame, and both
preserve the store. On an accepted request, none signals an inadmissible handler choice. -/
def driveFrameWith (limits : Limits) (store : Data.Store) (id : Nat) (bytes : Bytes)
    (choice : List Bytes) : Option (FrameResult × Data.Store) :=
  match decodeFrame bytes with
  | .error reason => some (.error (reason, bytes), store)
  | .ok (.error reason, rest) => some (.ok (.rejected reason, rest), store)
  | .ok (.ok request, rest) =>
    (stepWith limits store request choice).map fun (spec, next) =>
      (.ok (.executed ⟨id, request, spec⟩, rest), next)

/-- The metadata for the next completed frame in a client's byte log. -/
structure Slot where
  id : Nat
  invoked : Nat
  returned : Nat

structure ClientLog where
  client : Nat
  bytes : Bytes
  slots : List Slot

/-- Read one admitted frame per slot. The decoder can retain provenance from
the input and the reader's untouched suffix. The slot list and input must
both be exhausted. -/
def decodeLogUsingAt {Req Err : Type} (maxBulkLen : Nat)
    (decode : List Bytes → Bytes → Bytes → Except Err Req)
    (client : Nat) (bytes : Bytes) : List Slot → Option (History Req)
  | [] => if bytes.isEmpty then some [] else none
  | slot :: slots =>
    match Wire.readFrameAt maxBulkLen bytes with
    | .ok (argv, rest) => do
      let request ← (decode argv bytes rest).toOption
      let calls ← decodeLogUsingAt maxBulkLen decode client rest slots
      return ⟨slot.id, client, request, slot.invoked, slot.returned⟩ :: calls
    | .error _ => none

def decodeLogWithAt {Req Err : Type} (maxBulkLen : Nat) (decodeArgv : List Bytes → Except Err Req) :=
  decodeLogUsingAt maxBulkLen (fun argv _ _ => decodeArgv argv)

abbrev decodeLogWith {Req Err : Type} := @decodeLogWithAt Req Err Resp.maxBulkLength

abbrev decodeLog := decodeLogWith decode

/-- The byte log is a concatenation of admitted frames. The relation passes
each exact raw frame to the request grammar and retains every slot field. -/
inductive DecodesUsingAt {Req : Type} (maxBulkLen : Nat)
    (parses : Bytes → List Bytes → Req → Prop) (client : Nat) :
    Bytes → List Slot → History Req → Prop where
  | nil : DecodesUsingAt maxBulkLen parses client [] [] []
  | cons {frame argv request rest slot slots calls} :
      Wire.FrameAt maxBulkLen frame argv → parses frame argv request →
      DecodesUsingAt maxBulkLen parses client rest slots calls →
      DecodesUsingAt maxBulkLen parses client (frame ++ rest) (slot :: slots)
        (⟨slot.id, client, request, slot.invoked, slot.returned⟩ :: calls)

abbrev DecodesWithAt {Req : Type} (maxBulkLen : Nat) (parses : List Bytes → Req → Prop) :=
  DecodesUsingAt maxBulkLen (fun _ => parses)

abbrev DecodesWithAt.nil {Req : Type} {maxBulkLen : Nat}
    {parses : List Bytes → Req → Prop} := @DecodesUsingAt.nil Req maxBulkLen (fun _ => parses)

abbrev DecodesWithAt.cons {Req : Type} {maxBulkLen : Nat}
    {parses : List Bytes → Req → Prop} := @DecodesUsingAt.cons Req maxBulkLen (fun _ => parses)

abbrev DecodesWith {Req : Type} := @DecodesWithAt Req Resp.maxBulkLength
abbrev DecodesWith.nil {Req : Type} := @DecodesWithAt.nil Req Resp.maxBulkLength
abbrev DecodesWith.cons {Req : Type} := @DecodesWithAt.cons Req Resp.maxBulkLength

inductive Decodes (client : Nat) : Bytes → List Slot → History Request → Prop where
  | nil : Decodes client [] [] []
  | cons {frame argv request rest slot slots calls} :
      Wire.Frame frame argv → Parses argv request → Decodes client rest slots calls →
      Decodes client (frame ++ rest) (slot :: slots)
        (⟨slot.id, client, request, slot.invoked, slot.returned⟩ :: calls)

/-- Enumerate calls by input client log and slot. Each client has one log whose invocation
positions increase in byte order. The SC scheduler checks global event validity. -/
def completeWithAt {Req Err Resp : Type} (maxBulkLen : Nat) (decodeArgv : List Bytes → Except Err Req)
    (clients : List ClientLog) (reply : Nat → Resp) : Option (Completed Req Resp) := do
  if (clients.map ClientLog.client).Nodup then
    let logs ← clients.mapM fun log =>
      if log.slots.Pairwise (fun first second => first.invoked < second.invoked) then
        decodeLogWithAt maxBulkLen decodeArgv log.client log.bytes log.slots
      else none
    return ⟨logs.flatten, reply⟩
  else none

abbrev completeWith {Req Err Resp : Type} := @completeWithAt Req Err Resp Silmaril.Servers.Redis.Resp.maxBulkLength

abbrev complete := completeWith (Resp := Response) decode

/-- Replay a shared-store profile's decoded log with recorded replies at the original IDs. -/
def wireReplayWithAt {Req Err Resp : Type} (maxBulkLen : Nat) (decodeArgv : List Bytes → Except Err Req)
    (step : State.Atomic Data.Store Req Resp) (initial : Data.Store) (clients : List ClientLog)
    (reply : Nat → Resp) (choices : List Nat) (outcome : Outcome Req Resp) : Prop :=
  ∃ history, completeWithAt maxBulkLen decodeArgv clients reply = some history ∧
    Data.AdmissibleHistory.replay step initial (history, choices) outcome

def wireReplayWith {Req Err Resp : Type} (decodeArgv : List Bytes → Except Err Req)
    (step : State.Atomic Data.Store Req Resp) (initial : Data.Store) (clients : List ClientLog)
    (reply : Nat → Resp) (choices : List Nat) (outcome : Outcome Req Resp) : Prop :=
  ∃ history, completeWith decodeArgv clients reply = some history ∧
    Data.AdmissibleHistory.replay step initial (history, choices) outcome

/-- Replay the cached requests from clean client logs with concrete replies indexed by
the original slot IDs. Only the execution stage uses the store or handler choices. -/
def wireReplay (limits : Limits) (initial : Data.Store) (clients : List ClientLog)
    (reply : Nat → Response) (choices : List Nat) (outcome : Outcome Request Response) : Prop :=
  ∃ history, complete clients reply = some history ∧
    Data.AdmissibleHistory.replay (observedStep limits) initial (history, choices) outcome

end Silmaril.Servers.Redis.WireHistory

end
