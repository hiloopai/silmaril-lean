module

public import Silmaril.Servers.Redis.ClockedTransaction.Watch.Defs
public import Silmaril.Servers.Redis.ClockedTransaction.Wire.Defs

/-!
# Bounded WATCH frames and supplied-order replay

One client log contains one bounded frame per completed slot. The decoder
retains exactly the bytes consumed by the shared B4 frame reader, including
case, whitespace, quoting, and the inline/RESP2 distinction. It inherits
B4's ingress and operational premises and adds the two WATCH controls.
The command-table check distinguishes WATCH's minimum arity of two from
UNWATCH's exact arity of one. Incorrect arities are admitted rejections.
The same B4 handler classifier runs for all other names, with the watched
effect profile checked before admission. A B4 command-table rejection can
be admitted even if its handler is deferred.

The choice sequence uses B4's remaining-list indices and checks complete
occurrence metadata and client program order. It can replay an explicit SC
order even when that order differs from the cross-client real-time order.
All advances and configured active samples are supplied at outer boundaries.
The interpreter returns one typed observation per event, retaining the
original FIFO slots, per-slot and outer retained states, and signal order.
An exclusion has no reply or partial outcome.

Redis OSS 8.12.0 is pinned at
`215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2`. Scope and signal sites are in
the WATCH lifecycle and Effects headers. The replay does not model the
receiver, automatic scheduling, cluster, eviction, disconnect, arbitrary
ingress, or refinement to the executable.
[WATCH arities](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/commands.def#L13828-L13832)
[Queue gate](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/server.c#L5124-L5137)
-/

@[expose] public section

namespace Silmaril.Servers.Redis.ClockedTransaction.Watch.Wire

open Data (Limits)
open ClockedSession (Server)
open ClockedSession.Wire (Schedule call? shape)
open ListArgv (ascii)

inductive ArgvExclusion where
  | transaction (reason : ClockedTransaction.Wire.Exclusion)
  | watchBounds
  | outsideWatchProfile
  deriving DecidableEq, Repr

def control? (limits : Limits) : List Bytes → Option (Except ArgvExclusion Action)
  | [] => none
  | word :: args =>
    let name := foldName word
    let bounded := fun action =>
      if ClockedArgv.Fits limits (word :: args) then .ok action else .error .watchBounds
    if name = ascii "WATCH" then
      some (bounded (match args with
        | [] => .wrongArity .watch
        | key :: more => .watch key more))
    else if name = ascii "UNWATCH" then
      some (bounded (if args.isEmpty then .unwatch else .wrongArity .unwatch))
    else none

def supportedB4 : ClockedTransaction.Action → Bool
  | .command handler => supported handler
  | _ => true

def decode (limits : Limits) (argv : List Bytes) : Except ArgvExclusion Action :=
  match control? limits argv with
  | some result => result
  | none => do
    let action ← (ClockedTransaction.Wire.decode limits argv).mapError .transaction
    if supportedB4 action then return .transaction action
    else throw .outsideWatchProfile

def Parses (limits : Limits) (argv : List Bytes) (action : Action) : Prop :=
  control? limits argv = some (.ok action) ∨
  (control? limits argv = none ∧ ∃ base,
    ClockedTransaction.Wire.Parses limits argv base ∧ supportedB4 base = true ∧
    action = .transaction base)

abbrev decodeFrame (limits : Limits) := WireHistory.decodeFrameWithAt limits.maxBulkLen (decode limits)

structure Frame where
  raw : Bytes
  argv : List Bytes
  action : Action
  deriving DecidableEq, Repr

def annotate (limits : Limits) (argv : List Bytes) (bytes rest : Bytes) : Except ArgvExclusion Frame :=
  (decode limits argv).map fun action => ⟨bytes.take (bytes.length - rest.length), argv, action⟩

def ParsesFrame (limits : Limits) (wire : Bytes) (argv : List Bytes) (frame : Frame) : Prop :=
  frame.raw = wire ∧ frame.argv = argv ∧ Parses limits argv frame.action

abbrev ClientLog := WireHistory.ClientLog
abbrev Decodes (limits : Limits) := WireHistory.DecodesUsingAt limits.maxBulkLen (ParsesFrame limits)
abbrev Framed (limits : Limits) := ClockedTransaction.Wire.FramedWith (Decodes limits)
abbrev decodeHistory (limits : Limits) :=
  ClockedTransaction.Wire.decodeHistoryWith (WireHistory.decodeLogUsingAt limits.maxBulkLen (annotate limits))

abbrev Input := ClockedSession.Event (Invocation Frame)

def toTyped : Input → Watch.Input
  | .call call => .call (call.map Frame.action)
  | .advance now => .advance now
  | .sample db key => .sample db key

def queuedOrigin (call : Invocation Action) : Option (Invocation Queued) :=
  match call.command with
  | .transaction action =>
    match liftRequest (call.map fun _ => action) with
    | .command origin => some origin
    | _ => none
  | .unwatch => some (call.map fun _ => .unwatch)
  | _ => none

def Input.supplies (event : Input) (origin : Invocation Queued) : Prop :=
  ∃ call, event = .call call ∧ queuedOrigin (call.map Frame.action) = some origin

def queueOrigins : Queue → History Queued
  | .idle => []
  | .multi rev _ => rev

def PendingFrom (prior : List Input) (s : State) : Prop :=
  ∀ client origin, origin ∈ queueOrigins (s.queues client) →
    ∃ event ∈ prior, Input.supplies event origin

/-- The relational step uses the lifecycle's call semantics and the independent
clock and sample rules from the typed interface. -/
inductive TypedStep (limits : Limits) : State → Watch.Input → Result → Prop where
  | call {s call result} : dispatch limits s call = .ok result →
      TypedStep limits s (.call call) result
  | advance {s now} : s.server.now.val ≤ now.val →
      TypedStep limits s (.advance now) ⟨none, [], [], { s with server := { s.server with now } }⟩
  | sample {s db key effects next} : Effects.sample s.server db key = .ok (effects, next) →
      TypedStep limits s (.sample db key) ⟨none, [], effects, s.signal next effects⟩

inductive TypedReplay (limits : Limits) : State → List Watch.Input → List Result → State → Prop where
  | nil {s} : TypedReplay limits s [] [] s
  | cons {s final event result events results} :
      TypedStep limits s event result → TypedReplay limits result.after events results final →
      TypedReplay limits s (event :: events) (result :: results) final

structure Observation where
  event : Input
  result : Result

/-- Find the byte frame of a queued occurrence in the preceding outer log.
The match includes the entire typed origin and its client and event metadata. -/
def originFrame? (prior : List Observation) (origin : Invocation Queued) : Option (Invocation Frame) :=
  prior.findSome? fun entry =>
    match entry.event with
    | .call call => if queuedOrigin (call.map Frame.action) = some origin then some call else none
    | _ => none

/-- A connection sees outer replies in its frame order. EXEC slot replies
remain in the EXEC observation, linked to the original queued invocations. -/
def clientReplies (log : List Observation) (client : Nat) : List (Nat × Reply) :=
  log.filterMap fun entry =>
    match entry.event with
    | .call call =>
      if call.client = client then entry.result.reply.map (call.id, ·) else none
    | _ => none

inductive Replay (limits : Limits) : State → List Input → List Observation → State → Prop where
  | nil {s} : Replay limits s [] [] s
  | cons {s final event result events log} :
      TypedStep limits s (toTyped event) result → Replay limits result.after events log final →
      Replay limits s (event :: events) (⟨event, result⟩ :: log) final

abbrev Outcome := List Observation × State

/-- On failure, the event index refers to the supplied order, including clock
and sample positions. Frame admission failure is separate from schedule failure. -/
inductive Exclusion where
  | invalidFrames
  | invalidOrder
  | transition (eventIndex : Nat) (reason : Watch.Exclusion)
  deriving DecidableEq, Repr

def run (limits : Limits) (s : State) (index : Nat) : List Input → Except Exclusion Outcome
  | [] => .ok ([], s)
  | event :: events => do
    let result ← (Watch.runStep limits s (toTyped event)).mapError (.transition index)
    let (observations, final) ← run limits result.after (index + 1) events
    return (⟨event, result⟩ :: observations, final)

def runWire (limits : Limits) (s : Server) (clients : List ClientLog) (schedule : Schedule) :
    Except Exclusion Outcome := do
  let some history := decodeHistory limits clients | throw .invalidFrames
  let some order := Trace.scSchedule? history (schedule.filterMap call?) | throw .invalidOrder
  let some events := ClockedTransaction.Wire.tape schedule order | throw .invalidOrder
  run limits (.start s) 0 events

/-- The grammar fixes the raw input provenance. The order is checked against
the supplied indices, and the relational trace fixes every outcome. -/
def WireReplay (limits : Limits) (s : Server) (clients : List ClientLog)
    (schedule : Schedule) (log : List Observation) (final : State) : Prop :=
  ∃ history order events,
    Framed limits clients history ∧
    Trace.scSchedule? history (schedule.filterMap call?) = some order ∧
    events.filterMap call? = order ∧ events.map shape = schedule.map shape ∧
    Replay limits (.start s) events log final

end Silmaril.Servers.Redis.ClockedTransaction.Watch.Wire

end
