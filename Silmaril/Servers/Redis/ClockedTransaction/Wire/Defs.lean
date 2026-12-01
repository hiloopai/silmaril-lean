module

public import Silmaril.Servers.Redis.ClockedTransaction.Defs

/-!
The bounded frame grammar is the existing inline line grammar and canonical
positive RESP2 array of bulk strings. There is one completed nonempty argv per
slot. Inline wire prefixes are capped at 64 KiB. RESP2 arity and decoded argv
count are capped at INT_MAX, with each argument capped by the supplied bulk
limit. An empty inline line (or a nonpositive array count) can be consumed by
Redis without dispatch. Incomplete input, framing outside this grammar, and
parser errors or connection closure are outside replay. Command names in scope
are ASCII tokens; in particular there is no route for Redis's POST/HOST: close
path or binary lookalikes. A model exclusion carries no inferred Redis reply.

Comparing a tape with Redis assumes authenticated, ordinary standalone primary
clients, a well-formed initial server, a configured protocol bulk limit satisfying
`Limits.Valid`, and the B2/B3 LP64 value and
signed TTL/EXPIRETIME rounding premises. At every receive, the actual buffered
query bytes plus the argv bytes still stored in MULTI must fit the configured
client query-buffer limit, including bytes for frames read ahead. This gate
cannot be reconstructed from completed frame order. Redis's default limit is
1 GiB, and its default protocol bulk limit is 512 MiB. Each pending queue must
fit a C int, with successful allocations. Excluded operational gates include
ACL changes or denials, client pause, loading, OOM/eviction, persistence or
replica write gates, cluster, subscription, and module filters or callbacks.
Samples and advances are supplied. WATCH, arbitrary command lookup, protocol
recovery, and command forms outside the classifier are outside this model.

[Pinned parser and receive gate](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/networking.c#L3243-L3527)
[Pinned buffered and queued byte check](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/networking.c#L4172-L4188)
[Pinned dispatch precedence](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/server.c#L4802-L4829)
[Pinned queue and EXEC](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/multi.c#L35-L157)
-/

@[expose] public section

namespace Silmaril.Servers.Redis.ClockedTransaction.Wire

open Data (Limits)
open ClockedSession (Server)
open ClockedSession.Wire (call? shape Schedule)
open ListArgv (ascii)

inductive Exclusion where
  | emptyArgv
  | argvBounds
  | outsideProfile
  deriving DecidableEq, Repr

/-- The actual command-table arities of the B2 data names in Redis 8.12.0.
Positive entries are exact. Negative entries are minima. Optional SET and
counted LPOP forms can pass this check while remaining outside this profile. -/
def dataArity (name : Bytes) : Option Int :=
  ([("GET", 2), ("SET", -3), ("DEL", -2), ("LPUSH", -3), ("LPOP", -2),
    ("EXPIRE", -3), ("EXPIREAT", -3), ("PEXPIRE", -3), ("PEXPIREAT", -3),
    ("TTL", 2), ("PTTL", 2), ("EXPIRETIME", 2), ("PEXPIRETIME", 2), ("PERSIST", 2),
    ("APPEND", 3), ("GETRANGE", 4), ("SUBSTR", 4), ("SETRANGE", 4),
    ("ZSCORE", 3), ("ZMSCORE", -3), ("ZCOUNT", 4), ("ZREM", -3)] : List (String × Int)).findSome?
    fun (word, arity) => if name = ascii word then some arity else none

def wrongArity (arity : Int) (argc : Nat) : Bool :=
  if arity < 0 then decide ((argc : Int) < -arity) else decide ((argc : Int) ≠ arity)

/-- A single pinned, absent ASCII token provides a bounded unknown-command
case. Unclassified names could name live commands and are excluded. -/
def unknownToken : Bytes := ascii "SILMARIL-B4-NO-SUCH-COMMAND"

/-- Range integer parsing and the selected bad ZCOUNT endpoints fail before
lookup. Broader floating-point spellings stay outside the bounded classifier. -/
def badScoreBound (word : Bytes) : Bool :=
  foldName word == ascii "BAD" || foldName word == ascii "(BAD"

def classifyDataFailure (name : Bytes) (args : List Bytes) : Except Exclusion Action := do
  let some arity := dataArity name | throw .outsideProfile
  if wrongArity arity (args.length + 1) then
    return .rejected (.dataWrongArity name)
  match args with
  | [_, first, last] =>
    if (name == ascii "GETRANGE" || name == ascii "SUBSTR") &&
        ((Lifetime.parseMilliseconds first).isNone || (Lifetime.parseMilliseconds last).isNone) then
      return .command .invalidRangeInteger
    if name == ascii "SETRANGE" && (Lifetime.parseMilliseconds first).isNone then
      return .command .invalidRangeInteger
    if name == ascii "ZCOUNT" && (badScoreBound first || badScoreBound last) then
      return .command .invalidScoreBound
    throw .outsideProfile
  | _ => throw .outsideProfile

def classifyAdditional (name : Bytes) (args : List Bytes) : Except Exclusion Action :=
  if name = ascii "MULTI" then
    .ok (if args.isEmpty then .multi else .rejected (.session (.transaction (.wrongArity .multi))))
  else if name = ascii "EXEC" then
    .ok (if args.isEmpty then .exec else .rejected (.session (.transaction (.wrongArity .exec))))
  else if name = ascii "DISCARD" then
    .ok (if args.isEmpty then .discard else .rejected (.session (.transaction (.wrongArity .discard))))
  else if name = unknownToken then
    .ok (.rejected (.session (.transaction .unknownCommand)))
  else classifyDataFailure name args

/-- Return a handler admission, transaction control, or dispatch rejection
only for an argv in the bounded profile. B3's admitted handlers are reused. -/
def decode (limits : Limits) (argv : List Bytes) : Except Exclusion Action :=
  match ClockedSession.Wire.decode limits argv with
  | .ok request => .ok (.command (.session request))
  | .error (.inr reason) => .ok (.rejected (.session reason))
  | .error (.inl .limits) => .error .argvBounds
  | .error (.inl _) =>
    match argv with
    | [] => .error .emptyArgv
    | word :: args => classifyAdditional (foldName word) args

/-- Frame parser failures and bounded argv exclusions occupy separate layers.
Dispatch rejections occur in successful results at this layer. -/
abbrev decodeFrame (limits : Limits) :=
  WireHistory.decodeFrameWithAt limits.maxBulkLen (decode limits)

def Parses (limits : Limits) (argv : List Bytes) (action : Action) : Prop :=
  (∃ request, ClockedSession.Wire.Parses limits argv request ∧ action = .command (.session request)) ∨
  (∃ reason, ClockedSession.Wire.decode limits argv = .error (.inr reason) ∧
    action = .rejected (.session reason)) ∨
  (∃ reason word args, argv = word :: args ∧ reason ≠ ClockedArgv.Error.limits ∧
    ClockedSession.Wire.decode limits argv = .error (.inl reason) ∧
    classifyAdditional (foldName word) args = .ok action)

abbrev ClientLog := WireHistory.ClientLog
abbrev Decodes (limits : Limits) :=
  WireHistory.DecodesWithAt limits.maxBulkLen (Parses limits)

def decodeClientWith {Req : Type} (decode : Nat → Bytes → List WireHistory.Slot → Option (History Req))
    (log : ClientLog) : Option (History Req) :=
  if log.slots.Pairwise (fun a b => a.invoked < b.invoked ∧ a.returned < b.returned) then
    decode log.client log.bytes log.slots
  else none

def decodeHistoryWith {Req : Type}
    (decode : Nat → Bytes → List WireHistory.Slot → Option (History Req))
    (clients : List ClientLog) : Option (History Req) :=
  if (clients.map WireHistory.ClientLog.client).Nodup then
    (clients.mapM (decodeClientWith decode)).map List.flatten
  else none

abbrev decodeClient (limits : Limits) :=
  decodeClientWith (WireHistory.decodeLogWithAt limits.maxBulkLen (decode limits))

abbrev decodeHistory (limits : Limits) :=
  decodeHistoryWith (WireHistory.decodeLogWithAt limits.maxBulkLen (decode limits))

/-- Frame bytes and occurrence metadata must be exhausted per client. The
supplied execution order separately validates global IDs and event positions. -/
def FramedWith {Req : Type}
    (decodes : Nat → Bytes → List WireHistory.Slot → History Req → Prop)
    (clients : List ClientLog) (history : History Req) : Prop :=
  (clients.map WireHistory.ClientLog.client).Nodup ∧ ∃ logs,
    List.Forall₂ (fun log calls =>
      log.slots.Pairwise (fun a b => a.invoked < b.invoked ∧ a.returned < b.returned) ∧
      decodes log.client log.bytes log.slots calls) clients logs ∧ history = logs.flatten

abbrev Framed (limits : Limits) := FramedWith (Decodes limits)

/-- Fill the call positions of a supplied tape, preserving all advances and
samples at their original positions. -/
def tape {Req : Type} : Schedule → History Req → Option (List (ClockedSession.Event (Invocation Req)))
  | [], [] => some []
  | .call _ :: events, call :: calls => (tape events calls).map (ClockedSession.Event.call call :: ·)
  | .advance now :: events, calls => (tape events calls).map (ClockedSession.Event.advance now :: ·)
  | .sample db key :: events, calls => (tape events calls).map (ClockedSession.Event.sample db key :: ·)
  | _, _ => none

/-- Each call choice is a zero-based index into the remaining framed history. -/
def runWire (limits : Limits) (s : Server) (clients : List ClientLog)
    (schedule : Schedule) : Option Outcome := do
  let history ← decodeHistory limits clients
  let order ← Trace.scSchedule? history (schedule.filterMap call?)
  let events ← tape schedule order
  run limits (.start s) events

/-- Framed replay in the supplied order, with the same clock and sample positions. -/
def WireReplay (limits : Limits) (s : Server) (clients : List ClientLog)
    (schedule : Schedule) (observations : List Observation) (final : State) : Prop :=
  ∃ history order events,
    Framed limits clients history ∧
    Trace.scSchedule? history (schedule.filterMap call?) = some order ∧
    events.filterMap call? = order ∧ events.map shape = schedule.map shape ∧
    Replay limits (.start s) events observations final

end Silmaril.Servers.Redis.ClockedTransaction.Wire

end
