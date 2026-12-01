module

public import Silmaril.Servers.Redis.ClockedTransaction.Effects.Defs

/-!
# Typed clocked WATCH lifecycle

The profile is B4's standalone primary with fixed ordinary live clients and
configured DBs. It inherits the admitted typed B4 ingress, LP64 integer and
string limits, and signed TTL rounding premises from Effects. WATCH takes
a nonempty argv tail checked against the B2/B4 argument cap (2147483647
including the name) and per-argument `limits.maxBulkLen`. The supplied snapshots
are nondecreasing signed-64-bit milliseconds. Samples target configured DBs.
Normal use starts with `State.start`. Seeded FIFOs must belong to their queue's
client. Seeded listeners require unique client/DB/key links on configured DBs.
Executed data and actual WATCH registration require a configured selection.
SELECT errors are B4 handler replies and leave the selection intact.
The typed command-table rejections are supplied outcomes of the B4 arity/lookup
gate and the two WATCH control arity checks.

List and sorted-set handlers (including B4's bad-score sentinel), other SET
forms and other commands are deferred. An unsupported typed handler is rejected
at admission even when Redis would only queue it or suppress storing it. An
excluded slot in an externally seeded FIFO yields no result for the whole EXEC.
Framing, supplied schedules with wire replay, general ingress, automatic
expiry scheduling, cluster, eviction, disconnect, bulk DB invalidation and C
refinement are outside this interface.

## Source audit

Source is Redis OSS 8.12.0, commit
`215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2`. See Effects for signal sites and the
release hash. The model stores one ordered list whose client and DB/key
projections are the two source list orders.

* WATCH appends both links, skips a duplicate client/DB/key before calling
  `keyIsExpired`, and suppresses registration on dirty CAS. Removal unlinks
  without permuting survivors. A later WATCH appends at the current tail.
  [Registration and removal](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/multi.c#L286-L371)
  · [Tail insertion and unlink](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/adlist.c#L123-L190)
* The iterator saves the next node before processing the current one. Unwatching
  the current client removes its unique node on this key and its nodes on other
  keys. No later node of this key belongs to that client. Each subsequent signal
  sees those removals, even within one handler or EXEC. A stale registration
  seeing retained data breaks the entire walk. Seeing absence clears its stale
  bit and continues. The retained-stale branch describes the delivery interface.
  Covered writers that reach an overdue key remove it before any write signal.
  The separate bulk-DB dict iterator has a different removal constraint and is
  excluded.
  [Iterator](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/adlist.c#L233-L242)
  · [Delivery](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/multi.c#L391-L437)
  · [Bulk iterator](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/multi.c#L449-L494)
* EXEC inspects non-stale registrations at the outer snapshot, without deleting.
  Dirty EXEC wins over dirty CAS. A successful EXEC unregisters before running
  its FIFO. Idle EXEC and DISCARD leave watches alone, while the bad-arity EXEC
  rejection discards unconditionally. Correct-arity WATCH is immediate, while
  UNWATCH goes through the queue gate. Either dirty flag suppresses slot storage.
  [Cleanup and precedence](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/multi.c#L34-L169)
  · [Expiry inspection and watch controls](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/multi.c#L374-L518)
  · [Arity rejection](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/server.c#L4556-L4579)
  · [Queue gate](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/server.c#L5124-L5137)
-/

@[expose] public section

namespace Silmaril.Servers.Redis.ClockedTransaction.Watch

open Data (Limits)
open ClockedSession (Server)
open SessionTransaction.Watch (WatchedKey Control)
open Effects (Effect)
open Transaction.Dispatch (stepWith)

structure Registration where
  client : Nat
  target : WatchedKey
  stale : Bool
  deriving DecidableEq, Repr

structure Listeners where
  entries : List Registration
  dirty : Nat → Bool

def Listeners.Unique (w : Listeners) : Prop :=
  (w.entries.map fun r => (r.client, r.target)).Nodup

def Listeners.empty : Listeners := ⟨[], fun _ => false⟩

def Listeners.forClient (w : Listeners) (client : Nat) : List Registration :=
  w.entries.filter (·.client == client)

def Listeners.forKey (w : Listeners) (target : WatchedKey) : List Registration :=
  w.entries.filter (·.target == target)

def Listeners.add (w : Listeners) (r : Registration) : Listeners :=
  if w.dirty r.client || (w.forKey r.target).any (·.client == r.client) then w
  else { w with entries := w.entries ++ [r] }

def Listeners.clear (w : Listeners) (client : Nat) : Listeners :=
  ⟨w.entries.filter (·.client != client), fun id => if id = client then false else w.dirty id⟩

def expired (s : Server) (target : WatchedKey) : Bool :=
  (s.database target.db).any fun db => Effects.expired db target.key .lookup

def Listeners.newlyExpired (w : Listeners) (s : Server) (client : Nat) : Bool :=
  (w.forClient client).any fun r => !r.stale && expired s r.target

/-- A retained touch stops before the first stale watcher. Every non-stale
watcher visited by the source loop is invalidated in this order. -/
def Listeners.invalidated (w : Listeners) (e : Effect) : List Nat :=
  (((w.forKey e.target).takeWhile fun r => !(e.retainedAfter && r.stale)).filter
    fun r => !r.stale).map Registration.client

def Listeners.deliver (w : Listeners) (e : Effect) : Listeners :=
  let invalid := w.invalidated e
  let survivors := w.entries.filter fun r => !invalid.contains r.client
  ⟨survivors.map fun r =>
    if !e.retainedAfter && r.target == e.target then { r with stale := false } else r,
   fun client => invalid.contains client || w.dirty client⟩

def Listeners.deliverAll (w : Listeners) (effects : List Effect) : Listeners :=
  effects.foldl Listeners.deliver w

inductive Queued where
  | handler (handler : ClockedTransaction.Handler)
  | unwatch
  deriving DecidableEq, Repr

/-- UNWATCH has a logical OK reply and keeps its own slot tag. -/
inductive SlotReply where
  | handler (reply : HandlerReply)
  | unwatch
  deriving Repr

inductive Rejection where
  | transaction (reason : ClockedTransaction.Rejection)
  | wrongArity (control : Control)
  deriving DecidableEq, Repr

def Rejection.aborts : Rejection → Bool
  | .transaction reason => reason.aborts
  | .wrongArity _ => false

inductive Action where
  | transaction (action : ClockedTransaction.Action)
  | watch (key : Key) (more : List Key)
  | unwatch
  | wrongArity (control : Control)
  deriving DecidableEq, Repr

inductive Reply where
  | dispatch (reply : Transaction.Dispatch.Response SlotReply Rejection)
  | watchInsideMulti
  | nullExec
  deriving Repr

abbrev Queue := Transaction.Dispatch.Queue (Invocation Queued)
abbrev Request := Transaction.Dispatch.Request (Invocation Queued) Rejection
abbrev Input := ClockedSession.Event (Invocation Action)

structure State where
  server : Server
  queues : Nat → Queue
  listeners : Listeners

def State.start (server : Server) : State := ⟨server, fun _ => .idle, .empty⟩

def State.setQueue (s : State) (client : Nat) (queue : Queue) : State :=
  { s with queues := fun id => if id = client then queue else s.queues id }

def State.clear (s : State) (client : Nat) : State :=
  { s with listeners := s.listeners.clear client }

def State.signal (s : State) (after : Server) (effects : List Effect) : State :=
  { s with server := after, listeners := s.listeners.deliverAll effects }

inductive Exclusion where
  | effect (reason : Effects.Exclusion)
  | watchBounds
  | backwardsClock
  | foreignOrigin (expected actual : Nat)
  deriving DecidableEq, Repr

/-- Admit before the queue gate, even if a dirty transaction would drop the slot. -/
def supported : ClockedTransaction.Handler → Bool
  | .invalidScoreBound
  | .session (.session (.data (.at _ (.sorted _))))
  | .session (.session (.data (.at _ (.value (.lpush ..)))))
  | .session (.session (.data (.at _ (.value .lpop)))) => false
  | _ => true

structure ExecutedSlot where
  origin : Invocation Queued
  reply : SlotReply
  after : Server
  effects : List Effect

def runSlot (limits : Limits) (s : State) (origin : Invocation Queued) :
    Except Exclusion (ExecutedSlot × State) := do
  match origin.command with
  | .unwatch =>
    return (⟨origin, .unwatch, s.server, []⟩, s.clear origin.client)
  | .handler handler =>
    let result ← (Effects.execute limits s.server (origin.map fun _ => handler)).mapError .effect
    return (⟨origin, .handler result.slot.reply, result.slot.after, result.effects⟩,
      s.signal result.slot.after result.effects)

def runBatch (limits : Limits) (client : Nat) (s : State) :
    History Queued → Except Exclusion (List ExecutedSlot × State)
  | [] => .ok ([], s)
  | origin :: fifo => do
    if origin.client != client then throw (.foreignOrigin client origin.client)
    let (slot, next) ← runSlot limits s origin
    let (slots, final) ← runBatch limits client next fifo
    return (slot :: slots, final)

def liftRequest (call : Invocation ClockedTransaction.Action) : Request :=
  match ClockedTransaction.toRequest call with
  | .command origin => .command (origin.map .handler)
  | .multi => .multi
  | .exec => .exec
  | .discard => .discard
  | .rejected reason => .rejected (.transaction reason)

def closesWatchScope (queue : Queue) (request : Request) : Bool :=
  match request, queue with
  | .exec, .multi .. | .discard, .multi .. => true
  | .rejected reason, _ => reason.aborts
  | _, _ => false

structure Result where
  reply : Option Reply
  slots : List ExecutedSlot
  effects : List Effect
  after : State

/-- The shared B4 dispatcher resolves queueing and extracts the FIFO. Handler
execution is separate so an exclusion cannot return a partial state or reply. -/
def finish (limits : Limits) (s : State) (client : Nat)
    (plan : Transaction.Dispatch.Response (Invocation Queued) Rejection) :
    Except Exclusion Result := do
  match plan with
  | .immediate origin =>
    let (slot, next) ← runSlot limits s origin
    return ⟨some (.dispatch (.immediate slot.reply)), [], slot.effects, next⟩
  | .exec fifo =>
    let (slots, next) ← runBatch limits client s fifo
    return ⟨some (.dispatch (.exec (slots.map ExecutedSlot.reply))), slots,
      slots.flatMap ExecutedSlot.effects, next⟩
  | .ok => return ⟨some (.dispatch .ok), [], [], s⟩
  | .queued => return ⟨some (.dispatch .queued), [], [], s⟩
  | .error reason => return ⟨some (.dispatch (.error reason)), [], [], s⟩

/-- Internal dispatch for already admitted controls and queue entries. -/
def dispatchEntries (limits : Limits) (s : State) (client : Nat) (request : Request) :
    Except Exclusion Result :=
  let queue := s.queues client
  let start := if closesWatchScope queue request then s.clear client else s
  let ordinary := fun () =>
    let (plan, nextQueue, _) := stepWith (fun _ origin => (origin, ()))
      (fun _ fifo => (fifo, ())) Rejection.aborts () queue request
    finish limits (start.setQueue client nextQueue) client plan
  match request, queue with
  | .exec, .multi _ dirty =>
    let watchAbort := s.listeners.newlyExpired s.server client || s.listeners.dirty client
    if !dirty && watchAbort then
      .ok ⟨some .nullExec, [], [], start.setQueue client .idle⟩
    else ordinary ()
  | .command _, .multi .. =>
    if s.listeners.dirty client then .ok ⟨some (.dispatch .queued), [], [], s⟩
    else ordinary ()
  | _, _ => ordinary ()

def dispatch (limits : Limits) (s : State) (call : Invocation Action) :
    Except Exclusion Result := do
  let client := call.client
  match call.command with
  | .watch key more =>
    if ¬ ClockedArgv.Fits limits (ListArgv.ascii "WATCH" :: key :: more) then throw .watchBounds
    match s.queues client with
    | .multi .. => return ⟨some .watchInsideMulti, [], [], s⟩
    | .idle =>
      if s.listeners.dirty client then return ⟨some (.dispatch .ok), [], [], s⟩
      let db := (s.server.session.connections client).db
      let some before := s.server.database db | throw (.effect (.missingDatabase db))
      let listeners := (key :: more).foldl (fun w k => w.add ⟨client, ⟨db, k⟩,
        Effects.expired before k .lookup⟩) s.listeners
      return ⟨some (.dispatch .ok), [], [], { s with listeners }⟩
  | .unwatch => dispatchEntries limits s client (.command (call.map fun _ => .unwatch))
  | .wrongArity control => dispatchEntries limits s client (.rejected (.wrongArity control))
  | .transaction action =>
    if let .command handler := action then
      if !supported handler then throw (.effect .outsideProfile)
    dispatchEntries limits s client (liftRequest (call.map fun _ => action))

/-- Typed outer transition. Only EXEC contributes FIFO slots. The touch list
also includes immediate handler and supplied sample touches. -/
def runStep (limits : Limits) (s : State) : Input → Except Exclusion Result
  | .call call => dispatch limits s call
  | .advance now =>
    if s.server.now.val ≤ now.val then
      .ok ⟨none, [], [], { s with server := { s.server with now } }⟩
    else .error .backwardsClock
  | .sample db key => do
    let (effects, next) ← (Effects.sample s.server db key).mapError .effect
    return ⟨none, [], effects, s.signal next effects⟩

end Silmaril.Servers.Redis.ClockedTransaction.Watch

end
