module

public import Silmaril.Servers.Redis.ClockedTransaction.Defs
public import Silmaril.Servers.Redis.SessionTransaction.Watch.Defs

/-!
# Key touches for clocked transaction handlers

The input is an already admitted B4 handler at its execution position. The
result retains B4's invocation, reply and next server, with an ordered list of
WATCH touches. Data touches use the issuer's selection at that position.
Each touch says whether the key is retained at the signal site, so a passive
deletion followed by a SET has two distinguishable touches even when the
handler ends with a retained value. A supplied time advance and the WATCH/EXEC
expiry test leave the retained map alone and emit no touches.

The admitted data handlers are plain GET, SET, APPEND, GETRANGE (including
SUBSTR), SETRANGE, variadic DEL, the four key expiry setters and queries,
and PERSIST. SELECT, PING, ECHO and B4's session and range pre-lookup errors are
effect-free. List and sorted-set handlers are excluded, including B4's
bad-score sentinel. Input inherits B4's LP64, configured DB, ordinary client,
string limit and signed TTL rounding premises, with nondecreasing snapshots.
This is a typed handler annotation with supplied samples. Queue control,
listener transitions, raw ingress, other mutation sources and refinement to
Redis C are future work.

## Redis 8.12.0 source audit

Redis OSS tag [8.12.0](https://github.com/redis/redis/tree/8.12.0) resolves to
`215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2`. The
[full source release](https://github.com/redis/redis/releases/download/8.12.0/redis-full-8.12.0.tar.gz)
has SHA-256 `e9d9fb3a6e62960f064f5281fcb42e99692d2c420701d151fbe4327ff57e30bd`,
matching `docs/projects/redis-c1/reference.json`.

* WATCH appends to the DB/key's watcher list and snapshots `keyIsExpired`
  without a deleting lookup. A duplicate DB/key keeps its first snapshot.
  A client already dirty for CAS receives OK without further registrations.
  [Registration](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/multi.c#L286-L340)
  [WATCH handler](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/multi.c#L497-L518)
* EXEC first requires MULTI, then checks retained watched keys at its outer
  snapshot, skipping registrations marked expired. This check does not remove
  keys. If both flags are set, dirty EXEC wins (EXECABORT) over dirty CAS (null
  array). Either abort discards the queue and watches without running slots.
  Success unregisters the issuer before executing any slots, preserving the
  outer snapshot through nested calls, and discards transaction state at exit.
  [Preflight](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/multi.c#L127-L169)
  [Expiry scan](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/multi.c#L374-L389)
  [FIFO](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/multi.c#L185-L257)
  [Snapshot](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/server.c#L1444-L1458)
* The pinned signal path is `keyModified(..., 1)` to `touchWatchedKey`.
  Delivery visits the watcher list in registration order. A stale registration
  seeing physical absence clears its expired bit and continues. If it sees a
  retained key instead, the loop breaks, including for later watchers.
  A regular registration sets dirty CAS and immediately unregisters all that
  client's keys. Preserve absence at each signal when extending the handler
  profile. The admitted paths visit overdue entries before writing them.
  [Signal](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/db.c#L1240-L1253)
  [Delivery](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/multi.c#L391-L437)
* Logical expiry and passive lookup use `deadline < now`. On the ordinary
  primary, a lookup reaching an overdue entry removes it and signals after
  removal. An overdue value is absent by the time a type check runs. Active sampling of a key with a deadline uses `deadline ≤ now`
  and the same deletion path. Equality remains visible to WATCH/EXEC and
  lookup, and is due for an active sample. An accepted expiry setter also
  deletes at equality, via its own DEL signal. Setter syntax and signed
  overflow checks precede lookup. A missing key or a failed guard has no
  setter signal. An accepted future deadline signals even if unchanged.
  PERSIST signals only on deadline removal. TTL queries can passively delete.
  [Passive cutoff and deletion](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/db.c#L3075-L3205)
  [Post-deletion signal](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/db.c#L3010-L3033)
  [Active cutoff](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/expire.c#L35-L54)
  [Immediate cutoff](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/expire.c#L668-L677)
  [Setter](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/expire.c#L742-L856)
  [Queries and PERSIST](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/expire.c#L882-L942)
* SET always signals after writing and clears the old TTL. Successful APPEND
  signals even for an empty suffix. SETRANGE signals on a successful nonempty
  payload, including an identical overwrite. A bad offset fails before lookup.
  A size error after lookup has no write signal and retains any earlier expiry
  deletion. WRONGTYPE on a live key has no signal. GET and GETRANGE have only
  lookup effects, with range integer parsing first. DEL visits argv from left
  to right, skips the explicit deletion after passive expiry, and signals only
  the first removal of a retained key. The legacy TimedWatch model groups DEL
  signals by kind. This interface follows the source's per-argument order.
  Outside this interface, LPUSH signals
  on success, LPOP on actual pop after any empty-list deletion, and ZREM once
  for a positive removal count after any empty-set deletion. ZSCORE, ZMSCORE
  and ZCOUNT have lookup effects only, with ZCOUNT parsing before lookup.
  [SET lookup and write](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/t_string.c#L95-L105)
  [SET signal](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/db.c#L810-L853)
  [GET](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/t_string.c#L462-L478)
  [Ranges](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/t_string.c#L581-L689)
  [APPEND](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/t_string.c#L1382-L1423)
  [DEL](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/db.c#L1467-L1489)
  [LPUSH](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/t_list.c#L484-L523)
  [LPOP](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/t_list.c#L794-L869)
  [ZREM](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/t_zset.c#L2344-L2388)
  [ZCOUNT](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/t_zset.c#L4313-L4327)
  [ZSCORE and ZMSCORE](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/t_zset.c#L4807-L4836)
* Arity is checked before the queue gate. Correct-arity WATCH runs immediately
  and errors inside MULTI without dirtying the queue. Correct-arity UNWATCH
  queues, while idle UNWATCH clears both registrations and dirty CAS. Either
  dirty flag suppresses storing new slots while QUEUED is still returned.
  EXEC and DISCARD without MULTI leave watches in place. Bad-arity EXEC
  discards even when idle. Bad-arity WATCH or UNWATCH marks an open queue dirty.
  These controls belong at the next tranche's B4 dispatch boundary, with
  UNWATCH retaining its original invocation when it becomes a slot.
  [Arity table](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/commands.def#L13828-L13832)
  [Arity dispatch](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/server.c#L4820-L4829)
  [Rejection](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/server.c#L4556-L4579)
  [Queue gate](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/server.c#L5124-L5137)
  [Queue and cleanup](https://github.com/redis/redis/blob/215f2e33da9dfb2e0783cdd3a7acd29f8f6e9dd2/src/multi.c#L34-L137)
-/

@[expose] public section

namespace Silmaril.Servers.Redis.ClockedTransaction.Effects

open Data (Limits)
open Data.ClockedStore (Database ValueCommand Response)
open ClockedSession (Server)
open SessionTransaction.Watch (WatchedKey)

inductive Kind where
  | passiveExpiry | activeExpiry | write | delete | deadlineSet | deadlineDelete | persist
  deriving DecidableEq, Repr

structure Effect where
  target : WatchedKey
  kind : Kind
  deriving DecidableEq, Repr

def Effect.retainedAfter (effect : Effect) : Bool :=
  match effect.kind with
  | .write | .deadlineSet | .persist => true
  | .passiveExpiry | .activeExpiry | .delete | .deadlineDelete => false

inductive Exclusion where
  | outsideProfile
  | missingDatabase (db : Nat)
  deriving DecidableEq, Repr

/-- Inspection of a retained deadline for WATCH registration or EXEC preflight. -/
def expired (before : Database) (key : Key) (check : Lifetime.ExpiryCheck) : Bool :=
  Lifetime.deadlineExpired (before.deadline key) check before.now

def passive (db : Nat) (before : Database) (key : Key) : List Effect :=
  if expired before key .lookup then [⟨⟨db, key⟩, .passiveExpiry⟩] else []

/-- Compare each key at its first visit. DEL can only remove entries, so
subsequent visits to that key cannot signal. The first-visit order is retained. -/
def deleteEffects (db : Nat) (before : Database) (keys : List Key) : List Effect :=
  keys.eraseDups.flatMap fun key =>
    if (before.entries key).isSome then
      [⟨⟨db, key⟩, if expired before key .lookup then .passiveExpiry else .delete⟩]
    else []

def valueEffects (db : Nat) (before : Database) (key : Key) (command : ValueCommand)
    (reply : Response) : Except Exclusion (List Effect) := do
  let writes ← match command with
    | .get | .getrange .. => .ok false
    | .set _ | .append _ => .ok reply.isOk
    | .setrange _ value => .ok (reply.isOk && !value.isEmpty)
    | .lpush .. | .lpop => .error .outsideProfile
  let cleanup := if command.reachesLookup then passive db before key else []
  return cleanup ++ if writes then [⟨⟨db, key⟩, .write⟩] else []

def expiryEffects (db : Nat) (before : Database) (key : Key)
    (reply : Response) (after : Database) : List Effect :=
  match reply with
  | .error _ => []
  | .ok (.integer 1) =>
    passive db before key ++
      [⟨⟨db, key⟩, if (after.entries key).isSome then .deadlineSet else .deadlineDelete⟩]
  | .ok _ => passive db before key

/-- Classify signals from a B1 handler and its actual result. A setter error
precedes lookup. Its success reply certifies the assignment, with retention
distinguishing the two success branches. Other effects are independent of the
post-state, including when lookup deleted an entry that SET then recreated. -/
def dataEffects (db : Nat) (before : Database) (command : Data.ClockedStore.Command)
    (reply : Response) (after : Database) : Except Exclusion (List Effect) :=
  match command with
  | .at key (.value command) => valueEffects db before key command reply
  | .at _ (.sorted _) => .error .outsideProfile
  | .at key (.query _) => .ok (passive db before key)
  | .at key .persist =>
    let cleanup := passive db before key
    match reply with
    | .ok (.integer 1) => .ok (cleanup ++ [⟨⟨db, key⟩, .persist⟩])
    | _ => .ok cleanup
  | .at key (.setExpiry ..) =>
    .ok (expiryEffects db before key reply after)
  | .del key more => .ok (deleteEffects db before (key :: more))

structure Result where
  slot : ExecutedSlot
  effects : List Effect

/-- Execute via B4 and annotate the one actual slot. Callers use this at an
idle handler invocation or an executing FIFO position, where the server
already reflects all earlier slots. Unsupported handlers return an exclusion
without a slot or an updated server. -/
def execute (limits : Limits) (s : Server) (origin : Invocation Handler) :
    Except Exclusion Result :=
  let (reply, next) := ClockedTransaction.execute limits s origin.client origin.command
  let effects : Except Exclusion (List Effect) := match origin.command with
    | .session (.session (.data command)) => do
      let db := (s.session.connections origin.client).db
      let some before := s.database db | throw (.missingDatabase db)
      let some after := next.database db | throw (.missingDatabase db)
      let .session (.session (.data dataReply)) := reply | throw .outsideProfile
      dataEffects db before command dataReply after
    | .invalidScoreBound => .error .outsideProfile
    | .invalidRangeInteger | .session (.handlerError _)
    | .session (.session (.select _)) | .session (.session (.ping _))
    | .session (.session (.echo _)) => .ok []
  effects.map fun events => ⟨⟨origin, reply, next⟩, events⟩

/-- A supplied active sample emits one touch exactly when it removes a due
retained entry. The same B3 sampling transition supplies the next server. -/
def sample (s : Server) (db : Nat) (key : Key) : Except Exclusion (List Effect × Server) :=
  match s.database db with
  | none => .error (.missingDatabase db)
  | some before =>
    let effects := if expired before key .active then [⟨⟨db, key⟩, .activeExpiry⟩] else []
    .ok (effects, s.sample db key)

end Silmaril.Servers.Redis.ClockedTransaction.Effects

end
