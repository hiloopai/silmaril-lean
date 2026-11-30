module

public import Silmaril.Servers.Redis.Defs

@[expose] public section

namespace Silmaril.Servers.Redis.Replication

/-- Plain GET and SET, and DEL with one key, over one logical database. -/
def Allowed : Command → Prop
  | .get _ | .set .. | .del _ [] => True
  | _ => False

/-- An applied write in the selected command profile. -/
inductive Effect where
  | set (key : Key) (value : Bytes)
  | del (key : Key)
  deriving DecidableEq, Repr

/-- Used with the exact core reply. GET and a missing-key DEL emit no effect.
Plain SET emits an effect even when it writes the same value. -/
def Effect.ofReply : Command → Reply → Option Effect
  | .set key value, .ok => some (.set key value)
  | .del key [], .integer 1 => some (.del key)
  | _, _ => none

def Effect.apply (store : Store) : Effect → Store
  | .set key value => store.write key (some (.string value))
  | .del key => store.write key none

def Effect.replay (store : Store) (effects : List Effect) : Store :=
  effects.foldl Effect.apply store

structure Config where
  primary : Store
  follower : Store
  log : List Effect
  /-- Number of applied effects, also the zero-based index of the next delivery.
  Redis byte offsets require a separate stream model. -/
  applied : Nat
  /-- Identity of the next completed call, shared across both sites. -/
  nextCall : Nat

/-- Static sites start from the same typed core store with no outstanding effects or calls. -/
def Config.init (store : Store) : Config :=
  ⟨store, store, [], 0, 0⟩

/-- Calls are atomic completed occurrences. Their list order places each reply before
the next call's invocation. Delivery is an internal event and carries a logical effect index. -/
inductive Event where
  | primary (op : State.Op Command Reply)
  | followerRead (id : Nat) (key : Key) (reply : Reply)
  | deliver (index : Nat)
  deriving DecidableEq, Repr

def primaryOps (history : List Event) : List (State.Op Command Reply) :=
  history.filterMap fun
    | .primary op => some op
    | _ => none

def primarySchedule (history : List Event) : List (Nat × Command) :=
  (primaryOps history).map fun op => (op.id, op.req)

def callIds (history : List Event) : List Nat :=
  history.filterMap fun
    | .primary op => some op.id
    | .followerRead id _ _ => some id
    | .deliver _ => none

inductive Step : Config → Event → Config → Prop where
  | primary {c : Config} {command : Command} (allowed : Allowed command) :
      Step c (.primary ⟨c.nextCall, command, (Redis.step c.primary command).1⟩)
        { c with
          primary := (Redis.step c.primary command).2
          log := c.log ++ (Effect.ofReply command (Redis.step c.primary command).1).toList
          nextCall := c.nextCall + 1 }
  | followerRead (c : Config) (key : Key) :
      Step c (.followerRead c.nextCall key (Redis.step c.follower (.get key)).1)
        { c with nextCall := c.nextCall + 1 }
  | deliver {c : Config} (pending : c.applied < c.log.length) :
      Step c (.deliver c.applied)
        { c with follower := c.log[c.applied].apply c.follower, applied := c.applied + 1 }

/-- A finite interleaving of completed primary calls, follower GETs, and ordered deliveries. -/
inductive Trace : Config → List Event → Config → Prop where
  | nil (c : Config) : Trace c [] c
  | cons {c next final : Config} {event : Event} {rest : List Event} :
      Step c event next → Trace next rest final → Trace c (event :: rest) final

def Admissible (initial : Store) (history : List Event) (final : Config) : Prop :=
  Trace (Config.init initial) history final

/-- A delivery-only schedule starting at a logical effect index. -/
def deliveries (start count : Nat) : List Event :=
  (List.range' start count).map Event.deliver

end Silmaril.Servers.Redis.Replication

end
