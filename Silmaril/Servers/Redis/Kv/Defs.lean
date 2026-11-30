module

public import Silmaril.Servers.Redis.Defs

@[expose] public section

namespace Silmaril.Servers.Redis.Kv

/-- Abstract byte-valued, single-key lookup, overwrite and removal. -/
abbrev Store := Key → Option Bytes

inductive Operation where
  | read (key : Key)
  | put (key : Key) (value : Bytes)
  | remove (key : Key)
  deriving DecidableEq, Repr

inductive Reply where
  | found (value : Option Bytes)
  | written
  | removed (existed : Bool)
  deriving DecidableEq, Repr

def step (store : Store) : Operation → Reply × Store
  | .read key => (.found (store key), store)
  | .put key value => (.written, fun k => if k = key then some value else store k)
  | .remove key => (.removed (store key).isSome, fun k => if k = key then none else store k)

def embed (store : Store) : Redis.Store := fun key => (store key).map Value.string

def Operation.command : Operation → Command
  | .read key => .get key
  | .put key value => .set key value
  | .remove key => .del key []

def Reply.encode : Reply → Redis.Reply
  | .found none => .null
  | .found (some value) => .bulk value
  | .written => .ok
  | .removed existed => .integer (if existed then 1 else 0)

abbrev run := runSchedule step

def encodeObservation (result : List (State.Op Operation Reply) × Store) : Observation :=
  (result.1.map fun op => ⟨op.id, op.req.command, op.resp.encode⟩, embed result.2)

end Silmaril.Servers.Redis.Kv

end
