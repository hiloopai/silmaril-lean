module

public import Silmaril.Servers.Redis.Data.Defs
public import Mathlib.Data.List.Dedup

@[expose] public section

namespace Silmaril.Servers.Redis.Data.Sets

/-- Decoded plain set forms. The first key or member is mandatory where shown.
For cardinality forms, key grouping has already consumed a valid numkeys.
LIMIT operands are in argument order, with zero denoting an uncapped count. -/
inductive Command where
  | sadd (key : Key) (member : Bytes) (more : List Bytes)
  | srem (key : Key) (member : Bytes) (more : List Bytes)
  | scard (key : Key)
  | sismember (key : Key) (member : Bytes)
  | smismember (key : Key) (member : Bytes) (more : List Bytes)
  | smove (source destination : Key) (member : Bytes)
  | smembers (key : Key)
  | sdiff (key : Key) (more : List Key)
  | sinter (key : Key) (more : List Key)
  | sunion (key : Key) (more : List Key)
  | sdiffstore (destination key : Key) (more : List Key)
  | sinterstore (destination key : Key) (more : List Key)
  | sunionstore (destination key : Key) (more : List Key)
  | sdiffcard (key : Key) (more : List Key) (limits : List Int)
  | sintercard (key : Key) (more : List Key) (limits : List Int)
  | sunioncard (key : Key) (more : List Key) (limits : List Int)
  | srandmember (key : Key) (count : Option Int)
  | spop (key : Key) (count : Option Int)
  deriving DecidableEq, Repr

/-- An unordered bulk collection represented in any enumeration. -/
def unorderedReply (expected choice : List Bytes) : Option Reply :=
  if expected.isPerm choice then some (.array (choice.map Reply.bulk)) else none

/-- A sample draws only live members. A negative count draws with replacement.
An omitted count requests one member. An empty source always yields an empty sample. -/
abbrev AdmissibleSample (members : List Bytes) (count : Option Int) (choice : List Bytes) : Prop :=
  let n := count.getD 1
  let size := if n < 0 && !members.isEmpty then n.natAbs else min n.toNat members.length
  choice.length = size ∧ choice ⊆ members ∧ (n < 0 ∨ choice.Nodup)

namespace Internal

def readMembers (store : Store) (key : Key) : Except Error (List Bytes) :=
  match store key with
  | none => .ok []
  | some (.memberSet value) => .ok value.members
  | some _ => .error .wrongType

def writeMembers (store : Store) (key : Key) (members : List Bytes) : Store :=
  let distinct := members.dedup
  if nonempty : distinct = [] then store.write key none
  else store.write key (some (.memberSet ⟨distinct, nonempty, List.nodup_dedup members⟩))

def memberBit (members : List Bytes) (member : Bytes) : Reply :=
  .integer (if members.contains member then 1 else 0)

inductive Operation where
  | diff | inter | union

def combine (op : Operation) (first : List Bytes) (rest : List (List Bytes)) :
    List Bytes :=
  match op with
  | .diff => first.filter fun member => !rest.any (·.contains member)
  | .inter => first.filter fun member => rest.all (·.contains member)
  | .union => (first ++ rest.flatten).dedup

def collect (store : Store) (op : Operation) (key : Key) (more : List Key) :
    Except Error (List Bytes) := do
  let first ← readMembers store key
  let rest ← more.mapM (readMembers store)
  return combine op first rest

def limitedCount (limits : List Int) : Except Error Nat :=
  if limits.any (fun n => n < 0 || 2 ^ 63 ≤ n) then .error .setLimitOutOfRange
  else .ok ((limits.getLast?).getD 0).toNat

def sample (store : Store) (key : Key) (members : List Bytes) (count : Option Int)
    (pop : Bool) (choice : List Bytes) : Option (Reply × Store) :=
  if AdmissibleSample members count choice then
    let reply := if count.isSome then .array (choice.map Reply.bulk) else choice.head?.elim .null .bulk
    let next := if pop && !choice.isEmpty then
      writeMembers store key (members.filter fun member => !choice.contains member)
      else store
    some (reply, next)
  else none

def execute (store : Store) (choice : List Bytes) (command : Command) :
    Except Error (Option (Reply × Store)) := do
  let read := readMembers store
  let observe (op : Operation) (key : Key) (more : List Key) := do
    let members ← collect store op key more
    return (unorderedReply members choice).map (·, store)
  let save (op : Operation) (dest key : Key) (more : List Key) := do
    let members ← collect store op key more
    return some (Reply.integer members.length, writeMembers store dest members)
  let count (op : Operation) (key : Key) (more : List Key) (limits : List Int) := do
    let limit ← limitedCount limits
    let members ← collect store op key more
    let size := if limit = 0 then members.length else min limit members.length
    return some (Reply.integer size, store)
  match command with
  | .sadd key member more =>
    let old ← read key
    let added := (member :: more).dedup.filter fun value => !old.contains value
    let next := if added.isEmpty then store else writeMembers store key (old ++ added)
    return some (.integer added.length, next)
  | .srem key member more =>
    let old ← read key
    let remaining := old.filter fun value => !(member :: more).contains value
    let removed := old.length - remaining.length
    let next := if removed = 0 then store else writeMembers store key remaining
    return some (.integer removed, next)
  | .scard key =>
    let members ← read key
    return some (.integer members.length, store)
  | .sismember key member =>
    let members ← read key
    return some (memberBit members member, store)
  | .smismember key member more =>
    let members ← read key
    return some (.array ((member :: more).map (memberBit members)), store)
  | .smove source destination member =>
    let old ← read source
    if old.isEmpty then return some (.integer 0, store)
    let dest ← read destination
    if !old.contains member then return some (.integer 0, store)
    if source = destination then return some (.integer 1, store)
    let next := writeMembers store source (old.filter (· != member))
    let next := if dest.contains member then next else writeMembers next destination (member :: dest)
    return some (.integer 1, next)
  | .smembers key => observe .union key []
  | .sdiff key more => observe .diff key more
  | .sinter key more => observe .inter key more
  | .sunion key more => observe .union key more
  | .sdiffstore destination key more => save .diff destination key more
  | .sinterstore destination key more => save .inter destination key more
  | .sunionstore destination key more => save .union destination key more
  | .sdiffcard key more limits => count .diff key more limits
  | .sintercard key more limits => count .inter key more limits
  | .sunioncard key more limits => count .union key more limits
  | .srandmember key count =>
    if let some n := count then
      checkInteger n
      if n = -(2 ^ 63) then throw .signedMagnitudeOutOfRange
    let members ← read key
    return sample store key members count false choice
  | .spop key count =>
    if let some n := count then
      if n < 0 || 2 ^ 63 ≤ n then throw .nonnegativeRequired
    let members ← read key
    return sample store key members count true choice

end Internal

/-- Check an enumeration or sample for an admitted standalone primary request.
A missing result denotes an inadmissible choice. Fixed replies and handler errors
are independent of the choice. Numeric operands denote canonical integer arguments
on LP64. The database is finite and expiry-free, and resource failures are excluded. -/
def stepWith (store : Store) (command : Command) (choice : List Bytes) :
    Option (Response × Store) :=
  match Internal.execute store choice command with
  | .ok result => result.map fun (reply, next) => (.ok reply, next)
  | .error reason => some (.error reason, store)

/-- Finite admissible choices specify a relational observation of unordered and
random replies. The relation includes no probabilities or encoding-specific ordering. -/
def atomic : State.Atomic Store Command Response :=
  fun store command reply next => ∃ choice, stepWith store command choice = some (reply, next)

end Silmaril.Servers.Redis.Data.Sets

end
