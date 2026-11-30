module

public import Silmaril.Servers.Redis.Defs
public import Silmaril.Servers.Redis.Data.Hash.Value

@[expose] public section

namespace Silmaril.Servers.Redis.Data

/-- An enumeration of the members of a stored set. Enumeration order is unobservable. -/
structure SetMembers where
  members : List Bytes
  nonempty : members ≠ []
  distinct : members.Nodup
  deriving DecidableEq, Repr

/-- Logical values in a single database. Stored collections are nonempty. -/
inductive Value where
  | string (bytes : Bytes)
  | list (head : Bytes) (tail : List Bytes)
  | hash (value : HashValue)
  | memberSet (value : SetMembers)
  deriving DecidableEq, Repr

abbrev Store := Key → Option Value

def Store.empty : Store := fun _ => none

def Store.write (store : Store) (key : Key) (value : Option Value) : Store :=
  fun k => if k = key then value else store k

def Store.setString (store : Store) (key : Key) (bytes : Bytes) : Store :=
  store.write key (some (.string bytes))

/-- Decoded command forms. Variadic arguments have a mandatory first element.
Numeric arguments denote mathematical integers before the handler's signed 64-bit check. -/
inductive Command where
  | get (key : Key)
  | set (key : Key) (value : Bytes)
  | del (key : Key) (more : List Key)
  | lpush (key : Key) (value : Bytes) (more : List Bytes)
  | lpop (key : Key)
  | append (key : Key) (suffix : Bytes)
  | strlen (key : Key)
  | getrange (key : Key) (start stop : Int)
  | setrange (key : Key) (offset : Int) (value : Bytes)
  | mget (key : Key) (more : List Key)
  | mset (key : Key) (value : Bytes) (more : List (Key × Bytes))
  deriving DecidableEq, Repr

inductive Error where
  | wrongType
  | invalidInteger
  | hashValueNotInteger
  | incrementOverflow
  | integerOutOfRange
  | offsetOutOfRange
  | stringTooLarge
  | noSuchKey
  | indexOutOfRange
  | signedMagnitudeOutOfRange
  | nonnegativeRequired
  | positiveCountRequired
  | zeroRank
  | invalidPositionCount
  | invalidMaxLen
  | setLimitOutOfRange
  deriving DecidableEq, Repr

/-- Logical reply, distinguishing a null scalar, a null array, and empty values. -/
inductive Reply where
  | ok
  | null
  | bulk (bytes : Bytes)
  | integer (value : Int)
  | array (items : List Reply)
  | nullArray
  deriving BEq, Repr

abbrev Response := Except Error Reply

/-- The handler-side setting used by Redis 8.12.0's string growth check.
The default is 512 MiB. The server accepts values from 1 MiB through LONG_MAX. -/
structure Limits where
  maxBulkLen : Nat := 512 * 1024 * 1024
  deriving DecidableEq, Repr

def Limits.Valid (limits : Limits) : Prop :=
  1024 * 1024 ≤ limits.maxBulkLen ∧ limits.maxBulkLen < 2 ^ 63

def Limits.default : Limits := {}

def Store.getString (store : Store) (key : Key) : Except Error (Option Bytes) :=
  match store key with
  | none => .ok none
  | some (.string bytes) => .ok (some bytes)
  | some _ => .error .wrongType

/-- Count successful logical removals in argument order. -/
def deleteKeys (store : Store) (keys : List Key) : Nat × Store :=
  keys.foldl (fun (count, current) key =>
    if (current key).isSome then (count + 1, current.write key none)
    else (count, current)) (0, store)

def checkInteger (value : Int) : Except Error Unit :=
  if value < -(2 ^ 63) || 2 ^ 63 ≤ value then .error .invalidInteger else .ok ()

def checkStringLength (limits : Limits) (length : Nat) : Except Error Unit :=
  if limits.maxBulkLen < length || 2 ^ 63 ≤ length then .error .stringTooLarge else .ok ()

/-- Inclusive byte indices. Redis checks reversed negative endpoints before clipping
either endpoint, and clips an end preceding the string to zero for a nonempty string. -/
def getRange (bytes : Bytes) (start stop : Int) : Bytes :=
  if start < 0 && stop < 0 && stop < start then []
  else
    let len : Int := bytes.length
    let resolve (index : Int) := if index < 0 then (len + index).toNat else index.toNat
    let first := resolve start
    let last := min (resolve stop) (bytes.length - 1)
    if last < first then [] else (bytes.drop first).take (last + 1 - first)

/-- Overwrite starting at the given byte offset, padding a gap with zero bytes. -/
def setRange (bytes : Bytes) (offset : Nat) (value : Bytes) : Bytes :=
  bytes.take offset ++ List.replicate (offset - bytes.length) 0 ++
    value ++ bytes.drop (offset + value.length)

/-- Data handlers for admitted standalone primary requests under an LP64 profile.
The environment supplies a single finite database without expiry, evictions or
resource failures, and admits command dispatch and byte arguments (including
transport size checks). Logical lengths and counts fit signed 64-bit replies.
An error carries no replacement store. -/
def execute (limits : Limits) (store : Store) : Command → Except Error (Reply × Store)
  | .get key => do
    let value ← store.getString key
    return (value.elim .null .bulk, store)
  | .set key value => .ok (.ok, store.setString key value)
  | .del key more =>
    let (count, next) := deleteKeys store (key :: more)
    .ok (.integer count, next)
  | .lpush key value more =>
    let push (tail : List Bytes) : Except Error (Reply × Store) :=
      let (head, tail) := more.foldl (fun (head, tail) next => (next, head :: tail)) (value, tail)
      .ok (.integer (tail.length + 1), store.write key (some (.list head tail)))
    match store key with
    | none => push []
    | some (.list head tail) => push (head :: tail)
    | some _ => .error .wrongType
  | .lpop key =>
    match store key with
    | none => .ok (.null, store)
    | some (.list head []) => .ok (.bulk head, store.write key none)
    | some (.list head (next :: tail)) =>
      .ok (.bulk head, store.write key (some (.list next tail)))
    | some _ => .error .wrongType
  | .append key suffix => do
    let old ← store.getString key
    let value ← match old with
      | none => pure suffix
      | some bytes => do
        checkStringLength limits (bytes.length + suffix.length)
        pure (bytes ++ suffix)
    return (.integer value.length, store.setString key value)
  | .strlen key => do
    let value ← store.getString key
    return (.integer (value.getD []).length, store)
  | .getrange key start stop => do
    checkInteger start
    checkInteger stop
    let value ← store.getString key
    return (.bulk (getRange (value.getD []) start stop), store)
  | .setrange key offset value => do
    checkInteger offset
    if offset < 0 then throw .offsetOutOfRange
    let old ← store.getString key
    let bytes := old.getD []
    if value.isEmpty then
      return (.integer bytes.length, store)
    let start := offset.toNat
    -- Redis checks the write extent, even if the old value is already larger.
    checkStringLength limits (start + value.length)
    let result := setRange bytes start value
    return (.integer result.length, store.setString key result)
  | .mget key more =>
    let read (k : Key) : Reply :=
      match store.getString k with
      | .ok (some bytes) => .bulk bytes
      | _ => .null
    .ok (.array ((key :: more).map read), store)
  | .mset key value more =>
    let next := more.foldl (fun current (k, v) => current.setString k v) (store.setString key value)
    .ok (.ok, next)

/-- Execute a command as one transition. Handler errors leave the logical store unchanged. -/
def step (limits : Limits) (store : Store) (command : Command) : Response × Store :=
  match execute limits store command with
  | .ok (reply, next) => (.ok reply, next)
  | .error reason => (.error reason, store)

/-- Deterministic commands induce a relation using the shared atomic-handler interface.
The same interface admits partial and nondeterministic handlers for later models. -/
def atomic (limits : Limits) : State.Atomic Store Command Response :=
  State.Atomic.ofFun (step limits)

abbrev Observation := List (State.Op Command Response) × Store

abbrev run (limits : Limits) := Redis.runSchedule (step limits)

end Silmaril.Servers.Redis.Data

end
