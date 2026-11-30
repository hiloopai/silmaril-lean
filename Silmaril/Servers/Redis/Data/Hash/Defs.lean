module

public import Silmaril.Servers.Redis.Data.Defs

public section

namespace Silmaril.Servers.Redis.Data.Hash

abbrev Field := Bytes × Bytes

/-- Variadic field arguments have a mandatory first field or binding.
Numeric arguments retain their bytes for the handler's signed 64-bit parser. -/
inductive Command where
  | hset (key : Key) (first : Field) (more : List Field)
  | hmset (key : Key) (first : Field) (more : List Field)
  | hsetnx (key : Key) (field value : Bytes)
  | hget (key : Key) (field : Bytes)
  | hmget (key : Key) (field : Bytes) (more : List Bytes)
  | hexists (key : Key) (field : Bytes)
  | hdel (key : Key) (field : Bytes) (more : List Bytes)
  | hlen (key : Key)
  | hstrlen (key : Key) (field : Bytes)
  | hgetall (key : Key)
  | hkeys (key : Key)
  | hvals (key : Key)
  | hincrby (key : Key) (field increment : Bytes)
  | hrandfield (key : Key)
  | hrandfieldCount (key : Key) (count : Bytes) (withValues : Bool)
  deriving DecidableEq, Repr

inductive Projection where
  | fields
  | values
  | pairs
  deriving DecidableEq, Repr

/-- Pair observations use the flat field/value shape of RESP2. -/
@[expose] def Projection.reply (view : Projection) (entries : List Field) : Reply :=
  .array <| entries.flatMap fun (field, value) =>
    match view with
    | .fields => [.bulk field]
    | .values => [.bulk value]
    | .pairs => [.bulk field, .bulk value]

inductive ReplySpec where
  | exact (reply : Reply)
  | permutation (entries : List Field) (view : Projection)
  | randomField (entries : List Field)
  | sample (entries : List Field) (count : Nat) (withReplacement : Bool) (view : Projection)
  deriving Repr

/-- Enumeration and sampling constrain the returned bindings, without retaining
physical iteration order across calls or claiming a distribution of outcomes. -/
@[expose] def ReplySpec.Allows (spec : ReplySpec) (reply : Reply) : Prop :=
  match spec with
  | .exact expected => reply = expected
  | .permutation entries view =>
    ∃ order : List Field, order.Perm entries ∧ reply = view.reply order
  | .randomField entries =>
    ∃ entry ∈ entries, reply = .bulk entry.1
  | .sample entries count withReplacement view =>
    ∃ draws : List Field, draws.length = count ∧ (∀ entry ∈ draws, entry ∈ entries) ∧
      (withReplacement = false → (draws.map Prod.fst).Nodup) ∧ reply = view.reply draws

private def lookup (store : Store) (key : Key) : Except Error (Option HashValue) :=
  match store key with
  | none => .ok none
  | some (.hash hash) => .ok (some hash)
  | some _ => .error .wrongType

private def entries (hash : Option HashValue) : List Field :=
  (hash.map HashValue.entries).getD []

private theorem entries_distinct (hash : Option HashValue) :
    (entries hash).Pairwise (fun a b => a.1 ≠ b.1) := by
  cases hash with
  | none => exact .nil
  | some hash => exact hash.distinct

private def getField (fields : List Field) (field : Bytes) : Option Bytes :=
  (fields.find? fun entry => entry.1 == field).map Prod.snd

private def putField (hash : Option HashValue) (entry : Field) : HashValue :=
  let keep : Field → Bool := fun old => decide (entry.1 ≠ old.1)
  { entries := entry :: (entries hash).filter keep
    nonempty := List.cons_ne_nil _ _
    distinct := List.pairwise_cons.mpr
      ⟨fun _ h => of_decide_eq_true (List.mem_filter.mp h).2, (entries_distinct hash).filter keep⟩ }

private def setFields (hash : Option HashValue) (first : Field) (more : List Field) : HashValue :=
  more.foldl (fun current entry => putField (some current) entry) (putField hash first)

private def writeHash (store : Store) (key : Key) (hash : HashValue) : Store :=
  store.write key (some (.hash hash))

private def deleteFields (store : Store) (key : Key) (hash : Option HashValue)
    (fields : List Bytes) : ReplySpec × Store :=
  let keep : Field → Bool := fun entry => !fields.contains entry.1
  let remaining := (entries hash).filter keep
  let count := (entries hash).length - remaining.length
  let next :=
    if count = 0 then store
    else if empty : remaining = [] then store.write key none
    else writeHash store key ⟨remaining, empty, (entries_distinct hash).filter keep⟩
  (.exact (.integer count), next)

private def integerBytes (value : Int) : Bytes := (toString value).toUTF8.data.toList

private def positiveDecimal : Bytes → Option Nat
  | [] => none
  | first :: rest =>
    if first < 49 || 57 < first then none
    else rest.foldlM (fun value digit =>
      if digit < 48 || 57 < digit then none else some (10 * value + (digit.toNat - 48)))
      (first.toNat - 48)

/-- Redis's string2ll accepts canonical decimal bytes in signed 64-bit range. -/
private def parseInteger (bytes : Bytes) (error : Error) : Except Error Int := do
  if bytes.length > 20 then throw error
  let parsed : Option Int := match bytes with
    | [48] => some 0
    | 45 :: rest => (positiveDecimal rest).map fun magnitude => -(Int.ofNat magnitude)
    | _ => (positiveDecimal bytes).map Int.ofNat
  let some value := parsed | throw error
  if (checkInteger value).isOk then return value else throw error

private def incrementField (store : Store) (key : Key) (field increment : Bytes) :
    Except Error (ReplySpec × Store) := do
  let incr ← parseInteger increment .invalidInteger
  let hash ← lookup store key
  let old ← match getField (entries hash) field with
    | none => pure 0
    | some value => parseInteger value .hashValueNotInteger
  let value := old + incr
  if !(checkInteger value).isOk then throw .incrementOverflow
  return (.exact (.integer value), writeHash store key (putField hash (field, integerBytes value)))

private def sampleFields (store : Store) (key : Key) (count : Bytes) (withValues : Bool) :
    Except Error (ReplySpec × Store) := do
  let count ← parseInteger count .invalidInteger
  let maxCount : Int := 2 ^ 63 - 1
  if count < -maxCount then throw .signedMagnitudeOutOfRange
  if withValues && count.natAbs > (maxCount / 2).toNat then throw .integerOutOfRange
  let hash ← lookup store key
  let fields := entries hash
  if fields.isEmpty || count == 0 then return (.exact (.array []), store)
  let size := if count < 0 then count.natAbs else min count.natAbs fields.length
  let view := if withValues then .pairs else .fields
  return (.sample fields size (count < 0) view, store)

private def readHash (store : Store) (key : Key) (read : List Field → ReplySpec) :
    Except Error (ReplySpec × Store) := do
  let hash ← lookup store key
  return (read (entries hash), store)

private def fieldReply (fields : List Field) (field : Bytes) : Reply :=
  (getField fields field).elim .null .bulk

/-- Local handlers for admitted standalone primary commands in a finite
expiry-free LP64 database. Allocation, dispatch and transport are assumed to
succeed, and counts and sizes fit the handler's representations. -/
def execute (store : Store) : Command → Except Error (ReplySpec × Store)
  | .hset key first more => do
    let hash ← lookup store key
    let updated := setFields hash first more
    let added := updated.entries.length - (entries hash).length
    return (.exact (.integer added), writeHash store key updated)
  | .hmset key first more => do
    let hash ← lookup store key
    return (.exact .ok, writeHash store key (setFields hash first more))
  | .hsetnx key field value => do
    let hash ← lookup store key
    if (getField (entries hash) field).isSome then return (.exact (.integer 0), store)
    return (.exact (.integer 1), writeHash store key (putField hash (field, value)))
  | .hget key field => readHash store key fun fields => .exact (fieldReply fields field)
  | .hmget key field more => readHash store key fun fields =>
    .exact (.array ((field :: more).map (fieldReply fields)))
  | .hexists key field => readHash store key fun fields =>
    .exact (.integer (if (getField fields field).isSome then 1 else 0))
  | .hdel key field more => do
    let hash ← lookup store key
    return deleteFields store key hash (field :: more)
  | .hlen key => readHash store key fun fields => .exact (.integer fields.length)
  | .hstrlen key field => readHash store key fun fields =>
    .exact (.integer ((getField fields field).getD []).length)
  | .hgetall key => readHash store key fun fields => .permutation fields .pairs
  | .hkeys key => readHash store key fun fields => .permutation fields .fields
  | .hvals key => readHash store key fun fields => .permutation fields .values
  | .hincrby key field increment => incrementField store key field increment
  | .hrandfield key => readHash store key fun
    | [] => .exact .null
    | fields => .randomField fields
  | .hrandfieldCount key count withValues => sampleFields store key count withValues

/-- Errors preserve the store. Successful transitions admit exactly the replies
described by the command's logical reply specification. -/
@[expose] def atomic : State.Atomic Store Command Response := fun store command response next =>
  match execute store command with
  | .error error => response = .error error ∧ next = store
  | .ok (spec, updated) => ∃ reply, response = .ok reply ∧ spec.Allows reply ∧ next = updated

end Silmaril.Servers.Redis.Data.Hash
