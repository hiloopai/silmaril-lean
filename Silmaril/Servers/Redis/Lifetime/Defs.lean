module

public import Silmaril.Servers.Redis.Defs

@[expose] public section

namespace Silmaril.Servers.Redis.Lifetime

def maxMillis : Nat := 9223372036854775807

/-- Nonnegative signed-64-bit Unix milliseconds. The model supplies snapshots in monotone order. -/
abbrev Millis := { n : Nat // n ≤ maxMillis }

structure Entry where
  value : Value
  deadline : Option Millis
  deriving DecidableEq, Repr

structure Database where
  now : Millis
  entries : Key → Option Entry

/-- The value map before applying key visibility. -/
def Database.store (db : Database) : Store := fun key => (db.entries key).map Entry.value

def Database.ofStore (now : Millis) (store : Store) : Database :=
  ⟨now, fun key => (store key).map fun value => ⟨value, none⟩⟩

/-- Advance the snapshot between atomic steps, clamping earlier inputs to the current time. -/
def Database.advance (db : Database) (now : Millis) : Database :=
  if db.now.val ≤ now.val then { db with now := now } else db

def Database.write (db : Database) (key : Key) (entry : Option Entry) : Database :=
  { db with entries := fun k => if k = key then entry else db.entries k }

inductive ExpiryCheck where
  | lookup | active

/-- Redis 8.12.0 `keyIsExpired` uses a strict test. `activeExpireCycleTryExpire`
uses an inclusive test on the sampled key. -/
def Entry.expired (entry : Entry) (check : ExpiryCheck) (now : Millis) : Bool :=
  entry.deadline.any fun deadline =>
    match check with
    | .lookup => decide (deadline.val < now.val)
    | .active => decide (deadline.val ≤ now.val)

/-- The logical entries, including deadlines of keys still visible to a lookup at `now`. -/
def Database.visibleAt (db : Database) (now : Millis) (key : Key) : Option Entry :=
  (db.entries key).filter fun entry => !entry.expired .lookup now

def Database.logicalStore (db : Database) : Store :=
  fun key => (db.visibleAt db.now key).map Entry.value

/-- One cleanup attempt on a selected key, using the current snapshot.
An active attempt abstracts a sample chosen by the expiry scheduler. -/
def Database.cleanup (db : Database) (check : ExpiryCheck) (key : Key) : Database :=
  db.write key ((db.entries key).filter fun entry => !entry.expired check db.now)

inductive Command where
  | core (command : Redis.Command)
  | pexpire (key : Key) (milliseconds : Bytes)
  | pexpireat (key : Key) (unixMilliseconds : Bytes)
  | pttl (key : Key)
  | persist (key : Key)
  deriving DecidableEq, Repr

inductive ParseError where
  | core (reason : Redis.Syntax.Error)
  | unsupportedExpiryForm
  deriving DecidableEq, Repr

/-- Recognize the selected forms in an already framed argument vector. Numeric bytes
stay in the command until execution. Extra arguments on expiry commands are outside the slice. -/
def parse (argv : List Bytes) : Except ParseError Command := do
  if let word :: args := argv then
    let name := Redis.foldName word
    if name = "PEXPIRE".toUTF8.data.toList then
      return ← match args with
        | [key, milliseconds] => .ok (.pexpire key milliseconds)
        | _ => .error .unsupportedExpiryForm
    if name = "PEXPIREAT".toUTF8.data.toList then
      return ← match args with
        | [key, timestamp] => .ok (.pexpireat key timestamp)
        | _ => .error .unsupportedExpiryForm
    if name = "PTTL".toUTF8.data.toList then
      return ← match args with
        | [key] => .ok (.pttl key)
        | _ => .error .unsupportedExpiryForm
    if name = "PERSIST".toUTF8.data.toList then
      return ← match args with
        | [key] => .ok (.persist key)
        | _ => .error .unsupportedExpiryForm
  return .core (← (Redis.Syntax.parse argv).mapError .core)

/-- Redis `string2ll` for raw byte arguments. Zero has a single spelling and
every other magnitude starts with a nonzero ASCII digit. -/
def parseMilliseconds (bytes : Bytes) : Option Int := do
  if bytes.length ≥ 21 then none
  else
    match bytes with
    | [0x30] => some 0
    | 0x2d :: rest =>
      let n ← magnitude? rest
      if n ≤ maxMillis + 1 then some (-(n : Int)) else none
    | _ =>
      let n ← magnitude? bytes
      if n ≤ maxMillis then some (n : Int) else none
where
  magnitude? : Bytes → Option Nat
    | first :: rest =>
      if 0x31 ≤ first && first ≤ 0x39 then
        rest.foldlM (fun n byte => if 0x30 ≤ byte && byte ≤ 0x39 then
          some (10 * n + (byte.toNat - 0x30)) else none) (first.toNat - 0x30)
      else none
    | [] => none

inductive ExecutionError where
  | wrongType
  | integerOutOfRange
  | invalidExpireTime
  deriving DecidableEq, Repr

inductive Reply where
  | ok
  | null
  | bulk (bytes : Bytes)
  | integer (value : Int)
  | error (reason : ExecutionError)
  deriving DecidableEq, Repr

def Reply.ofCore : Redis.Reply → Reply
  | .ok => .ok
  | .null => .null
  | .bulk bytes => .bulk bytes
  | .integer value => .integer value
  | .error .wrongType => .error .wrongType

def coreKeys : Redis.Command → List Key
  | .get key | .set key _ | .lpush key _ _ | .lpop key => [key]
  | .del key more => key :: more

/-- Plain SET overwrites the deadline. DEL and a last-element LPOP discard it
with the entry. Other surviving entries keep the existing deadline. -/
def coreDeadline (command : Redis.Command) (db : Database) (key : Key) : Option Millis :=
  match command with
  | .set target _ => if key = target then none else (db.entries key).bind Entry.deadline
  | _ => (db.entries key).bind Entry.deadline

def stepCore (db : Database) (command : Redis.Command) : Reply × Database :=
  let db := (coreKeys command).foldl (fun db key => db.cleanup .lookup key) db
  let (reply, store) := Redis.step db.store command
  let entries key := (store key).map fun value => ⟨value, coreDeadline command db key⟩
  (Reply.ofCore reply, { db with entries })

/-- Apply a proposed signed millisecond deadline after numeric parsing and unit conversion.
The range check precedes lookup, and the guard precedes immediate deletion. -/
def Database.applyExpiry (db : Database) (key : Key) (when : Int)
    (allows : Option Millis → Bool) : Reply × Database :=
  if h : when.toNat ≤ maxMillis then
    let db := db.cleanup .lookup key
    match db.entries key with
    | none => (.integer 0, db)
    | some entry =>
      if allows entry.deadline then
        let entry := if when ≤ (db.now.val : Int) then none
          else some { entry with deadline := some ⟨when.toNat, h⟩ }
        (.integer 1, db.write key entry)
      else (.integer 0, db)
  else (.error .invalidExpireTime, db)

/-- Look up a key once and format its nonnegative remaining time or absolute deadline.
The missing-key and no-deadline sentinels are passed through unchanged. -/
def Database.queryExpiry (db : Database) (key : Key) (absolute : Bool)
    (format : Nat → Nat) : Reply × Database :=
  let db := db.cleanup .lookup key
  let ttl : Int := match db.entries key with
    | none => -2
    | some ⟨_, none⟩ => -1
    | some ⟨_, some deadline⟩ =>
      format (if absolute then deadline.val else deadline.val - db.now.val)
  (.integer ttl, db)

/-- One standalone command at the current snapshot. Replies are abstract,
with signed integers and distinct integer argument and deadline overflow errors. -/
def step (db : Database) : Command → Reply × Database
  | .core command => stepCore db command
  | .pexpire key argument => setExpiry db key argument db.now
  | .pexpireat key argument => setExpiry db key argument ⟨0, by decide⟩
  | .pttl key => db.queryExpiry key false id
  | .persist key =>
    let db := db.cleanup .lookup key
    match db.entries key with
    | some ⟨value, some _⟩ => (.integer 1, db.write key (some ⟨value, none⟩))
    | _ => (.integer 0, db)
where
  setExpiry (db : Database) (key : Key) (argument : Bytes) (base : Millis) :
      Reply × Database :=
    match parseMilliseconds argument with
    | none => (.error .integerOutOfRange, db)
    | some milliseconds =>
      db.applyExpiry key ((base.val : Int) + milliseconds) (fun _ => true)

end Silmaril.Servers.Redis.Lifetime

end
