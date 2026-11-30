module

public import Silmaril.Servers.Redis.Lifetime.Defs

@[expose] public section

namespace Silmaril.Servers.Redis.Lifetime.Expiry

inductive Setter where
  | expire | expireat | pexpire | pexpireat
  deriving DecidableEq, Repr

def Setter.token : Setter → Bytes
  | .expire => "EXPIRE".toUTF8.data.toList
  | .expireat => "EXPIREAT".toUTF8.data.toList
  | .pexpire => "PEXPIRE".toUTF8.data.toList
  | .pexpireat => "PEXPIREAT".toUTF8.data.toList

/-- Compute the signed offset or absolute timestamp in milliseconds.
The seconds multiplication is checked before adding any relative base. -/
def Setter.milliseconds (setter : Setter) (argument : Int) : Option Int :=
  match setter with
  | .expire | .expireat =>
    let ms := 1000 * argument
    if -((maxMillis + 1 : Nat) : Int) ≤ ms ∧ ms ≤ (maxMillis : Int) then some ms else none
  | .pexpire | .pexpireat => some argument

def Setter.base (setter : Setter) (now : Millis) : Int :=
  match setter with
  | .expire | .pexpire => now.val
  | .expireat | .pexpireat => 0

inductive Query where
  | ttl | pttl | expiretime | pexpiretime
  deriving DecidableEq, Repr

def Query.token : Query → Bytes
  | .ttl => "TTL".toUTF8.data.toList
  | .pttl => "PTTL".toUTF8.data.toList
  | .expiretime => "EXPIRETIME".toUTF8.data.toList
  | .pexpiretime => "PEXPIRETIME".toUTF8.data.toList

/-- Half-up seconds conversion for the pinned Linux amd64 image.
The compiled helper uses unsigned division after adding 500 to a nonnegative count. -/
def roundSeconds (milliseconds : Nat) : Nat := (milliseconds + 500) / 1000

def Query.step (query : Query) (db : Database) (key : Key) : Lifetime.Reply × Database :=
  match query with
  | .ttl => db.queryExpiry key false roundSeconds
  | .pttl => db.queryExpiry key false id
  | .expiretime => db.queryExpiry key true roundSeconds
  | .pexpiretime => db.queryExpiry key true id

inductive Guard where
  | unconditional | nx | xx | gt | lt | xxGt | xxLt
  deriving DecidableEq, Repr

/-- Compare absolute signed deadlines. An absent deadline acts as infinity for
standalone GT and LT. XX requires an existing deadline in both combinations. -/
def Guard.allows (guard : Guard) (when : Int) (deadline : Option Millis) : Bool :=
  match guard with
  | .unconditional => true
  | .nx => deadline.isNone
  | .xx => deadline.isSome
  | .gt | .xxGt => deadline.any fun old => decide ((old.val : Int) < when)
  | .lt => deadline.all fun old => decide (when < (old.val : Int))
  | .xxLt => deadline.any fun old => decide (when < (old.val : Int))

inductive OptionError where
  | unsupported (optionBytes : Bytes)
  | nxConflict
  | comparisonConflict
  deriving DecidableEq, Repr

structure Flags where
  nx : Bool := false
  xx : Bool := false
  gt : Bool := false
  lt : Bool := false

/-- The setter handler scans C strings case-insensitively and accumulates a set of
flags. The first unknown option takes precedence over both compatibility checks. -/
def parseOptions (options : List Bytes) : Except OptionError Guard := do
  let flags ← options.foldlM add {}
  if flags.nx then
    if flags.xx || flags.gt || flags.lt then .error .nxConflict else .ok .nx
  else if flags.gt && flags.lt then .error .comparisonConflict
  else if flags.gt then .ok (if flags.xx then .xxGt else .gt)
  else if flags.lt then .ok (if flags.xx then .xxLt else .lt)
  else .ok (if flags.xx then .xx else .unconditional)
where
  add (flags : Flags) (option : Bytes) : Except OptionError Flags := do
    let optionBytes := option.takeWhile (· != 0)
    let name := Redis.foldName optionBytes
    if name = "NX".toUTF8.data.toList then return { flags with nx := true }
    if name = "XX".toUTF8.data.toList then return { flags with xx := true }
    if name = "GT".toUTF8.data.toList then return { flags with gt := true }
    if name = "LT".toUTF8.data.toList then return { flags with lt := true }
    .error (.unsupported optionBytes)

inductive Command where
  | setExpiry (setter : Setter) (key : Key) (argument : Bytes) (options : List Bytes)
  | query (query : Query) (key : Key)
  | core (command : Redis.Command)
  | persist (key : Key)
  deriving DecidableEq, Repr

def Command.ofLifetime : Lifetime.Command → Command
  | .pexpire key argument => .setExpiry .pexpire key argument []
  | .pexpireat key argument => .setExpiry .pexpireat key argument []
  | .pttl key => .query .pttl key
  | .persist key => .persist key
  | .core command => .core command

inductive ParseError where
  | lifetime (reason : Lifetime.ParseError)
  | wrongArity (name : Bytes)
  deriving DecidableEq, Repr

/-- Parse already framed byte arguments. Setter options and numeric bytes stay
in the command until execution, where their validation order is observable. -/
def parse (argv : List Bytes) : Except ParseError Command :=
  match Lifetime.parse argv with
  | .ok command => .ok (Command.ofLifetime command)
  | .error reason => do
    if let word :: args := argv then
      let name := Redis.foldName word
      let setters : List Setter := [.expire, .expireat, .pexpire, .pexpireat]
      let queries : List Query := [.ttl, .pttl, .expiretime, .pexpiretime]
      if let some setter := setters.find? (fun setter => setter.token == name) then
        return ← match args with
          | key :: argument :: options => .ok (.setExpiry setter key argument options)
          | _ => .error (.wrongArity name)
      if let some query := queries.find? (fun query => query.token == name) then
        return ← match args with
          | [key] => .ok (.query query key)
          | _ => .error (.wrongArity name)
    .error (.lifetime reason)

/-- The additional errors classify option diagnostics by kind and first unknown
C-string prefix. Other replies use the original Lifetime representation. -/
abbrev Reply := Except OptionError Lifetime.Reply

def step (db : Database) : Command → Reply × Database
  | .setExpiry setter key argument options =>
    match parseOptions options with
    | .error error => (.error error, db)
    | .ok guard =>
      match parseMilliseconds argument with
      | none => (.ok (.error .integerOutOfRange), db)
      | some argument =>
        match setter.milliseconds argument with
        | none => (.ok (.error .invalidExpireTime), db)
        | some milliseconds =>
          let when := setter.base db.now + milliseconds
          let (reply, next) := db.applyExpiry key when (guard.allows when)
          (.ok reply, next)
  | .query query key =>
    let (reply, next) := query.step db key
    (.ok reply, next)
  | .core command =>
    let (reply, next) := Lifetime.step db (.core command)
    (.ok reply, next)
  | .persist key =>
    let (reply, next) := Lifetime.step db (.persist key)
    (.ok reply, next)

end Silmaril.Servers.Redis.Lifetime.Expiry

end
