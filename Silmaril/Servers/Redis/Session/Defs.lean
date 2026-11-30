module

public import Silmaril.Servers.Redis.Defs

@[expose] public section

namespace Silmaril.Servers.Redis.Session

/-! Ordinary synchronous commands on a standalone server with no authentication gate.
A schedule gives the server's execution order. Connection IDs name live clients and a
fresh ID starts in database 0. Replies are semantic observations, with simple PONG
and bulk strings distinguished. PING here is for clients outside subscribed mode. -/

inductive ControlName where
  | select | ping | echo
  deriving DecidableEq, Repr

/-- The data-command type is supplied by the database handler. -/
inductive Command (DataCommand : Type) where
  | select (index : Int32)
  | ping (message : Option Bytes)
  | echo (message : Bytes)
  | data (command : DataCommand)
  deriving DecidableEq, Repr

inductive ArgError where
  | core (reason : Syntax.Error)
  | wrongArity (name : ControlName)
  | invalidInteger
  | integerOutOfRange
  deriving DecidableEq, Repr

namespace Internal

def magnitude? : Bytes → Option Nat
  | first :: rest => do
    if !(0x31 ≤ first && first ≤ 0x39) then none else
      rest.foldlM (fun n byte =>
        if 0x30 ≤ byte && byte ≤ 0x39 then some (10 * n + (byte.toNat - 0x30)) else none)
        (first.toNat - 0x30)
  | [] => none

/-- Canonical signed decimal. At most 20 bytes can represent a signed 64-bit integer. -/
def signedDecimal? (bytes : Bytes) : Option Int :=
  if bytes.length > 20 then none else
    match bytes with
    | [0x30] => some 0
    | 0x2d :: digits => (magnitude? digits).map fun n => -(Int.ofNat n)
    | digits => (magnitude? digits).map Int.ofNat

end Internal

/-- Redis SELECT converts through signed 64-bit parsing, then checks the C int range
on the pinned linux/amd64 profile. Checking the configured DB count is a later step. -/
def parseIndex (bytes : Bytes) : Except ArgError Int32 := do
  let some value := Internal.signedDecimal? bytes | throw ArgError.invalidInteger
  if value < -9223372036854775808 ∨ 9223372036854775807 < value then
    throw ArgError.invalidInteger
  else if value < -2147483648 ∨ 2147483647 < value then
    throw ArgError.integerOutOfRange
  else
    return Int32.ofInt value

/-- Interpret already framed argv. Names are folded in ASCII, and payloads remain bytes. -/
def parse (argv : List Bytes) : Except ArgError (Command Redis.Command) :=
  let delegate : Unit → Except ArgError (Command Redis.Command) :=
    fun _ => ((Syntax.parse argv).mapError .core).map .data
  match argv with
  | [] => delegate ()
  | word :: args =>
    let name := foldName word
    if name = "SELECT".toUTF8.data.toList then
      match args with
      | [index] => (parseIndex index).map .select
      | _ => .error (.wrongArity .select)
    else if name = "PING".toUTF8.data.toList then
      match args with
      | [] => .ok (.ping none)
      | [message] => .ok (.ping (some message))
      | _ => .error (.wrongArity .ping)
    else if name = "ECHO".toUTF8.data.toList then
      match args with
      | [message] => .ok (.echo message)
      | _ => .error (.wrongArity .echo)
    else delegate ()

structure Connection where
  db : Nat := 0
  deriving DecidableEq, Repr

structure Request (DataCommand : Type) where
  conn : Nat
  command : Command DataCommand
  deriving DecidableEq, Repr

structure ServerState (Data : Type) where
  dbCount : Nat
  databases : Nat → Option Data
  connections : Nat → Connection

/-- All configured databases initially contain the supplied database state. -/
def ServerState.init {Data : Type} (dbCount : Nat) (initial : Data) : ServerState Data where
  dbCount := dbCount
  databases id := if id < dbCount then some initial else none
  connections _ := {}

/-- Redis's default standalone configuration has 16 initially empty databases. -/
def ServerState.empty : ServerState Store := .init 16 Store.empty

/-- Every configured database is present and each connection selects one of them. -/
def ServerState.WellFormed {Data : Type} (s : ServerState Data) : Prop :=
  0 < s.dbCount ∧ s.dbCount ≤ 2147483647 ∧
    (∀ db, (s.databases db).isSome ↔ db < s.dbCount) ∧
    ∀ conn, (s.connections conn).db < s.dbCount

def ServerState.select {Data : Type} (s : ServerState Data) (conn db : Nat) :
    ServerState Data :=
  { s with connections := fun id => if id = conn then ⟨db⟩ else s.connections id }

def ServerState.write {Data : Type} (s : ServerState Data) (db : Nat) (data : Data) :
    ServerState Data :=
  { s with databases := fun id => if id = db then some data else s.databases id }

inductive ExecutionError where
  | databaseOutOfRange
  /-- A partial model state lacks a configured or selected store. -/
  | missingStore (db : Nat)
  deriving DecidableEq, Repr

inductive Reply (DataReply : Type) where
  | ok
  | pong
  | bulk (bytes : Bytes)
  | data (reply : DataReply)
  | error (reason : ExecutionError)
  deriving DecidableEq, Repr

/-- Route data commands to the connection's selected database. The handler sees only
that database and returns its replacement. Control commands run at the session layer. -/
def stepWith {Data DataCommand DataReply : Type} (handle : Data → DataCommand → DataReply × Data)
    (s : ServerState Data) (req : Request DataCommand) : Reply DataReply × ServerState Data :=
  match req.command with
  | .select index =>
    let db := index.toInt.toNat
    if index.toInt < 0 ∨ s.dbCount ≤ db then (.error .databaseOutOfRange, s)
    else if (s.databases db).isSome then (.ok, s.select req.conn db)
    else (.error (.missingStore db), s)
  | .ping none => (.pong, s)
  | .ping (some message) | .echo message => (.bulk message, s)
  | .data command =>
    let db := (s.connections req.conn).db
    match s.databases db with
    | none => (.error (.missingStore db), s)
    | some data =>
      let result := handle data command
      (.data result.1, s.write db result.2)

abbrev step := stepWith Redis.step

/-- Parse and execute an argv request. A parse error leaves the whole state intact. -/
def stepArgv (s : ServerState Store) (conn : Nat) (argv : List Bytes) :
    Except ArgError (Reply Redis.Reply) × ServerState Store :=
  match parse argv with
  | .error reason => (.error reason, s)
  | .ok command =>
    let (reply, next) := step s ⟨conn, command⟩
    (.ok reply, next)

def atomic : State.Atomic (ServerState Store) (Request Redis.Command) (Reply Redis.Reply) :=
  State.Atomic.ofFun step

/-- Run in the supplied server execution order, retaining occurrence IDs and replies. -/
abbrev run := Redis.runSchedule step

end Silmaril.Servers.Redis.Session

end
