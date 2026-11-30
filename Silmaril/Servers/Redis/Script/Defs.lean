module

public import Silmaril.Servers.Redis.Defs

@[expose] public section

namespace Silmaril.Servers.Redis.Script

/-- The byte arguments after a valid EVAL key count, partitioned into KEYS and ARGV. -/
structure Scope where
  keys : List Key
  args : List Bytes

/-- A decoded Lua index `i` is represented by the zero-based index `i - 1`.
Only in-range accesses are in this fragment. -/
inductive Operand (keys args : Nat) where
  | literal (bytes : Bytes)
  | key (index : Fin keys)
  | arg (index : Fin args)

def Operand.resolve (scope : Scope) : Operand scope.keys.length scope.args.length → Bytes
  | .literal bytes => bytes
  | .key index => scope.keys.get index
  | .arg index => scope.args.get index

/-- The five core command forms with script operands. In standalone Redis a key position
may use any byte operand, independently of the KEYS/ARGV partition. -/
inductive CommandExpr (keys args : Nat) where
  | get (key : Operand keys args)
  | set (key value : Operand keys args)
  | del (key : Operand keys args) (more : List (Operand keys args))
  | lpush (key value : Operand keys args) (more : List (Operand keys args))
  | lpop (key : Operand keys args)

def CommandExpr.resolve (scope : Scope) : CommandExpr scope.keys.length scope.args.length → Command
  | .get key => .get (key.resolve scope)
  | .set key value => .set (key.resolve scope) (value.resolve scope)
  | .del key more => .del (key.resolve scope) (more.map (Operand.resolve scope))
  | .lpush key value more =>
    .lpush (key.resolve scope) (value.resolve scope) (more.map (Operand.resolve scope))
  | .lpop key => .lpop (key.resolve scope)

/-- The default script protocol's Lua values in this fragment. Numbers represent exact
nonnegative integers, and the only status table carries `{ok = "OK"}`. -/
inductive LuaValue where
  | nil
  | boolean (value : Bool)
  | string (bytes : Bytes)
  | number (value : Nat)
  | statusOk
  | errorTable (reason : ExecutionError)
  deriving DecidableEq, Repr

def LuaValue.ofReply : Reply → LuaValue
  | .ok => .statusOk
  | .null => .boolean false
  | .bulk bytes => .string bytes
  | .integer value => .number value
  | .error reason => .errorTable reason

def LuaValue.toReply : LuaValue → Reply
  | .nil | .boolean false => .null
  | .boolean true => .integer 1
  | .string bytes => .bulk bytes
  | .number value => .integer value
  | .statusOk => .ok
  | .errorTable reason => .error reason

inductive Mode where
  | call
  | pcall

/-- Decoded, finite control. `ifError` is a protected call followed by a test of its
returned value's `err` field (after checking that the value is a table). -/
inductive Program (keys args : Nat) where
  | returnValue (value : LuaValue)
  | returnCall (mode : Mode) (command : CommandExpr keys args)
  | continue (mode : Mode) (command : CommandExpr keys args) (next : Program keys args)
  | ifError (command : CommandExpr keys args) (onError onSuccess : Program keys args)

inductive Exit where
  | returned (value : LuaValue)
  | raised (reason : ExecutionError)
  deriving DecidableEq, Repr

def Exit.reply : Exit → Reply
  | .returned value => value.toReply
  | .raised reason => .error reason

structure Result where
  exit : Exit
  calls : List (State.Op Command Reply)
  store : Store

/-- The elaborated core sequence, with IDs local to this EVAL. -/
def Result.schedule (result : Result) : List (Nat × Command) :=
  result.calls.map fun op => (op.id, op.req)

/-- Execute one ordinary handler. A raising call records the failed handler and exits;
a protected call hands the converted value to its continuation. -/
def invoke (store : Store) (id : Nat) (mode : Mode) (command : Command)
    (next : LuaValue → Store → Result) : Result :=
  let (reply, after) := step store command
  let result : Result := match mode, reply with
    | .call, .error reason => ⟨.raised reason, [], after⟩
    | _, _ => next (LuaValue.ofReply reply) after
  { result with calls := ⟨id, command, reply⟩ :: result.calls }

def Program.eval (scope : Scope) : Program scope.keys.length scope.args.length →
    Store → Nat → Result
  | .returnValue value, store, _ => ⟨.returned value, [], store⟩
  | .returnCall mode command, store, id =>
    invoke store id mode (command.resolve scope) fun value after =>
      ⟨.returned value, [], after⟩
  | .continue mode command next, store, id =>
    invoke store id mode (command.resolve scope) fun _ after => next.eval scope after (id + 1)
  | .ifError command onError onSuccess, store, id =>
    invoke store id .pcall (command.resolve scope) fun value after =>
      match value with
      | .errorTable _ => onError.eval scope after (id + 1)
      | _ => onSuccess.eval scope after (id + 1)

structure Eval where
  scope : Scope
  program : Program scope.keys.length scope.args.length

def Eval.run (request : Eval) (store : Store) : Result :=
  request.program.eval request.scope store 0

/-- Each external action accesses one already selected database. An EVAL occupies a
single slot in the external schedule, with its own private sequence of handler calls. -/
inductive Action where
  | command (command : Command)
  | eval (request : Eval)

def dispatch (store : Store) : Action → Reply × Store
  | .command command => step store command
  | .eval request =>
    let result := request.run store
    (result.exit.reply, result.store)

def atomic : State.Atomic Store Action Reply := State.Atomic.ofFun dispatch

end Silmaril.Servers.Redis.Script

end
