module

public import Silmaril.Servers.Redis.Blocks.Defs

@[expose] public section

namespace Silmaril.Servers.Redis.Transaction

/-- Names in the dispatch slice, used for command-table arity rejections. -/
inductive Name where
  | core (name : CommandName)
  | multi | exec | discard
  deriving DecidableEq, Repr

/-- Rejections before handler dispatch. `wrongArity` refers to Redis's command-table
check. Handler-level option parsing and commands outside this slice are separate. -/
inductive Rejection where
  | unknownCommand
  | wrongArity (name : Name)
  deriving DecidableEq, Repr

/-- Decoded requests in the standalone, single-database profile. Command occurrence IDs
come from the caller and are retained in the underlying block model. -/
inductive Request where
  | command (id : Nat) (command : Command)
  | multi | exec | discard
  | rejected (reason : Rejection)
  deriving DecidableEq, Repr

inductive AbortReason where
  | previousErrors
  | wrongArity
  deriving DecidableEq, Repr

inductive DispatchError where
  | rejected (reason : Rejection)
  | nestedMulti | execWithoutMulti | discardWithoutMulti
  | execAbort (reason : AbortReason)
  deriving DecidableEq, Repr

/-- A known EXEC rejected by the command table aborts immediately. -/
def Rejection.aborts : Rejection → Bool
  | .wrongArity .exec => true
  | _ => false

namespace Dispatch

/-- Queue policy shared by the single-store and session dispatchers. -/
inductive Queue (Entry : Type) where
  | idle
  | multi (queueRev : List Entry) (dirty : Bool)
  deriving DecidableEq, Repr

inductive Request (Entry Rejection : Type) where
  | command (entry : Entry)
  | multi | exec | discard
  | rejected (reason : Rejection)
  deriving DecidableEq, Repr

inductive Error (Rejection : Type) where
  | rejected (reason : Rejection)
  | nestedMulti | execWithoutMulti | discardWithoutMulti
  | execAbort (reason : AbortReason)
  deriving DecidableEq, Repr

inductive Response (Reply Rejection : Type) where
  | ok
  | immediate (reply : Reply)
  | queued
  | exec (replies : List Reply)
  | error (reason : Error Rejection)
  deriving DecidableEq, Repr

def Queue.markDirty {Entry : Type} : Queue Entry → Queue Entry
  | .idle => .idle
  | .multi queue _ => .multi queue true

/-- Run admitted entries against the current state. The batch runner receives the
entire FIFO at EXEC. Command-table rejections use the separate rejection path. -/
def stepWith {State Entry Reply Rejection : Type}
    (runOne : State → Entry → Reply × State)
    (runBatch : State → List Entry → List Reply × State) (aborts : Rejection → Bool)
    (state : State) (queue : Queue Entry) (request : Request Entry Rejection) :
    Response Reply Rejection × Queue Entry × State :=
  match request with
  | .multi =>
    match queue with
    | .idle => (.ok, .multi [] false, state)
    | .multi .. => (.error .nestedMulti, queue, state)
  | .discard =>
    match queue with
    | .idle => (.error .discardWithoutMulti, .idle, state)
    | .multi .. => (.ok, .idle, state)
  | .exec =>
    match queue with
    | .idle => (.error .execWithoutMulti, .idle, state)
    | .multi _ true => (.error (.execAbort .previousErrors), .idle, state)
    | .multi entries false =>
      let result := runBatch state entries.reverse
      (.exec result.1, .idle, result.2)
  | .command entry =>
    match queue with
    | .idle =>
      let result := runOne state entry
      (.immediate result.1, .idle, result.2)
    | .multi entries false => (.queued, .multi (entry :: entries) false, state)
    | .multi _ true => (.queued, queue, state)
  | .rejected reason =>
    if aborts reason then (.error (.execAbort .wrongArity), .idle, state)
    else (.error (.rejected reason), queue.markDirty, state)

end Dispatch

def Request.toDispatch : Request → Dispatch.Request (Nat × Command) Rejection
  | .command id cmd => .command (id, cmd)
  | .multi => .multi
  | .exec => .exec
  | .discard => .discard
  | .rejected reason => .rejected reason

def DispatchError.ofDispatch : Dispatch.Error Rejection → DispatchError
  | .rejected reason => .rejected reason
  | .nestedMulti => .nestedMulti
  | .execWithoutMulti => .execWithoutMulti
  | .discardWithoutMulti => .discardWithoutMulti
  | .execAbort reason => .execAbort reason

inductive Response where
  | ok
  | immediate (reply : Reply)
  | queued
  | exec (replies : List Reply)
  | error (reason : DispatchError)
  deriving DecidableEq, Repr

def Response.ofDispatch : Dispatch.Response Reply Rejection → Response
  | .ok => .ok
  | .immediate reply => .immediate reply
  | .queued => .queued
  | .exec replies => .exec replies
  | .error reason => .error (DispatchError.ofDispatch reason)

/-- The positional replies produced by core command execution in this dispatch. -/
def Response.commandReplies : Response → List Reply
  | .immediate reply => [reply]
  | .exec replies => replies
  | _ => []

/-- A transaction belongs to one client. The queue stores newest commands first.
The dirty flag represents `CLIENT_DIRTY_EXEC`. -/
inductive ClientState where
  | idle
  | multi (queueRev : Block) (dirty : Bool)
  deriving DecidableEq, Repr

def ClientState.markDirty : ClientState → ClientState
  | .idle => .idle
  | .multi queue _ => .multi queue true

def ClientState.toDispatch : ClientState → Dispatch.Queue (Nat × Command)
  | .idle => .idle
  | .multi queue dirty => .multi queue dirty

def ClientState.ofDispatch : Dispatch.Queue (Nat × Command) → ClientState
  | .idle => .idle
  | .multi queue dirty => .multi queue dirty

/-- Dispatch against the client's current logical store. A clean EXEC takes that store
as its starting point and returns all replies in FIFO order, including handler errors. -/
def ClientState.dispatch (store : Store) (state : ClientState) (request : Request) :
    Response × ClientState × Store :=
  let result := Dispatch.stepWith (fun s entry => step s entry.2)
    (fun s queue => let result := run s queue; (result.1.map State.Op.resp, result.2))
    Rejection.aborts store state.toDispatch request.toDispatch
  (Response.ofDispatch result.1, ofDispatch result.2.1, result.2.2)

/-- The core commands executed by this dispatch. Empty blocks include administrative
and queue-only steps, as well as an EXEC of an empty queue. -/
def ClientState.executedBlock (state : ClientState) (request : Request) : Block :=
  match request, state with
  | .command id command, .idle => [(id, command)]
  | .exec, .multi queue false => queue.reverse
  | _, _ => []

/-- Server state for fixed client identities sharing one logical database. -/
structure Server where
  store : Store
  clients : Nat → ClientState

def Server.empty : Server := ⟨Store.empty, fun _ => .idle⟩

/-- A request labeled by its client identity. -/
abbrev ScheduledRequest := Nat × Request

/-- One server step updates only the requesting client's transaction state. -/
def Server.dispatch (server : Server) (client : Nat) (request : Request) : Response × Server :=
  let result := (server.clients client).dispatch server.store request
  (result.1, ⟨result.2.2, fun id => if id = client then result.2.1 else server.clients id⟩)

def Server.atomic : State.Atomic Server ScheduledRequest Response :=
  State.Atomic.ofFun fun server (client, request) => server.dispatch client request

/-- Interpret an already ordered schedule, with a scheduling boundary at every dispatch. -/
def Server.run : Server → List ScheduledRequest → List Response × Server
  | server, [] => ([], server)
  | server, (client, request) :: rest =>
    let head := server.dispatch client request
    let tail := head.2.run rest
    (head.1 :: tail.1, tail.2)

/-- Project the schedule to one whole core-command block per dispatch. -/
def Server.executionBlocks : Server → List ScheduledRequest → List Block
  | _, [] => []
  | server, (client, request) :: rest =>
    (server.clients client).executedBlock request ::
      (server.dispatch client request).2.executionBlocks rest

end Silmaril.Servers.Redis.Transaction

end
