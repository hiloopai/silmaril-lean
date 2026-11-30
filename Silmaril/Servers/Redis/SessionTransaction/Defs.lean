module

public import Silmaril.Servers.Redis.Session.Defs
public import Silmaril.Servers.Redis.Transaction.Defs

@[expose] public section

namespace Silmaril.Servers.Redis.SessionTransaction

inductive HandlerError where
  | invalidSelectInteger
  | selectIntegerOutOfRange
  | pingWrongArity
  deriving DecidableEq, Repr

/-- A decoded command-table admission. Handler argument errors are still executed
entries. SELECT range checking uses the server state at execution. -/
inductive Command (DataCommand : Type) where
  | session (command : Session.Command DataCommand)
  | handlerError (reason : HandlerError)
  deriving DecidableEq, Repr

inductive Rejection where
  | transaction (reason : Transaction.Rejection)
  | selectWrongArity
  | echoWrongArity
  deriving DecidableEq, Repr

def Rejection.aborts : Rejection → Bool
  | .transaction reason => reason.aborts
  | _ => false

inductive Reply (DataReply : Type) where
  | session (reply : Session.Reply DataReply)
  | handlerError (reason : HandlerError)
  deriving DecidableEq, Repr

abbrev Entry (DataCommand : Type) := Nat × Command DataCommand
abbrev Request (DataCommand : Type) := Transaction.Dispatch.Request (Entry DataCommand) Rejection
abbrev Response (DataReply : Type) := Transaction.Dispatch.Response (Reply DataReply) Rejection
abbrev ScheduledRequest (DataCommand : Type) := Nat × Request DataCommand

/-- The session owns the shared database map and selections. Queues share the session's
fixed client IDs, so a lifetime adapter can manage both at the same boundary. -/
structure Server (Data DataCommand : Type) where
  session : Session.ServerState Data
  queues : Nat → Transaction.Dispatch.Queue (Entry DataCommand)

def Server.ofSession {Data DataCommand : Type} (session : Session.ServerState Data) :
    Server Data DataCommand :=
  ⟨session, fun _ => .idle⟩

abbrev Server.empty : Server Store Redis.Command := ofSession Session.ServerState.empty

variable {Data DataCommand DataReply : Type}

/-- Execute one admitted entry. Database and key effects for future notification
adapters belong at this boundary, which is reached only during execution. -/
def executeWith (handle : Data → DataCommand → DataReply × Data)
    (client : Nat) (s : Session.ServerState Data) (command : Command DataCommand) :
    Reply DataReply × Session.ServerState Data :=
  match command with
  | .session cmd =>
    let result := Session.stepWith handle s ⟨client, cmd⟩
    (.session result.1, result.2)
  | .handlerError reason => (.handlerError reason, s)

/-- Every queued operation uses the session returned by the preceding operation.
Occurrence IDs are retained in this execution log. -/
abbrev executeQueue (handle : Data → DataCommand → DataReply × Data) (client : Nat) :=
  Redis.runSchedule (executeWith handle client)

def dispatchClientWith (handle : Data → DataCommand → DataReply × Data) (client : Nat)
    (session : Session.ServerState Data) (queue : Transaction.Dispatch.Queue (Entry DataCommand))
    (request : Request DataCommand) :
    Response DataReply × Transaction.Dispatch.Queue (Entry DataCommand) × Session.ServerState Data :=
  Transaction.Dispatch.stepWith
    (fun s entry => executeWith handle client s entry.2)
    (fun s entries =>
      let result := executeQueue handle client s entries
      (result.1.map State.Op.resp, result.2))
    Rejection.aborts session queue request

def Server.dispatchWith (handle : Data → DataCommand → DataReply × Data)
    (server : Server Data DataCommand) (client : Nat) (request : Request DataCommand) :
    Response DataReply × Server Data DataCommand :=
  let result := dispatchClientWith handle client server.session (server.queues client) request
  (result.1, ⟨result.2.2, fun id => if id = client then result.2.1 else server.queues id⟩)

abbrev Server.dispatch := dispatchWith Redis.step

def Server.atomicWith (handle : Data → DataCommand → DataReply × Data) :
    State.Atomic (Server Data DataCommand) (ScheduledRequest DataCommand) (Response DataReply) :=
  State.Atomic.ofFun fun server (client, request) => server.dispatchWith handle client request

/-- One observation per scheduled dispatch, in the supplied server order. -/
abbrev Server.runWith (handle : Data → DataCommand → DataReply × Data) :=
  Redis.runSchedule fun (server : Server Data DataCommand) (client, request) =>
    server.dispatchWith handle client request

abbrev Server.run := runWith Redis.step

/-- Embed the legacy data-only dispatcher at DB 0, including its pending entries. -/
def liftEntry (entry : Nat × Redis.Command) : Entry Redis.Command :=
  (entry.1, .session (.data entry.2))

def liftRequest : Transaction.Request → Request Redis.Command
  | .command id command => .command (liftEntry (id, command))
  | .multi => .multi
  | .exec => .exec
  | .discard => .discard
  | .rejected reason => .rejected (.transaction reason)

def liftError : Transaction.DispatchError → Transaction.Dispatch.Error Rejection
  | .rejected reason => .rejected (.transaction reason)
  | .nestedMulti => .nestedMulti
  | .execWithoutMulti => .execWithoutMulti
  | .discardWithoutMulti => .discardWithoutMulti
  | .execAbort reason => .execAbort reason

def liftResponse : Transaction.Response → Response Redis.Reply
  | .ok => .ok
  | .immediate reply => .immediate (.session (.data reply))
  | .queued => .queued
  | .exec replies => .exec (replies.map fun reply => .session (.data reply))
  | .error reason => .error (liftError reason)

def liftQueue : Transaction.ClientState → Transaction.Dispatch.Queue (Entry Redis.Command)
  | .idle => .idle
  | .multi queue dirty => .multi (queue.map liftEntry) dirty

def Server.ofTransaction (server : Transaction.Server) : Server Store Redis.Command :=
  ⟨Session.ServerState.init 1 server.store, fun client => liftQueue (server.clients client)⟩

end Silmaril.Servers.Redis.SessionTransaction

end
