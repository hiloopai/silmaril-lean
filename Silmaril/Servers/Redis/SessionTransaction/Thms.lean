module

public import Silmaril.Servers.Redis.SessionTransaction.Defs
import Silmaril.Proofs.Servers.Redis.SessionTransaction.Basic

public section

namespace Silmaril.Servers.Redis.SessionTransaction

variable {Data DataCommand DataReply : Type}
variable (handle : Data → DataCommand → DataReply × Data)

/-- An empty transaction layer lifts a Session step, including its reply and final state. -/
theorem dispatch_session (s : Session.ServerState Data) (client id : Nat)
    (command : Session.Command DataCommand) :
    (Server.ofSession s).dispatchWith handle client (.command (id, .session command)) =
      let result := Session.stepWith handle s ⟨client, command⟩
      (.immediate (.session result.1), Server.ofSession result.2) :=
  Proofs.Servers.Redis.SessionTransaction.dispatch_session handle s client id command

/-- Transaction-free schedules preserve occurrence IDs, replies, and final session state. -/
theorem run_session (s : Session.ServerState Data)
    (schedule : List (Nat × Session.Request DataCommand)) :
    (Server.ofSession s).runWith handle (schedule.map fun (id, request) =>
      (id, (request.conn, .command (id, .session request.command)))) =
      let result := Redis.runSchedule (Session.stepWith handle) s schedule
      (result.1.map (fun op => ⟨op.id, (op.req.conn, .command (op.id, .session op.req.command)),
        .immediate (.session op.resp)⟩), Server.ofSession result.2) :=
  Proofs.Servers.Redis.SessionTransaction.run_session handle s schedule

/-- A clean EXEC publishes the FIFO replies and final session in one transition,
and clears the caller's queue. -/
theorem exec_atomic_iff (server : Server Data DataCommand) (client : Nat)
    (queueRev : List (Entry DataCommand)) (ready : server.queues client = .multi queueRev false)
    (reply : Response DataReply) (next : Server Data DataCommand) :
    Server.atomicWith handle server (client, .exec) reply next ↔
      let result := executeQueue handle client server.session queueRev.reverse
      (reply, next) = (.exec (result.1.map State.Op.resp),
        ⟨result.2, fun id => if id = client then .idle else server.queues id⟩) := by
  simp only [Server.atomicWith, State.Atomic.ofFun, Server.dispatchWith, dispatchClientWith,
    Transaction.Dispatch.stepWith, ready, eq_comm]

/-- Clean EXEC leaves every other client's selection and transaction state intact. -/
theorem exec_other_client (server : Server Data DataCommand) (client other : Nat)
    (queueRev : List (Entry DataCommand)) (ready : server.queues client = .multi queueRev false)
    (different : other ≠ client) :
    let next := (server.dispatchWith handle client .exec).2
    (next.queues other, next.session.connections other) =
      (server.queues other, server.session.connections other) :=
  Proofs.Servers.Redis.SessionTransaction.exec_other_client handle server client other queueRev
    ready different

/-- With only DB 0 and data entries, dispatch agrees with Transaction on the reply and
entire next state, including the stores and queues. -/
theorem dispatch_transaction (server : Transaction.Server) (client : Nat)
    (request : Transaction.Request) :
    (Server.ofTransaction server).dispatch client (liftRequest request) =
      let result := server.dispatch client request
      (liftResponse result.1, Server.ofTransaction result.2) :=
  Proofs.Servers.Redis.SessionTransaction.dispatch_transaction server client request

/-- The DB 0 embedding also preserves the reply sequence and final state of any
data-only Transaction schedule with its transaction controls and rejections. -/
theorem run_transaction (server : Transaction.Server)
    (schedule : List (Nat × Transaction.ScheduledRequest)) :
    let actual := (Server.ofTransaction server).run
      (schedule.map fun (id, client, request) => (id, client, liftRequest request))
    let expected := server.run (schedule.map Prod.snd)
    (actual.1.map State.Op.resp, actual.2) =
      (expected.1.map liftResponse, Server.ofTransaction expected.2) :=
  Proofs.Servers.Redis.SessionTransaction.run_transaction server schedule

end Silmaril.Servers.Redis.SessionTransaction
