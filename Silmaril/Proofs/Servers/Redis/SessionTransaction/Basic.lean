module

public import Silmaril.Servers.Redis.SessionTransaction.Defs
import Silmaril.Servers.Redis.Session.Thms

public section

namespace Silmaril.Proofs.Servers.Redis.SessionTransaction

open Silmaril.Servers Silmaril.Servers.Redis Silmaril.Servers.Redis.SessionTransaction

variable {Data DataCommand DataReply : Type}
variable (handle : Data → DataCommand → DataReply × Data)

theorem dispatch_session (s : Session.ServerState Data) (client id : Nat)
    (command : Session.Command DataCommand) :
    (Server.ofSession s).dispatchWith handle client (.command (id, .session command)) =
      let result := Session.stepWith handle s ⟨client, command⟩
      (.immediate (.session result.1), Server.ofSession result.2) := by
  simp only [Server.dispatchWith, dispatchClientWith, Transaction.Dispatch.stepWith, Server.ofSession,
    executeWith, ite_self]

theorem run_session (s : Session.ServerState Data)
    (schedule : List (Nat × Session.Request DataCommand)) :
    (Server.ofSession s).runWith handle (schedule.map fun (id, request) =>
      (id, (request.conn, .command (id, .session request.command)))) =
      let result := Redis.runSchedule (Session.stepWith handle) s schedule
      (result.1.map (fun op => ⟨op.id, (op.req.conn, .command (op.id, .session op.req.command)),
        .immediate (.session op.resp)⟩), Server.ofSession result.2) := by
  induction schedule generalizing s with
  | nil => rfl
  | cons input rest ih =>
    obtain ⟨id, client, command⟩ := input
    simp only [List.map_cons, Server.runWith, Redis.runSchedule, dispatch_session, ih]

private theorem execute_other_connection (s : Session.ServerState Data) (client other : Nat)
    (command : Command DataCommand) (different : other ≠ client) :
    (executeWith handle client s command).2.connections other = s.connections other := by
  cases command with
  | session command =>
    exact Session.step_other_connection handle s ⟨client, command⟩ different
  | handlerError => rfl

private theorem executeQueue_other_connection (s : Session.ServerState Data) (client other : Nat)
    (queue : List (Entry DataCommand)) (different : other ≠ client) :
    (executeQueue handle client s queue).2.connections other = s.connections other := by
  induction queue generalizing s with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨id, command⟩ := entry
    change (executeQueue handle client (executeWith handle client s command).2 rest).2.connections
      other = s.connections other
    rw [ih, execute_other_connection handle s client other command different]

theorem exec_other_client (server : Server Data DataCommand) (client other : Nat)
    (queueRev : List (Entry DataCommand)) (ready : server.queues client = .multi queueRev false)
    (different : other ≠ client) :
    let next := (server.dispatchWith handle client .exec).2
    (next.queues other, next.session.connections other) =
      (server.queues other, server.session.connections other) := by
  simp only [Server.dispatchWith, dispatchClientWith, Transaction.Dispatch.stepWith, ready,
    different, ite_false, executeQueue_other_connection handle server.session client other queueRev.reverse different]

private theorem write_zero_init (store next : Store) :
    (Session.ServerState.init 1 store).write 0 next = Session.ServerState.init 1 next := by
  apply congrArg (fun databases => Session.ServerState.mk 1 databases (fun _ => {}))
  funext db
  change (if db = 0 then some next else if db < 1 then some store else none) =
    (if db < 1 then some next else none)
  by_cases h : db = 0 <;> simp [Nat.lt_one_iff, h]

private theorem execute_data (store : Store) (client : Nat) (command : Redis.Command) :
    executeWith Redis.step client (Session.ServerState.init 1 store) (.session (.data command)) =
      let result := Redis.step store command
      (.session (.data result.1), Session.ServerState.init 1 result.2) := by
  change (Reply.session (.data (Redis.step store command).1),
    (Session.ServerState.init 1 store).write 0 (Redis.step store command).2) = _
  rw [write_zero_init]

private theorem executeQueue_data (store : Store) (client : Nat) (queue : Block) :
    executeQueue Redis.step client (Session.ServerState.init 1 store) (queue.map liftEntry) =
      let result := Redis.run store queue
      (result.1.map (fun op => ⟨op.id, .session (.data op.req), .session (.data op.resp)⟩),
        Session.ServerState.init 1 result.2) := by
  induction queue generalizing store with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨id, command⟩ := entry
    simp only [List.map_cons, liftEntry, executeQueue, Redis.run, Redis.runSchedule, execute_data, ih]

private theorem dispatch_client_transaction (store : Store) (client : Nat)
    (state : Transaction.ClientState) (request : Transaction.Request) :
    dispatchClientWith Redis.step client (Session.ServerState.init 1 store) (liftQueue state)
        (liftRequest request) =
      let result := state.dispatch store request
      (liftResponse result.1, liftQueue result.2.1, Session.ServerState.init 1 result.2.2) := by
  cases request with
  | multi | discard => cases state <;> rfl
  | command id command =>
    cases state with
    | idle =>
      simp only [dispatchClientWith, liftRequest, liftQueue, liftEntry, Transaction.Dispatch.stepWith,
        execute_data]
      rfl
    | multi queue dirty => cases dirty <;> rfl
  | exec =>
    cases state with
    | idle => rfl
    | multi queue dirty =>
      cases dirty with
      | true => rfl
      | false =>
        simp only [dispatchClientWith, liftRequest, liftQueue, Transaction.Dispatch.stepWith,
          ← List.map_reverse, executeQueue_data, Transaction.ClientState.dispatch,
          Transaction.Request.toDispatch, Transaction.ClientState.toDispatch,
          Transaction.ClientState.ofDispatch, Transaction.Response.ofDispatch,
          liftResponse, List.map_map]
        rfl
  | rejected reason =>
    cases reason with
    | unknownCommand => cases state <;> rfl
    | wrongArity name => cases name <;> cases state <;> rfl

theorem dispatch_transaction (server : Transaction.Server) (client : Nat)
    (request : Transaction.Request) :
    (Server.ofTransaction server).dispatch client (liftRequest request) =
      let result := server.dispatch client request
      (liftResponse result.1, Server.ofTransaction result.2) := by
  simp only [Server.dispatch, Server.dispatchWith, Server.ofTransaction, dispatch_client_transaction,
    Transaction.Server.dispatch]
  congr 2
  funext id
  split <;> rfl

theorem run_transaction (server : Transaction.Server)
    (schedule : List (Nat × Transaction.ScheduledRequest)) :
    let actual := (Server.ofTransaction server).run
      (schedule.map fun (id, client, request) => (id, client, liftRequest request))
    let expected := server.run (schedule.map Prod.snd)
    (actual.1.map State.Op.resp, actual.2) =
      (expected.1.map liftResponse, Server.ofTransaction expected.2) := by
  induction schedule generalizing server with
  | nil => rfl
  | cons input rest ih =>
    obtain ⟨id, client, request⟩ := input
    simp only [List.map_cons, Server.run, Server.runWith, Redis.runSchedule, dispatch_transaction,
      Transaction.Server.run]
    exact congrArg (fun (responses, final) =>
      (liftResponse (server.dispatch client request).1 :: responses, final))
      (ih (server.dispatch client request).2)

end Silmaril.Proofs.Servers.Redis.SessionTransaction
