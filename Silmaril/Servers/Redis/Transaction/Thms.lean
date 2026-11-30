module

public import Silmaril.Servers.Redis.Transaction.Defs
public import Silmaril.Servers.Redis.Blocks.Thms
import Silmaril.Servers.Redis.Thms
import Silmaril.Proofs.Servers.Redis.Transaction.Dispatch

public section

namespace Silmaril.Servers.Redis.Transaction

/-- A clean EXEC is a single atomic transition. Its result is the ordered core reply list,
and the resulting state publishes the final store and clears the caller's queue. -/
theorem exec_atomic_iff (server : Server) (client : Nat) (queueRev : Block)
    (ready : server.clients client = .multi queueRev false) (reply : Response) (next : Server) :
    Server.atomic server (client, .exec) reply next ↔
      let result := run server.store queueRev.reverse
      (reply, next) = (.exec (result.1.map State.Op.resp),
        ⟨result.2, fun id => if id = client then .idle else server.clients id⟩) := by
  simp only [Server.atomic, State.Atomic.ofFun, Server.dispatch, ready, ClientState.dispatch,
    ClientState.toDispatch, ClientState.ofDispatch, Request.toDispatch, Dispatch.stepWith,
    Response.ofDispatch, eq_comm]

theorem dispatch_other_client (server : Server) (client other : Nat) (request : Request)
    (different : other ≠ client) :
    (server.dispatch client request).2.clients other = server.clients other := by
  simp [Server.dispatch, different]

/-- The reply positions and final store of this dispatch agree with its entire core block. -/
theorem dispatch_agrees (server : Server) (client : Nat) (request : Request) :
    let actual := server.dispatch client request
    let expected := run server.store ((server.clients client).executedBlock request)
    (actual.1.commandReplies, actual.2.store) = (expected.1.map State.Op.resp, expected.2) :=
  Proofs.Servers.Redis.Transaction.dispatch_agrees server client request

/-- In any supplied multi-client schedule, each request contributes one contiguous block.
An EXEC contributes its whole queue at the point where that client dispatches EXEC. -/
theorem run_agrees_blocks (server : Server) (schedule : List ScheduledRequest) :
    let actual := server.run schedule
    let expected := runBlocks server.store (server.executionBlocks schedule)
    (actual.1.flatMap Response.commandReplies, actual.2.store) =
      (expected.1.map State.Op.resp, expected.2) :=
  Proofs.Servers.Redis.Transaction.run_agrees_blocks server schedule

/-- With distinct executed command IDs, the projected schedule is an admissible
block-atomic observation with the same ordered core replies and final store. -/
theorem run_blockAtomic (server : Server) (schedule : List ScheduledRequest)
    (distinct : ((server.executionBlocks schedule).flatten.map Prod.fst).Nodup) :
    let actual := server.run schedule
    ∃ observation, blockAtomic server.store (server.executionBlocks schedule) observation ∧
      (actual.1.flatMap Response.commandReplies, actual.2.store) =
        (observation.1.map State.Op.resp, observation.2) :=
  ⟨_, ⟨distinct, _, List.Perm.refl _, rfl⟩, run_agrees_blocks server schedule⟩

/-- Flattening the executed blocks gives the same ordered core replies and final store. -/
theorem run_agrees_sequential (server : Server) (schedule : List ScheduledRequest) :
    let actual := server.run schedule
    let expected := run server.store (server.executionBlocks schedule).flatten
    (actual.1.flatMap Response.commandReplies, actual.2.store) =
      (expected.1.map State.Op.resp, expected.2) := by
  simpa only [runBlocks_eq_run] using run_agrees_blocks server schedule

/-- A failing handler contributes an error at its position and the remaining commands
start from the store just before that handler, including the effects of earlier commands. -/
theorem run_error_continues (store next : Store) (id : Nat) (command : Command)
    (tail : Block) (reason : ExecutionError) (failed : step store command = (.error reason, next)) :
    run store ((id, command) :: tail) =
      (⟨id, command, .error reason⟩ :: (run store tail).1, (run store tail).2) := by
  rw [error_preserves_store failed] at failed
  simp [runSchedule, failed]

end Silmaril.Servers.Redis.Transaction
