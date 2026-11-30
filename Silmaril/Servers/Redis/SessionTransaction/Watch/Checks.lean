module

import Silmaril.Servers.Redis.SessionTransaction.Watch.Thms

namespace Silmaril.Servers.Redis.SessionTransaction.Watch

private def key : Key := [0, 255]
private def queuedKey : Key := [1]
private def missing : Key := [2]

private def data (id : Nat) (command : Redis.Command) : Request :=
  .transaction (.command (id, .session (.data command)))

private def selectDb (id : Nat) (db : Int32) : Request :=
  .transaction (.command (id, .session (.select db)))

/-- Two clients share DB 0. A same-value SET aborts the watcher's queued write
and SELECT. The following empty EXEC succeeds. -/
example :
    let result := Server.empty.run [
      (0, 1, data 0 (.set key [7])), (1, 0, .watch key [key]),
      (2, 0, .transaction .multi), (3, 0, data 3 (.set queuedKey [8])),
      (4, 0, selectDb 4 1), (5, 1, data 5 (.set key [7])),
      (6, 0, .transaction .exec), (7, 0, .transaction .multi), (8, 0, .transaction .exec)]
    (result.1.map State.Op.resp, result.2.session.connections 0,
      result.2.session.databases 0 |>.bind (· queuedKey), result.2.watches 0) =
      ([.transaction (.immediate (.session (.data .ok))), .transaction .ok,
        .transaction .ok, .transaction .queued, .transaction .queued,
        .transaction (.immediate (.session (.data .ok))), .nullExec,
        .transaction .ok, .transaction (.exec [])], ⟨0⟩, none, .empty) := rfl

/-- Registration coalesces duplicates within a database and retains the two
registrations for the same byte key across SELECT. -/
example :
    let result := Server.empty.run [
      (0, 0, .watch key [key]), (1, 0, selectDb 1 1), (2, 0, .watch key [key])]
    result.2.watches 0 = .listening [⟨1, key⟩, ⟨0, key⟩] := rfl

/-- A queued SELECT routes the following SET and DEL to DB 1. They dirty only
the DB 1 listener even though the key is absent when EXEC finishes. -/
example :
    let result := Server.empty.run [
      (0, 0, .watch key []), (1, 1, selectDb 1 1), (2, 1, .watch key []),
      (3, 1, .transaction .multi), (4, 2, .transaction .multi),
      (5, 2, selectDb 5 1), (6, 2, data 6 (.set key [7])), (7, 2, data 7 (.del key [key])),
      (8, 2, .transaction .exec), (9, 0, .transaction .multi),
      (10, 0, .transaction .exec), (11, 1, .transaction .exec)]
    ((result.1.drop 8).map State.Op.resp, result.2.session.databases 1 |>.bind (· key)) =
      ([.transaction (.exec [.session .ok, .session (.data .ok), .session (.data (.integer 1))]),
        .transaction .ok, .transaction (.exec []), .nullExec], none) := rfl

/-- UNWATCH queues and occupies its FIFO reply position on a successful EXEC.
WATCH inside MULTI returns an error without poisoning the queue. -/
example :
    let result := Server.empty.run [
      (0, 0, .watch key []), (1, 0, .transaction .multi), (2, 0, .watch missing []),
      (3, 0, .unwatch 3), (4, 0, data 4 (.set key [7])), (5, 0, .transaction .exec),
      (6, 1, data 6 (.set key [7])), (7, 0, .transaction .multi), (8, 0, .transaction .exec)]
    (result.1.map State.Op.resp, result.2.watches 0) =
      ([.transaction .ok, .transaction .ok, .watchInsideMulti, .transaction .queued,
        .transaction .queued, .transaction (.exec [.session .ok, .session (.data .ok)]),
        .transaction (.immediate (.session (.data .ok))), .transaction .ok,
        .transaction (.exec [])], .empty) := rfl

/-- Queued UNWATCH cannot rescue a dirty watch. A command-table error wins if
the watch is also dirty. DISCARD and idle UNWATCH reset their watch scopes. -/
example :
    let result := Server.empty.run [
      (0, 0, .watch key []), (1, 0, .transaction .multi), (2, 0, .unwatch 2),
      (3, 1, data 3 (.set key [7])), (4, 0, .transaction .exec),
      (5, 0, .watch key []), (6, 0, .transaction .multi), (7, 0, .wrongArity .unwatch),
      (8, 1, data 8 (.set key [7])), (9, 0, .transaction .exec),
      (10, 0, .watch key []), (11, 0, .transaction .multi),
      (12, 0, .transaction .discard), (13, 1, data 13 (.set key [7])),
      (14, 0, .watch key []), (15, 1, data 15 (.set key [7])),
      (16, 0, .unwatch 16), (17, 0, .transaction .multi), (18, 0, .transaction .exec)]
    (result.1[4]?.map State.Op.resp, result.1[9]?.map State.Op.resp,
      result.1[18]?.map State.Op.resp) =
      (some .nullExec, some (.transaction (.error (.execAbort .previousErrors))),
        some (.transaction (.exec []))) := rfl

/-- Idle EXEC and DISCARD preserve a registration. A table rejection of EXEC
ends its watch scope even when there is no active transaction. -/
example :
    let watching := (Server.empty.dispatch 0 (.watch key [])).2
    let afterExec := watching.dispatch 0 (.transaction .exec)
    let afterDiscard := afterExec.2.dispatch 0 (.transaction .discard)
    let malformed := afterDiscard.2.dispatch 0
      (.transaction (.rejected (.transaction (.wrongArity .exec))))
    (afterExec.1, afterDiscard.1, afterDiscard.2.watches 0, malformed.1, malformed.2.watches 0) =
      (.transaction (.error .execWithoutMulti), .transaction (.error .discardWithoutMulti),
        .listening [⟨0, key⟩], .transaction (.error (.execAbort .wrongArity)), .empty) := rfl

/-- The notification boundary observes successful modifications, including
removing a list's last element. Missing DEL targets and reads emit no signals. -/
example :
    let store := (Store.empty.write key (some (.string [7]))).write queuedKey (some (.list [8] []))
    let signals := fun command => modifiedKeys store command (Redis.step store command).1
    [signals (.get key), signals (.get queuedKey), signals (.set key [7]),
      signals (.lpush key [8] []), signals (.lpop key), signals (.lpop missing),
      signals (.del missing [missing]), signals (.del missing [key, key, queuedKey, key]),
      signals (.lpush missing [8] []), signals (.lpop queuedKey)] =
      [[], [], [key], [], [], [], [], [key, queuedKey], [missing], [queuedKey]] := rfl

end Silmaril.Servers.Redis.SessionTransaction.Watch
