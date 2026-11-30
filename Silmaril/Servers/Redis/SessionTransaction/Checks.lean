module

import Silmaril.Servers.Redis.SessionTransaction.Thms

namespace Silmaril.Servers.Redis.SessionTransaction

private def key : Key := [0]
private def after : Key := [1]
private def message : Bytes := [0, 255]

/-- A's first read sees B's intervening write in DB 0. SELECT takes effect at its
FIFO position. B stays in DB 1 with its own transaction and sees A's final write. -/
example :
    let result := Server.empty.run [
      (0, 0, .multi),
      (1, 0, .command (1, .session (.data (.get key)))),
      (2, 0, .command (2, .session (.data (.set key [2])))),
      (3, 0, .command (3, .session (.select 1))),
      (4, 0, .command (4, .session (.ping none))),
      (5, 0, .command (5, .session (.ping (some message)))),
      (6, 0, .command (6, .session (.echo message))),
      (7, 0, .command (7, .session (.data (.get key)))),
      (8, 0, .command (8, .session (.data (.set key [3])))),
      (9, 1, .command (9, .session (.data (.get key)))),
      (10, 1, .command (10, .session (.data (.set key [4])))),
      (11, 1, .command (11, .session (.select 1))),
      (12, 1, .command (12, .session (.data (.set key [5])))),
      (13, 1, .multi),
      (14, 1, .command (14, .session (.data (.get key)))),
      (15, 0, .exec), (16, 1, .exec)]
    (result.1.map State.Op.resp, result.2.session.databases 0 |>.bind (· key),
      result.2.session.connections 0, result.2.session.connections 1) =
      ([.ok, .queued, .queued, .queued, .queued, .queued, .queued, .queued, .queued,
        .immediate (.session (.data .null)), .immediate (.session (.data .ok)),
        .immediate (.session .ok), .immediate (.session (.data .ok)), .ok, .queued,
        .exec [.session (.data (.bulk [4])), .session (.data .ok), .session .ok, .session .pong,
          .session (.bulk message), .session (.bulk message), .session (.data (.bulk [5])),
          .session (.data .ok)],
        .exec [.session (.data (.bulk [3]))]], some (.string [2]), ⟨1⟩, ⟨1⟩) := rfl

/-- Handler failures occupy reply positions. Failed SELECTs retain DB 1 and the
writes on either side of the errors survive. -/
example :
    let result := Server.empty.run [
      (0, 0, .multi),
      (1, 0, .command (1, .session (.select 1))),
      (2, 0, .command (2, .session (.data (.set key [1])))),
      (3, 0, .command (3, .session (.data (.lpop key)))),
      (4, 0, .command (4, .session (.select 16))),
      (5, 0, .command (5, .handlerError .invalidSelectInteger)),
      (6, 0, .command (6, .handlerError .selectIntegerOutOfRange)),
      (7, 0, .command (7, .handlerError .pingWrongArity)),
      (8, 0, .command (8, .session (.data (.get key)))),
      (9, 0, .command (9, .session (.data (.set after [2])))),
      (10, 0, .exec),
      (11, 0, .command (11, .session (.data (.get after))))]
    (result.1.map State.Op.resp, result.2.session.databases 0 |>.bind (· after)) =
      ([.ok, .queued, .queued, .queued, .queued, .queued, .queued, .queued, .queued, .queued,
        .exec [.session .ok, .session (.data .ok), .session (.data (.error .wrongType)),
          .session (.error .databaseOutOfRange), .handlerError .invalidSelectInteger,
          .handlerError .selectIntegerOutOfRange, .handlerError .pingWrongArity,
          .session (.data (.bulk [1])), .session (.data .ok)],
        .immediate (.session (.data (.bulk [2])))], none) := rfl

/-- Command-table errors dirty the queue. DISCARD drops a queued SELECT. -/
example :
    let result := Server.empty.run [
      (0, 0, .multi), (1, 0, .rejected .selectWrongArity),
      (2, 0, .command (2, .session (.select 1))), (3, 0, .exec),
      (4, 0, .multi), (5, 0, .rejected .echoWrongArity),
      (6, 0, .command (6, .session (.ping none))), (7, 0, .exec),
      (8, 0, .multi), (9, 0, .command (9, .session (.select 1))), (10, 0, .discard)]
    (result.1.map State.Op.resp, result.2.session.connections 0, result.2.queues 0) =
      ([.ok, .error (.rejected .selectWrongArity), .queued, .error (.execAbort .previousErrors),
        .ok, .error (.rejected .echoWrongArity), .queued, .error (.execAbort .previousErrors),
        .ok, .queued, .ok], ⟨0⟩, .idle) := rfl

end Silmaril.Servers.Redis.SessionTransaction
