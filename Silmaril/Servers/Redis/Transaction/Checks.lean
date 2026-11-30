module

import Silmaril.Servers.Redis.Transaction.Thms

namespace Silmaril.Servers.Redis.Transaction

private def key : Key := [0]
private def listKey : Key := [1]
private def absent : Key := [2]

/-- Client 1 reads before EXEC and queues its own read. Client 0 sees client 1's
intervening write, and client 1's later EXEC sees the final value of client 0's block. -/
example :
    let schedule : List ScheduledRequest := [
      (0, .multi), (0, .command 0 (.get key)), (0, .command 1 (.set key [1])),
      (0, .command 2 (.set key [2])), (1, .command 3 (.get key)),
      (1, .command 4 (.set key [3])), (1, .multi), (1, .command 5 (.get key)),
      (0, .exec), (1, .exec)]
    let result := Server.empty.run schedule
    (result.1, result.2.store key, result.2.clients 0, result.2.clients 1) =
      ([.ok, .queued, .queued, .queued, .immediate .null, .immediate .ok,
        .ok, .queued, .exec [.bulk [3], .ok, .ok], .exec [.bulk [2]]],
        some (.string [2]), .idle, .idle) := rfl

/-- WRONGTYPE takes its place in the reply array. The earlier SET survives and the
later list commands run, leaving the remaining list element in the store. -/
example :
    let result := Server.empty.run [
      (0, .multi), (0, .command 0 (.set key [1])), (0, .command 1 (.lpop key)),
      (0, .command 2 (.lpush listKey [2] [[3]])), (0, .command 3 (.lpop listKey)),
      (0, .command 4 (.del absent [absent])), (0, .exec)]
    (result.1, result.2.store key, result.2.store listKey) =
      ([.ok, .queued, .queued, .queued, .queued, .queued,
        .exec [.ok, .error .wrongType, .integer 2, .bulk [3], .integer 0]],
        some (.string [1]), some (.list [2] [])) := rfl

example :
    let queue : Block := [(0, .set key [1])]
    let dirty := ClientState.multi queue true
    dirty.dispatch Store.empty (.command 1 (.set key [2])) = (.queued, dirty, Store.empty) := rfl

example :
    let result := Server.empty.run [
      (0, .multi), (0, .command 0 (.set key [1])), (0, .rejected .unknownCommand),
      (0, .command 1 (.set key [2])), (0, .exec), (0, .command 2 (.get key))]
    (result.1, result.2.clients 0) =
      ([.ok, .queued, .error (.rejected .unknownCommand), .queued,
        .error (.execAbort .previousErrors), .immediate .null], .idle) := rfl

example :
    (Server.empty.run [
      (0, .multi), (0, .rejected (.wrongArity (.core .get))), (1, .multi), (0, .exec),
      (1, .exec)]).1 =
      [.ok, .error (.rejected (.wrongArity (.core .get))), .ok,
        .error (.execAbort .previousErrors), .exec []] := rfl

example :
    (Server.empty.run [
      (0, .multi), (0, .command 0 (.set key [1])), (0, .multi), (0, .exec),
      (0, .command 1 (.get key))]).1 =
      [.ok, .queued, .error .nestedMulti, .exec [.ok], .immediate (.bulk [1])] := rfl

example :
    (Server.empty.run [
      (0, .multi), (0, .command 0 (.set key [1])), (0, .rejected (.wrongArity .discard)),
      (0, .discard), (0, .command 1 (.get key)), (0, .exec), (0, .discard)]).1 =
      [.ok, .queued, .error (.rejected (.wrongArity .discard)), .ok, .immediate .null,
        .error .execWithoutMulti, .error .discardWithoutMulti] := rfl

example :
    (Server.empty.run [
      (0, .multi), (0, .command 0 (.set key [1])), (0, .rejected (.wrongArity .multi)),
      (0, .exec)]).1 =
      [.ok, .queued, .error (.rejected (.wrongArity .multi)), .error (.execAbort .previousErrors)] := rfl

example :
    (Server.empty.run [
      (0, .multi), (0, .command 0 (.set key [1])), (0, .rejected (.wrongArity .exec)),
      (0, .command 1 (.get key)), (0, .rejected (.wrongArity .exec)), (0, .exec)]).1 =
      [.ok, .queued, .error (.execAbort .wrongArity), .immediate .null,
        .error (.execAbort .wrongArity), .error .execWithoutMulti] := rfl

end Silmaril.Servers.Redis.Transaction
