module

import Silmaril.Servers.Redis.Resp.Defs
import Silmaril.Servers.Redis.Session.Thms

namespace Silmaril.Servers.Redis.Session

private def bytes (s : String) : Bytes := s.toUTF8.data.toList
private def key : Key := [0, 255]
private def payload : Bytes := [0, 255, 13, 10]

section ControlArgv

example : stepArgv ServerState.empty 0 [bytes "pInG"] = (.ok .pong, ServerState.empty) := rfl
example : stepArgv ServerState.empty 0 [bytes "PING", []] =
    (.ok (.bulk []), ServerState.empty) := rfl
example : stepArgv ServerState.empty 0 [bytes "PING", payload] =
    (.ok (.bulk payload), ServerState.empty) := rfl
example : stepArgv ServerState.empty 0 [bytes "ECHO", []] =
    (.ok (.bulk []), ServerState.empty) := rfl
example : stepArgv ServerState.empty 0 [bytes "eChO", payload] =
    (.ok (.bulk payload), ServerState.empty) := rfl

example : stepArgv ServerState.empty 0 [bytes "SELECT"] =
    (.error (.wrongArity .select), ServerState.empty) := rfl
example : stepArgv ServerState.empty 0 [bytes "SELECT", bytes "bad", []] =
    (.error (.wrongArity .select), ServerState.empty) := rfl
example : stepArgv ServerState.empty 0 [bytes "PING", [], []] =
    (.error (.wrongArity .ping), ServerState.empty) := rfl
example : stepArgv ServerState.empty 0 [bytes "ECHO"] =
    (.error (.wrongArity .echo), ServerState.empty) := rfl
example : stepArgv ServerState.empty 0 [bytes "ECHO", [], []] =
    (.error (.wrongArity .echo), ServerState.empty) := rfl

example : (["", "-0", "00", "01", "+1", " 1", "1 ", "1\x00", "-", "9223372036854775808",
    "-9223372036854775809"].map fun s => parseIndex (bytes s)) =
    List.replicate 11 (.error .invalidInteger) := rfl
example : parseIndex [255] = .error .invalidInteger := rfl
example : (["-2147483649", "2147483648", "-9223372036854775808", "9223372036854775807"].map
    fun s => parseIndex (bytes s)) = List.replicate 4 (.error .integerOutOfRange) := rfl
example : (["-2147483648", "-1", "16", "2147483647"].map fun s =>
    (stepArgv ServerState.empty 0 [bytes "SELECT", bytes s]).1) =
    List.replicate 4 (.ok (.error .databaseOutOfRange)) := rfl

example : stepArgv ServerState.empty 0 [bytes "SELECT", bytes "16"] =
    (.ok (.error .databaseOutOfRange), ServerState.empty) := rfl
example :
    let (reply, s) := stepArgv ServerState.empty 1 [bytes "sElEcT", bytes "15"]
    (reply, (s.connections 1).db, (s.connections 2).db) = (.ok .ok, 15, 0) := rfl

end ControlArgv

section MissingStores

private def partialState : ServerState Store := { ServerState.empty with databases := fun _ => none }

example : stepArgv partialState 0 [bytes "SELECT", bytes "1"] =
    (.ok (.error (.missingStore 1)), partialState) := rfl
example : stepArgv partialState 0 [bytes "GET", key] =
    (.ok (.error (.missingStore 0)), partialState) := rfl
example : stepArgv partialState 0 [bytes "SELECT", bytes "16"] =
    (.ok (.error .databaseOutOfRange), partialState) := rfl

end MissingStores

section DataArgv

example : parse [] = .error (.core .missingCommand) := rfl
example : parse [bytes "HELLO"] = .error (.core .unsupportedCommand) := rfl
example : parse [bytes "GET"] = .error (.core (.wrongArity .get)) := rfl
example : parse [bytes "gEt", key] = .ok (.data (.get key)) := rfl
example : parse [bytes "sEt", key, payload] = .ok (.data (.set key payload)) := rfl
example : parse [bytes "DEL", key, key] = .ok (.data (.del key [key])) := rfl
example : parse [bytes "LPUSH", key, [], payload] = .ok (.data (.lpush key [] [payload])) := rfl
example : parse [bytes "LPOP", key] = .ok (.data (.lpop key)) := rfl

end DataArgv

section MultiClient

/-- Framing hands the argv to the session without losing the pipelined suffix. -/
example :
    let input := bytes "*2\r\n$6\r\nSELECT\r\n$1\r\n1\r\n*1\r\n$4\r\nPING\r\n"
    (Resp.parseFrame? input).map (fun (argv, suffix) =>
      let (reply, next) := stepArgv ServerState.empty 4 argv
      (reply, (next.connections 4).db, suffix)) =
        some (.ok .ok, 1, bytes "*1\r\n$4\r\nPING\r\n") := rfl

/-- The same key in two databases, followed by two clients sharing one database. -/
example :
    let (log, final) := run ServerState.empty [
      (0, ⟨1, .data (.set key [])⟩),
      (1, ⟨1, .select 1⟩),
      (2, ⟨1, .data (.get key)⟩),
      (3, ⟨1, .data (.set key payload)⟩),
      (4, ⟨2, .data (.get key)⟩),
      (5, ⟨2, .select 1⟩),
      (6, ⟨2, .data (.get key)⟩),
      (7, ⟨2, .data (.del key [key])⟩),
      (8, ⟨1, .select 16⟩),
      (9, ⟨1, .data (.get key)⟩),
      (10, ⟨1, .select 0⟩),
      (11, ⟨1, .data (.get key)⟩)]
    (log.map State.Op.resp, (final.connections 1).db, (final.connections 2).db) =
      ([.data .ok, .ok, .data .null, .data .ok, .data (.bulk []), .ok, .data (.bulk payload),
        .data (.integer 1), .error .databaseOutOfRange, .data .null, .ok, .data (.bulk [])], 0, 1) := rfl

/-- The same key holds a string in the default database and a list in database 1. -/
example :
    let (log, _) := run ServerState.empty [
      (0, ⟨1, .select 1⟩),
      (1, ⟨1, .data (.lpush key [] [payload])⟩),
      (2, ⟨2, .data (.set key payload)⟩),
      (3, ⟨1, .data (.get key)⟩),
      (4, ⟨2, .data (.get key)⟩),
      (5, ⟨1, .data (.lpop key)⟩),
      (6, ⟨1, .data (.lpop key)⟩),
      (7, ⟨1, .data (.lpop key)⟩)]
    log.map State.Op.resp =
      [.ok, .data (.integer 2), .data .ok, .data (.error .wrongType), .data (.bulk payload),
        .data (.bulk payload), .data (.bulk []), .data .null] := rfl

end MultiClient
end Silmaril.Servers.Redis.Session
