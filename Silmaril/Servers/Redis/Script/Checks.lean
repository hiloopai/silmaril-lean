module

import Silmaril.Servers.Redis.Script.Thms

namespace Silmaril.Servers.Redis.Script

private def bytes (s : String) : Bytes := s.toUTF8.data.toList

private abbrev pair : Scope := ⟨[bytes "a", bytes "b"], [bytes "one", bytes "two"]⟩

-- The corresponding Lua programs and client observations are in check_atomic_script.py.
private theorem twoWrites :
    let request : Eval := ⟨pair, .continue .call (.set (.key 0) (.arg 0))
      (.continue .call (.set (.key 1) (.arg 1)) (.returnCall .call (.get (.key 0))))⟩
    let result := request.run Store.empty
    (result.exit, result.calls.map State.Op.resp, result.store (bytes "a"), result.store (bytes "b")) =
      (.returned (.string (bytes "one")), [.ok, .ok, .bulk (bytes "one")],
        some (.string (bytes "one")), some (.string (bytes "two"))) := rfl

private theorem listHandlers :
    let scope : Scope := ⟨[bytes "items"], []⟩
    let request : Eval := ⟨scope, .continue .call (.lpush (.key 0) (.literal (bytes "tail"))
      [.literal (bytes "head")]) (.continue .call (.lpop (.key 0))
        (.returnCall .call (.del (.key 0) [.key 0])))⟩
    let result := request.run Store.empty
    (result.exit, result.exit.reply, result.calls.map State.Op.resp, result.store (bytes "items")) =
      (.returned (.number 1), .integer 1, [.integer 2, .bulk (bytes "head"), .integer 1], none) := rfl

private theorem unhandled :
    let request : Eval := ⟨pair, .continue .call (.set (.key 0) (.arg 0))
      (.continue .call (.lpop (.key 0)) (.returnCall .call (.set (.key 1) (.arg 1))))⟩
    let result := request.run Store.empty
    (result.exit, result.exit.reply, result.calls, result.store (bytes "a"), result.store (bytes "b")) =
      (.raised .wrongType, .error .wrongType,
        [⟨0, .set (bytes "a") (bytes "one"), .ok⟩, ⟨1, .lpop (bytes "a"), .error .wrongType⟩],
        some (.string (bytes "one")), none) := rfl

private theorem protectedDiscard :
    let request : Eval := ⟨pair, .continue .call (.set (.key 0) (.arg 0))
      (.continue .pcall (.lpop (.key 0)) (.returnCall .call (.set (.key 1) (.arg 1))))⟩
    let result := request.run Store.empty
    (result.exit, result.exit.reply, result.calls.map State.Op.resp,
      result.store (bytes "a"), result.store (bytes "b")) =
      (.returned .statusOk, .ok, [.ok, .error .wrongType, .ok],
        some (.string (bytes "one")), some (.string (bytes "two"))) := rfl

private def branch : Eval := ⟨pair, .ifError (.lpop (.key 0))
  (.continue .call (.set (.key 1) (.arg 1)) (.returnCall .call (.get (.key 1))))
  (.returnValue (.string (bytes "OK")))⟩

private theorem protectedBranch :
    let result := branch.run (Store.empty.write (bytes "a") (some (.string (bytes "one"))))
    (result.exit, result.calls.map State.Op.resp, result.store (bytes "b")) =
      (.returned (.string (bytes "two")), [.error .wrongType, .ok, .bulk (bytes "two")],
        some (.string (bytes "two"))) := rfl

private theorem protectedBranchOnMissing :
    let result := branch.run Store.empty
    (result.exit, result.exit.reply, result.calls.map State.Op.resp, result.store (bytes "b")) =
      (.returned (.string (bytes "OK")), .bulk (bytes "OK"), [.null], none) := rfl

private theorem returnedError :
    let request : Eval := ⟨pair, .returnCall .pcall (.lpop (.key 0))⟩
    let result := request.run (Store.empty.write (bytes "a") (some (.string (bytes "one"))))
    (result.exit, result.exit.reply) = (.returned (.errorTable .wrongType), .error .wrongType) := rfl

private theorem missingAndNil :
    let request : Eval := ⟨pair, .returnCall .call (.get (.key 0))⟩
    let noValue : Eval := ⟨pair, .returnValue .nil⟩
    let missing := (request.run Store.empty).exit
    let nil := (noValue.run Store.empty).exit
    (missing, missing.reply, nil, nil.reply) = (.returned (.boolean false), .null, .returned .nil, .null) := rfl

private theorem keyOperands :
    let scope : Scope := ⟨[], [[0, 255], [255, 0]]⟩
    let request : Eval := ⟨scope, .continue .call (.set (.literal (bytes "literal")) (.arg 1))
      (.returnCall .call (.set (.arg 0) (.arg 1)))⟩
    let result := request.run Store.empty
    (result.exit.reply, result.store (bytes "literal"), result.store [0, 255]) =
      (.ok, some (.string [255, 0]), some (.string [255, 0])) := rfl

end Silmaril.Servers.Redis.Script
