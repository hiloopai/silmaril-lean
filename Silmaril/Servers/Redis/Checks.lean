module

import Silmaril.Servers.Redis.Kv.Thms
import Silmaril.Servers.Redis.Resp.Thms
import Silmaril.Servers.Redis.Syntax.Thms
import Silmaril.Servers.Redis.Thms

namespace Silmaril.Servers.Redis

private def bytes (s : String) : Bytes := s.toUTF8.data.toList
private def key : Key := [0, 255]
private def payload : Bytes := [13, 10, 255, 0]

/-! Binary keys, a payload containing CRLF, and a mixed-case command name. -/

private def setFrame : Bytes :=
  bytes "*3\r\n$3\r\nsEt\r\n$2\r\n" ++ key ++ bytes "\r\n$4\r\n" ++ payload ++ bytes "\r\n"

example : Resp.parseRequest setFrame = .ok (.set key payload) := rfl
example : Resp.Request setFrame (.set key payload) := (Resp.parseRequest_iff ..).mp rfl

example : Syntax.Parses [bytes "lPuSh", key, [], payload] (.lpush key [] [payload]) :=
  (Syntax.parse_iff _ _).mp (rfl)

example : Syntax.parse [bytes "LPOP", key, bytes "2"] = .error (.wrongArity .lpop) := rfl
example : Syntax.parse [bytes "PING"] = .error .unsupportedCommand := rfl
example : Syntax.parse [] = .error .missingCommand := rfl

example : Resp.parseRequest (setFrame.dropLast) = .error .malformedFrame := rfl
example : Resp.parseRequest (setFrame ++ [0]) = .error .trailingBytes := rfl
example : Resp.parseFrame? (setFrame ++ [0]) =
    some ([bytes "sEt", key, payload], [0]) := rfl
example : Resp.parseRequest (bytes "*2\r\n$3\r\nGET\r\n$02\r\nab\r\n") =
    .error .malformedFrame := rfl
example : Resp.parseRequest (bytes "*2\r\n$3\r\nGET\r\n$1\r\nab\r\n") =
    .error .malformedFrame := rfl
example : Resp.parseRequest (bytes "*2\r\n$3\r\nGET\r\n$3\r\nab\r\n") =
    .error .malformedFrame := rfl
example : Resp.parseRequest (bytes "*2\r\n$3\r\nGET\r\n$0\r\n\r\n") =
    .ok (.get []) := rfl
example : Resp.parseRequest (bytes "*1\r\n$3\r\nGET\r\n") =
    .error (.command (.wrongArity .get)) := rfl

/-! Pipelined input and a retry model over the caller's accumulated bytes. -/

private def getFrame : Bytes := bytes "*2\r\n$3\r\nGET\r\n$0\r\n\r\n"

example : (do
    let (first, suffix) ← Resp.readFrame (setFrame ++ getFrame ++ [0x2a])
    let (second, rest) ← Resp.readFrame suffix
    pure (first, second, rest)) =
    .ok ([bytes "sEt", key, payload], [bytes "GET", []], [0x2a]) := rfl

example : Resp.readFrame (setFrame ++ getFrame.dropLast) =
    .ok ([bytes "sEt", key, payload], getFrame.dropLast) := rfl

example : Resp.readFrame getFrame.dropLast = .error .incomplete := rfl
example : Resp.readFrame (getFrame.dropLast ++ [0x0a]) = .ok ([bytes "GET", []], []) := rfl
example : Resp.readFrame (getFrame.dropLast ++ [0x00]) = .error .invalid := rfl

example : (List.range setFrame.length).all (fun n =>
    match Resp.readFrame (setFrame.take n) with
    | .error .incomplete => true
    | _ => false) = true := rfl

/-! Canonical bytes and inclusive caps, tested without allocating boundary-sized payloads. -/

example : Resp.readFrame (bytes "*2147483647\r\n") = .error .incomplete := rfl
example : Resp.readFrame (bytes "*2147483648\r\n") = .error .invalid := rfl
example : Resp.readFrame (bytes "*1\r\n$536870912\r\n") = .error .incomplete := rfl
example : Resp.readFrame (bytes "*1\r\n$536870913\r\n") = .error .invalid := rfl
example : Resp.readFrame (bytes "*1\r\n$9223372036854775808\r\n") = .error .invalid := rfl
example : Resp.readFrame (bytes "*0\r\n") = .error .invalid := rfl
example : Resp.readFrame (bytes "*1\r\n$-1\r\n") = .error .invalid := rfl
example : Resp.readFrame (bytes "*+1\r\n") = .error .invalid := rfl
example : Resp.readFrame (bytes "*1\r") = .error .incomplete := rfl
example : Resp.readFrame (bytes "*1\rX") = .error .invalid := rfl

example : (Resp.parseRequest setFrame).map (fun command =>
    let (reply, store) := step Store.empty command
    (reply, (step store (.get key)).1)) = .ok (.ok, .bulk payload) := rfl

/-! List order, final pop, wrong-type state preservation, and repeated DEL keys. -/

example :
    let (log, final) := run Store.empty [(0, .lpush key [] [payload]), (1, .get key),
      (2, .lpop key), (3, .lpop key), (4, .lpop key)]
    (log.map State.Op.resp, final key) =
      ([.integer 2, .error .wrongType, .bulk payload, .bulk [], .null], none) := by decide

example : (run Store.empty [(0, .set key payload), (1, .lpush key [] []),
    (2, .lpop key), (3, .get key), (4, .del key [key, []])]).1.map State.Op.resp =
    [.ok, .error .wrongType, .error .wrongType, .bulk payload, .integer 1] := by decide

example : (run Store.empty [(0, .lpush key [] []), (1, .set key payload),
    (2, .get key)]).1.map State.Op.resp = [.integer 1, .ok, .bulk payload] := by decide

/-! Two overlapping clients. The ending store and the reply to occurrence 1 depend on the order. -/

private def writing : Invocation := ⟨0, 0, .set key payload, 0, 2⟩
private def deleting : Invocation := ⟨1, 1, .del key [], 1, 3⟩

example : concurrent Store.empty [writing, deleting]
    ([⟨0, writing.command, .ok⟩, ⟨1, deleting.command, .integer 1⟩],
     (Store.empty.write key (some (.string payload))).write key none) := by
  exact ⟨[writing, deleting], by unfold Linearization History.Valid Invocation.Precedes; decide,
    rfl⟩

example : concurrent Store.empty [writing, deleting]
    ([⟨1, deleting.command, .integer 0⟩, ⟨0, writing.command, .ok⟩],
     Store.empty.write key (some (.string payload))) := by
  exact ⟨[deleting, writing], by unfold Linearization History.Valid Invocation.Precedes; decide,
    rfl⟩

example :
    let later := { deleting with invoked := 3, returned := 4 }
    ¬ Linearization [writing, later] [later, writing] := by
  unfold Linearization History.Valid Invocation.Precedes
  decide

example :
    let pipelined := { deleting with client := writing.client }
    ¬ Linearization [writing, pipelined] [pipelined, writing] := by
  unfold Linearization History.Valid Invocation.Precedes
  decide

/-! API union admits mixed runs absent from the pointwise join. -/

private def mixed : List Command := [.set key payload, .lpush [] key []]
private def mixedResult : Observation := run Store.empty [(0, .set key payload),
  (1, .lpush [] key [])]

example : sequentialFragment (stringKV ∪ lists) Store.empty mixed mixedResult ∧
    ¬ (sequentialFragment stringKV ⊔ sequentialFragment lists) Store.empty mixed mixedResult := by
  constructor
  · refine ⟨?_, rfl⟩
    intro command member
    simp only [mixed, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> simp [stringKV, lists, Command.name]
  · rintro (⟨allowed, _⟩ | ⟨allowed, _⟩)
    · have impossible := allowed (.lpush [] key []) (by simp [mixed])
      simp [stringKV, Command.name] at impossible
    · have impossible := allowed (.set key payload) (by simp [mixed])
      simp [lists, Command.name] at impossible

end Silmaril.Servers.Redis
