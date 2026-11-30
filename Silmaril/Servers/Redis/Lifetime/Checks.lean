module

import Silmaril.Servers.Redis.Lifetime.Thms

namespace Silmaril.Servers.Redis.Lifetime

private def key : Key := [0, 255]
private def other : Key := []
private def payload : Bytes := [13, 10, 0]
private def at100 : Millis := ⟨100, by decide⟩
private def at200 : Millis := ⟨200, by decide⟩
private def at201 : Millis := ⟨201, by decide⟩
private def empty : Database := Database.ofStore at100 Store.empty
private def stringDb : Database := (step empty (.core (.set key payload))).2

private def bytes (text : String) : Bytes := text.toUTF8.data.toList

private def run (db : Database) (commands : List Command) : List Reply × Database :=
  let (log, next) := Redis.runSchedule step db
    (commands.zipIdx.map fun (command, id) => (id, command))
  (log.map (·.resp), next)

example : parse [bytes "pExPiRe", key, [49, 0]] = .ok (.pexpire key [49, 0]) := rfl
example : parse [bytes "PEXPIRE", key, bytes "1", bytes "NX"] =
    .error .unsupportedExpiryForm := rfl
example : parse [bytes "pexpireat", key, bytes "200"] = .ok (.pexpireat key (bytes "200")) := rfl
example : parse [bytes "pttl", key] = .ok (.pttl key) := rfl
example : parse [bytes "persist", key] = .ok (.persist key) := rfl
example : parse [bytes "lpush", key, payload] = .ok (.core (.lpush key payload [])) := rfl

example : [bytes "0", bytes "9223372036854775807", bytes "-9223372036854775808"].map
    parseMilliseconds = [some 0, some 9223372036854775807, some (-9223372036854775808)] := by
  decide

example : ([[], [49, 0], [255]] ++
    ["+1", "01", "-0", " 1", "1 ", "-01", "-", "9223372036854775808", "-9223372036854775809"].map
      bytes).map parseMilliseconds = List.replicate 12 none := by decide

private def timedString : Database := (step stringDb (.pexpire key (bytes "100"))).2

example : (run stringDb [.pttl key, .persist key, .pexpire key (bytes "750"), .pttl key,
    .persist key, .pttl key, .persist key, .pttl other]).1 =
    [.integer (-1), .integer 0, .integer 1, .integer 750,
      .integer 1, .integer (-1), .integer 0, .integer (-2)] := by decide

example : (run stringDb [.pexpireat key (bytes "200"), .pttl key,
    .pexpireat key (bytes "100"), .pttl key, .pexpire key (bytes "0")]).1 =
    [.integer 1, .integer 100, .integer 1, .integer (-2), .integer 0] := by decide

example : (run stringDb [.pexpire key (bytes "0"), .core (.get key), .core (.set key payload),
    .pexpire key (bytes "-9223372036854775808"), .pttl key]).1 =
    [.integer 1, .null, .ok, .integer 1, .integer (-2)] := by decide

example : (run (timedString.advance at200) [.pttl key, .core (.get key), .persist key]).1 =
    [.integer 0, .bulk payload, .integer 1] := by decide

example : (step ((timedString.advance at200).cleanup .active key) (.pttl key)).1 = .integer (-2) :=
  by decide

example : let late := timedString.advance at201
    (late.entries key).isSome ∧ late.logicalStore key = none ∧
      (step late (.pttl key)).1 = .integer (-2) ∧ (step late (.pttl key)).2.entries key = none := by
  decide

example : ((timedString.advance at201).advance at100).now = at201 := by decide

example : let late := timedString.advance at201
    let badBytes := step late (.pexpireat key [49, 0])
    let overflow := step late (.pexpire key (bytes "9223372036854775807"))
    badBytes.1 = .error .integerOutOfRange ∧ badBytes.2.entries key = late.entries key ∧
      overflow.1 = .error .invalidExpireTime ∧ overflow.2.entries key = late.entries key := by
  decide

example : (run empty [.pexpire other (bytes "9223372036854775807"),
    .pexpireat other (bytes "9223372036854775808"), .pexpireat other (bytes "-1")]).1 =
    [.error .invalidExpireTime, .error .integerOutOfRange, .integer 0] := by decide

example : (run stringDb [.pexpire key (bytes "9223372036854775707"), .pttl key]).1 =
    [.integer 1, .integer 9223372036854775707] := by decide

example : (run timedString [.core (.lpush key payload []), .pttl key,
    .core (.set key []), .pttl key]).1 =
    [.error .wrongType, .integer 100, .ok, .integer (-1)] := by decide

example : (run empty [.core (.lpush key [] []), .pexpire key (bytes "100"),
    .core (.lpush key payload []), .core (.get key), .pttl key, .core (.lpop key),
    .pttl key, .core (.lpop key), .pttl key, .core (.lpush key [] []), .pttl key]).1 =
    [.integer 1, .integer 1, .integer 2, .error .wrongType, .integer 100, .bulk payload,
      .integer 100, .bulk [], .integer (-2), .integer 1, .integer (-1)] := by decide

example : (run (timedString.advance at201) [.core (.set other payload),
    .core (.del key [other, other, key]), .core (.lpush key payload []), .pttl key]).1 =
    [.ok, .integer 1, .integer 1, .integer (-1)] := by decide

end Silmaril.Servers.Redis.Lifetime
