module

import Silmaril.Servers.Redis.Lifetime.Expiry.Thms

namespace Silmaril.Servers.Redis.Lifetime.Expiry

private def bytes (text : String) : Bytes := text.toUTF8.data.toList
private def key : Key := [0, 255]
private def value : Value := .string [13, 10, 0]
private def at100 : Millis := ⟨100, by decide⟩
private def at808 : Millis := ⟨808, by decide⟩
private def at1500 : Millis := ⟨1500, by decide⟩
private def at1501 : Millis := ⟨1501, by decide⟩
private def empty : Database := Database.ofStore at100 Store.empty
private def persistent : Database := empty.write key (some ⟨value, none⟩)

private def set (setter : Setter) (argument : String) (options : List String := []) : Command :=
  .setExpiry setter key (bytes argument) (options.map bytes)

private def run (db : Database) (commands : List Command) : List Reply × Database :=
  let (log, next) := Redis.runSchedule step db
    (commands.zipIdx.map fun (command, id) => (id, command))
  (log.map (·.resp), next)

example : parse [bytes "eXpIrE", key, bytes "1", bytes "XX", bytes "gT"] =
    .ok (.setExpiry .expire key (bytes "1") [bytes "XX", bytes "gT"]) := rfl
example : parse [bytes "EXPIREAT", key, bytes "-1"] = .ok (set .expireat "-1") := rfl
example : parse [bytes "PEXPIREAT", key, bytes "200", bytes "LT"] =
    .ok (set .pexpireat "200" ["LT"]) := rfl
example : parse [bytes "ttl", key] = .ok (.query .ttl key) := rfl
example : parse [bytes "expiretime", key] = .ok (.query .expiretime key) := rfl
example : parse [bytes "pexpiretime", key] = .ok (.query .pexpiretime key) := rfl
example : parse [bytes "expire", key] = .error (.wrongArity (bytes "EXPIRE")) := rfl
example : parse [bytes "ttl", key, bytes "XX"] = .error (.wrongArity (bytes "TTL")) := rfl

example : ([[], ["NX", "nX"], ["XX"], ["GT", "Gt"], ["LT"], ["GT", "XX", "XX"], ["xx", "LT"]].map
    fun options => parseOptions (options.map bytes)) =
    [.ok .unconditional, .ok .nx, .ok .xx, .ok .gt, .ok .lt, .ok .xxGt, .ok .xxLt] := rfl

example : ([["NX", "XX"], ["GT", "NX"], ["NX", "LT"], ["GT", "LT"], ["GT", "LT", "NX", "XX"],
    ["NX", "LT", "first", "second"], [" NX"], [""]].map
    fun options => parseOptions (options.map bytes)) =
    [.error .nxConflict, .error .nxConflict, .error .nxConflict, .error .comparisonConflict,
      .error .nxConflict, .error (.unsupported (bytes "first")),
      .error (.unsupported (bytes " NX")), .error (.unsupported [])] := rfl

example : parseOptions [bytes "nX" ++ [0, 255]] = .ok .nx := rfl
example : parseOptions [bytes "G" ++ [0, 84]] = .error (.unsupported (bytes "G")) := rfl

private def queryAll : List Command :=
  [.query .ttl key, .query .pttl key, .query .expiretime key, .query .pexpiretime key]

example : (run empty (queryAll ++ [set .expire "1" ["NX"], set .expireat "1" ["LT"],
    set .pexpire "1" ["XX"], set .pexpireat "1" ["GT"]])).1 =
    List.replicate 4 (.ok (.integer (-2))) ++ List.replicate 4 (.ok (.integer 0)) := rfl

example : (run persistent (queryAll ++ [set .expire "1" ["GT"], set .expireat "-1" ["LT", "XX"],
    set .pexpireat "0" ["XX"], set .expire "0" ["LT"]] ++ queryAll)).1 =
    List.replicate 4 (.ok (.integer (-1))) ++
      [.ok (.integer 0), .ok (.integer 0), .ok (.integer 0), .ok (.integer 1)] ++
      List.replicate 4 (.ok (.integer (-2))) := rfl

example : (run persistent [set .expire "2" ["NX"], set .expire "3" ["NX"],
    set .expireat "2" ["LT", "XX"], set .pexpire "1900" ["GT", "XX"],
    set .pexpireat "2001" ["GT", "XX"], .query .pexpiretime key]).1 =
    [.ok (.integer 1), .ok (.integer 0), .ok (.integer 1), .ok (.integer 0),
      .ok (.integer 1), .ok (.integer 2001)] := rfl

example : (run persistent [set .pexpire "499", .query .ttl key, .query .expiretime key,
    set .pexpire "500", .query .ttl key, .query .expiretime key,
    set .pexpireat "1499", .query .expiretime key, set .pexpireat "1500",
    .query .expiretime key]).1 =
    [.ok (.integer 1), .ok (.integer 0), .ok (.integer 1), .ok (.integer 1),
      .ok (.integer 1), .ok (.integer 1), .ok (.integer 1), .ok (.integer 1),
      .ok (.integer 1), .ok (.integer 2)] := rfl

example : (run (persistent.advance at808) [set .expire "9223372036854775" ["NX"],
    set .expire "-9223372036854776" ["XX"], set .expireat "9223372036854776",
    set .expireat "9223372036854775", .query .pexpiretime key,
    set .pexpireat "9223372036854775807", .query .expiretime key,
    set .expireat "-9223372036854775" ["LT"], .query .ttl key]).1 =
    [.ok (.error .invalidExpireTime), .ok (.error .invalidExpireTime),
      .ok (.error .invalidExpireTime), .ok (.integer 1), .ok (.integer 9223372036854775000),
      .ok (.integer 1), .ok (.integer 9223372036854776), .ok (.integer 1),
      .ok (.integer (-2))] := rfl

private def volatile : Database := (step persistent (set .pexpireat "1500")).2

example : (run (volatile.advance at1500) (queryAll ++ [set .pexpire "0" ["GT", "XX"],
    set .pexpireat "1500" ["LT"], set .pexpire "0" ["NX"], .query .pttl key,
    set .pexpire "0" ["XX"], .query .ttl key])).1 =
    [.ok (.integer 0), .ok (.integer 0), .ok (.integer 2), .ok (.integer 1500),
      .ok (.integer 0), .ok (.integer 0), .ok (.integer 0), .ok (.integer 0),
      .ok (.integer 1), .ok (.integer (-2))] := rfl

example : let late := volatile.advance at1501
    let bad := run late [set .expire "bad" ["NX", "XX", "unknown"],
      set .expireat "bad" ["NX", "GT"], set .pexpire "bad" ["GT", "LT"],
      set .pexpireat "9223372036854775808" ["LT"],
      set .expire "9223372036854775807" ["NX"], set .pexpire "9223372036854775807" ["XX"]]
    let valid := step bad.2 (set .expire "1" ["NX"])
    (bad.1, bad.2.entries key, valid.1, valid.2.entries key) =
      ([.error (.unsupported (bytes "unknown")), .error .nxConflict, .error .comparisonConflict,
        .ok (.error .integerOutOfRange), .ok (.error .invalidExpireTime),
        .ok (.error .invalidExpireTime)], some ⟨value, some at1500⟩, .ok (.integer 0), none) := rfl

end Silmaril.Servers.Redis.Lifetime.Expiry
