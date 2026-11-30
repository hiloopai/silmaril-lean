module

public import Silmaril.Servers.Redis.Lifetime.Expiry.Defs
import Silmaril.Proofs.Servers.Redis.Lifetime.Expiry.Basic

public section

namespace Silmaril.Servers.Redis.Lifetime.Expiry

theorem parse_ofLifetime (argv : List Bytes) (command : Lifetime.Command)
    (h : Lifetime.parse argv = .ok command) :
    parse argv = .ok (Command.ofLifetime command) := by
  simp [parse, h]

/-- Every original command gives the same reply and next database in the extended handler. -/
theorem step_ofLifetime (db : Database) (command : Lifetime.Command) :
    step db (Command.ofLifetime command) =
      let (reply, next) := Lifetime.step db command
      (.ok reply, next) :=
  Proofs.Servers.Redis.Lifetime.Expiry.step_ofLifetime db command

/-- The independently checked seconds conversion uses the same signed bounds
as dividing both C limits by 1000 with truncation toward zero. -/
theorem seconds_conversion (argument : Int) :
    Setter.milliseconds .expire argument =
      if -9223372036854775 ≤ argument ∧ argument ≤ 9223372036854775 then
        some (1000 * argument) else none :=
  Proofs.Servers.Redis.Lifetime.Expiry.seconds_conversion argument

/-- TTL rounds the nonnegative PTTL result and preserves both sentinels and the
database returned by lookup. -/
theorem ttl_of_pttl (db : Database) (key : Key) :
    step db (.query .ttl key) =
      let (reply, next) := Lifetime.step db (.pttl key)
      let rounded := match reply with
        | .integer n => .integer (if n < 0 then n else (roundSeconds n.toNat : Int))
        | _ => reply
      (.ok rounded, next) :=
  Proofs.Servers.Redis.Lifetime.Expiry.ttl_of_pttl db key

/-- A visible key keeps its existing deadline when GT compares it to an equal
proposal, including when its existing deadline equals the command snapshot. -/
theorem gt_equal_keeps_entry (db : Database) (key : Key) (value : Value) (deadline : Millis)
    (h : db.visibleAt db.now key = some ⟨value, some deadline⟩) :
    db.applyExpiry key deadline.val (Guard.gt.allows deadline.val) =
      (.integer 0, db.cleanup .lookup key) :=
  Proofs.Servers.Redis.Lifetime.Expiry.gt_equal_keeps_entry db key value deadline h

end Silmaril.Servers.Redis.Lifetime.Expiry
