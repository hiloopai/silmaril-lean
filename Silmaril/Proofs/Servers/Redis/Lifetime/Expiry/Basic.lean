module

public import Silmaril.Servers.Redis.Lifetime.Expiry.Defs

public section

namespace Silmaril.Proofs.Servers.Redis.Lifetime.Expiry

open Silmaril.Servers.Redis (Key Value)
open Silmaril.Servers.Redis.Lifetime (Database Millis maxMillis parseMilliseconds)
open Silmaril.Servers.Redis.Lifetime.Expiry

theorem step_ofLifetime (db : Database) (command : Servers.Redis.Lifetime.Command) :
    step db (Command.ofLifetime command) =
      let (reply, next) := Servers.Redis.Lifetime.step db command
      (.ok reply, next) := by
  have hflags : parseOptions [] = .ok .unconditional := rfl
  cases command with
  | core _ | persist _ | pttl _ => rfl
  | pexpire key argument | pexpireat key argument =>
    cases h : parseMilliseconds argument <;>
      simp only [Command.ofLifetime, step, hflags, h, Setter.milliseconds, Setter.base,
        Servers.Redis.Lifetime.step, Servers.Redis.Lifetime.step.setExpiry]; rfl

theorem seconds_conversion (argument : Int) :
    Setter.milliseconds .expire argument =
      if -9223372036854775 ≤ argument ∧ argument ≤ 9223372036854775 then
        some (1000 * argument) else none := by
  have h : (-((maxMillis + 1 : Nat) : Int) ≤ 1000 * argument ∧
      1000 * argument ≤ (maxMillis : Int)) ↔
      (-9223372036854775 ≤ argument ∧ argument ≤ 9223372036854775) := by
    unfold maxMillis
    omega
  simp only [Setter.milliseconds, h]

theorem ttl_of_pttl (db : Database) (key : Key) :
    step db (.query .ttl key) =
      let (reply, next) := Servers.Redis.Lifetime.step db (.pttl key)
      let rounded := match reply with
        | .integer n => .integer (if n < 0 then n else (roundSeconds n.toNat : Int))
        | _ => reply
      (.ok rounded, next) := by
  cases he : (db.cleanup .lookup key).entries key with
  | none =>
    simp [step, Query.step, Servers.Redis.Lifetime.step, Database.queryExpiry, he]
  | some entry =>
    cases entry with
    | mk value deadline =>
      cases deadline <;>
        simp [step, Query.step, Servers.Redis.Lifetime.step, Database.queryExpiry, he]

theorem gt_equal_keeps_entry (db : Database) (key : Key) (value : Value) (deadline : Millis)
    (h : db.visibleAt db.now key = some ⟨value, some deadline⟩) :
    db.applyExpiry key deadline.val (Guard.gt.allows deadline.val) =
      (.integer 0, db.cleanup .lookup key) := by
  have he : (db.cleanup .lookup key).entries key = some ⟨value, some deadline⟩ := by
    simpa [Database.cleanup, Database.write, Database.visibleAt] using h
  simp [Database.applyExpiry, deadline.property, he, Guard.allows, Option.any]

end Silmaril.Proofs.Servers.Redis.Lifetime.Expiry
