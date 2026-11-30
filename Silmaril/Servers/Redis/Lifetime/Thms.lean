module

public import Silmaril.Servers.Redis.Lifetime.Defs
import Silmaril.Proofs.Servers.Redis.Lifetime.Basic

public section

namespace Silmaril.Servers.Redis.Lifetime

theorem advance_mono (db : Database) (now : Millis) : db.now.val ≤ (db.advance now).now.val :=
  Proofs.Servers.Redis.Lifetime.advance_mono db now

theorem step_now (db : Database) (command : Command) : (step db command).2.now = db.now :=
  Proofs.Servers.Redis.Lifetime.step_now db command

/-- Lookup cleanup preserves the entire logical view, including deadlines,
at the current and every later snapshot. -/
theorem lookup_cleanup_visibleAt (db : Database) (key : Key) (now : Millis)
    (h : db.now.val ≤ now.val) :
    (db.cleanup .lookup key).visibleAt now = db.visibleAt now :=
  Proofs.Servers.Redis.Lifetime.lookup_cleanup_visibleAt db key now h

/-- An active sample may remove a key exactly at its deadline, when lookup
would still see it. At every strictly later snapshot the logical views agree. -/
theorem active_cleanup_visibleAt (db : Database) (key : Key) (now : Millis)
    (h : db.now.val < now.val) :
    (db.cleanup .active key).visibleAt now = db.visibleAt now :=
  Proofs.Servers.Redis.Lifetime.active_cleanup_visibleAt db key now h

theorem logicalStore_ofStore (now : Millis) (store : Store) :
    (Database.ofStore now store).logicalStore = store :=
  Proofs.Servers.Redis.Lifetime.logicalStore_ofStore now store

/-- Every core step from a deadline-free database yields the old reply and
the embedded old next store at the same snapshot. -/
theorem step_core_ofStore (now : Millis) (store : Store) (command : Redis.Command) :
    step (Database.ofStore now store) (.core command) =
      let result := Redis.step store command
      (Reply.ofCore result.1, Database.ofStore now result.2) :=
  Proofs.Servers.Redis.Lifetime.step_core_ofStore now store command

end Silmaril.Servers.Redis.Lifetime
