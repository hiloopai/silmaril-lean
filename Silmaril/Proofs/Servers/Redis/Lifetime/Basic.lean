module

public import Silmaril.Servers.Redis.Lifetime.Defs

public section

namespace Silmaril.Proofs.Servers.Redis.Lifetime

open Silmaril.Servers.Redis.Lifetime
open Silmaril.Servers.Redis (Key Store)

theorem advance_mono (db : Database) (now : Millis) : db.now.val ≤ (db.advance now).now.val := by
  unfold Database.advance
  split <;> simp_all

private theorem cleanup_keys_now (db : Database) (keys : List Key) :
    (keys.foldl (fun db key => db.cleanup .lookup key) db).now = db.now := by
  induction keys generalizing db with
  | nil => rfl
  | cons key keys ih => exact ih (db.cleanup .lookup key)

private theorem setExpiry_now (db : Database) (key : Key)
    (argument : Silmaril.Servers.Redis.Bytes) (base : Millis) :
    (step.setExpiry db key argument base).2.now = db.now := by
  unfold step.setExpiry
  split
  · rfl
  · unfold Database.applyExpiry
    split <;> try rfl
    dsimp only
    split <;> rfl

theorem step_now (db : Database) (command : Command) : (step db command).2.now = db.now := by
  cases command with
  | core command =>
    simp only [step, stepCore]
    exact cleanup_keys_now db (coreKeys command)
  | pexpire key argument => exact setExpiry_now db key argument db.now
  | pexpireat key argument => exact setExpiry_now db key argument ⟨0, by decide⟩
  | pttl key => rfl
  | persist key =>
    simp only [step]
    split <;> rfl

private theorem cleanup_visibleAt (db : Database) (check : ExpiryCheck) (key : Key)
    (now : Millis)
    (h : ∀ entry : Entry, entry.expired check db.now = true → entry.expired .lookup now = true) :
    (db.cleanup check key).visibleAt now = db.visibleAt now := by
  funext k
  by_cases hk : k = key
  · subst k
    cases he : db.entries key with
    | none => simp [Database.cleanup, Database.write, Database.visibleAt, he]
    | some entry =>
      cases hc : entry.expired check db.now
      · simp [Database.cleanup, Database.write, Database.visibleAt, Option.filter, he, hc]
      · simp [Database.cleanup, Database.write, Database.visibleAt, Option.filter, he, hc, h entry hc]
  · simp [Database.cleanup, Database.write, Database.visibleAt, hk]

theorem lookup_cleanup_visibleAt (db : Database) (key : Key) (now : Millis)
    (h : db.now.val ≤ now.val) :
    (db.cleanup .lookup key).visibleAt now = db.visibleAt now := by
  apply cleanup_visibleAt
  intro entry he
  cases hd : entry.deadline with
  | none => simp [Entry.expired, hd] at he
  | some deadline =>
    rw [Entry.expired, hd] at he ⊢
    exact decide_eq_true (Nat.lt_of_lt_of_le (of_decide_eq_true he) h)

theorem active_cleanup_visibleAt (db : Database) (key : Key) (now : Millis)
    (h : db.now.val < now.val) :
    (db.cleanup .active key).visibleAt now = db.visibleAt now := by
  apply cleanup_visibleAt
  intro entry he
  cases hd : entry.deadline with
  | none => simp [Entry.expired, hd] at he
  | some deadline =>
    rw [Entry.expired, hd] at he ⊢
    exact decide_eq_true (Nat.lt_of_le_of_lt (of_decide_eq_true he) h)

theorem logicalStore_ofStore (now : Millis) (store : Store) :
    (Database.ofStore now store).logicalStore = store := by
  funext key
  cases h : store key <;> simp [Database.logicalStore, Database.visibleAt, Database.ofStore,
    Entry.expired, h]

private theorem cleanup_ofStore (now : Millis) (store : Store) (key : Key) :
    (Database.ofStore now store).cleanup .lookup key = Database.ofStore now store := by
  let db := Database.ofStore now store
  change db.cleanup .lookup key = db
  have hf : (db.entries key).filter (fun entry => !entry.expired .lookup db.now) =
      db.entries key := by
    cases h : store key <;> simp [db, Database.ofStore, Option.filter, Entry.expired, h]
  rw [Database.cleanup, hf]
  cases db with
  | mk now entries =>
    simp only [Database.write, Database.mk.injEq, true_and]
    funext k
    by_cases hk : k = key
    · simp [hk]
    · simp [hk]

private theorem cleanup_keys_ofStore (now : Millis) (store : Store) (keys : List Key) :
    keys.foldl (fun db key => db.cleanup .lookup key) (Database.ofStore now store) =
      Database.ofStore now store := by
  induction keys with
  | nil => rfl
  | cons key keys ih => simpa only [List.foldl_cons, cleanup_ofStore] using ih

theorem step_core_ofStore (now : Millis) (store : Store) (command : Silmaril.Servers.Redis.Command) :
    step (Database.ofStore now store) (.core command) =
      let result := Silmaril.Servers.Redis.step store command
      (Reply.ofCore result.1, Database.ofStore now result.2) := by
  have hs : (Database.ofStore now store).store = store := by
    funext key
    cases h : store key <;> simp [Database.store, Database.ofStore, h]
  have hd (key : Key) : coreDeadline command (Database.ofStore now store) key = none := by
    cases h : store key <;> cases command <;> simp [coreDeadline, Database.ofStore, h]
  rw [step, stepCore, cleanup_keys_ofStore]
  simp only [hs, hd]
  cases Silmaril.Servers.Redis.step store command
  rfl

end Silmaril.Proofs.Servers.Redis.Lifetime
