module

public import Silmaril.Servers.Redis.ClockedTransaction.Effects.Defs
public import Silmaril.Servers.Redis.ClockedTransaction.Thms
public import Silmaril.Servers.Redis.ClockedSession.Thms
public import Silmaril.Servers.Redis.Data.ClockedStore.Thms

public section

namespace Silmaril.Proofs.Servers.Redis.ClockedTransaction.Effects

open Silmaril.Servers.Redis
open Silmaril.Servers.Redis.ClockedTransaction (Handler ExecutedSlot)
open Silmaril.Servers.Redis.ClockedTransaction.Effects
open ClockedSession (Server)
open Data (Limits)
open Data.ClockedStore (Database ValueCommand Response)
open Lifetime (maxMillis)
open Lifetime.Expiry (Guard)

private theorem mapped_slot (classified : Except Exclusion (List Effect)) (slot : ExecutedSlot)
    {result : Result} (h : classified.map (fun effects => ⟨slot, effects⟩) = .ok result) :
    result.slot = slot := by
  cases classified with
  | error => simp [Except.map] at h
  | ok effects =>
    simp only [Except.map, Except.ok.injEq] at h
    rw [← h]

theorem execute_erases (limits : Limits) (s : Server) (origin : Invocation Handler)
    {result : Result} (h : execute limits s origin = .ok result) :
    result.slot = ⟨origin, (ClockedTransaction.execute limits s origin.client origin.command).1,
      (ClockedTransaction.execute limits s origin.client origin.command).2⟩ := by
  unfold execute at h
  generalize ClockedTransaction.execute limits s origin.client origin.command = pair at h ⊢
  cases pair
  exact mapped_slot _ _ h

theorem execute_data (limits : Limits) (s : Server) (origin : Invocation Handler)
    (command : Data.ClockedStore.Command)
    (handler : origin.command = .session (.session (.data command)))
    {before : Database} (selected : s.database (s.session.connections origin.client).db = some before) :
    let execution := ClockedTransaction.execute limits s origin.client origin.command
    let (reply, after) := Data.ClockedStore.step limits before command
    execute limits s origin =
      (dataEffects (s.session.connections origin.client).db before command reply after).map
        (fun effects => ⟨⟨origin, execution.1, execution.2⟩, effects⟩) := by
  have spec := ClockedTransaction.execute_data limits origin.client command selected
  generalize hb : ClockedTransaction.execute limits s origin.client
    (.session (.session (.data command))) = pair at spec
  generalize hd : Data.ClockedStore.step limits before command = outcome at spec
  obtain ⟨reply, next⟩ := pair
  obtain ⟨expected, after⟩ := outcome
  obtain ⟨rfl, hdb, _⟩ := by simpa only [Prod.mk.injEq, Option.some.injEq] using spec
  simp [execute, handler, hb, selected, hdb]

private theorem expired_iff (before : Database) (key : Key) (check : Lifetime.ExpiryCheck) :
    expired before key check = true ↔
      ∃ value deadline, before.entries key = some ⟨value, some deadline⟩ ∧
        Lifetime.deadlineExpired (some deadline) check before.now = true := by
  cases h : before.entries key with
  | none => simp [expired, Database.deadline, h]
  | some entry =>
    obtain ⟨value, deadline⟩ := entry
    cases deadline with
    | none => simp [expired, Database.deadline, h]
    | some deadline =>
      change Lifetime.deadlineExpired ((before.entries key).bind Data.ClockedStore.Entry.deadline)
        check before.now = true ↔ _
      rw [h]
      constructor
      · intro due
        exact ⟨value, deadline, rfl, due⟩
      · rintro ⟨v, d, equal, due⟩
        cases equal
        exact due

theorem expired_lookup (before : Database) (key : Key) :
    expired before key .lookup = true ↔
      ∃ value deadline, before.entries key = some ⟨value, some deadline⟩ ∧
        deadline.val < before.now.val := by
  rw [expired_iff]
  simp only [Lifetime.deadlineExpired, Option.any_some, decide_eq_true_eq]

theorem expired_active (before : Database) (key : Key) :
    expired before key .active = true ↔
      ∃ value deadline, before.entries key = some ⟨value, some deadline⟩ ∧
        deadline.val ≤ before.now.val := by
  rw [expired_iff]
  simp only [Lifetime.deadlineExpired, Option.any_some, decide_eq_true_eq]

theorem passive_removes {db : Nat} {before : Database} {key : Key}
    (h : ⟨⟨db, key⟩, .passiveExpiry⟩ ∈ passive db before key) :
    (before.cleanup .lookup key).entries key = none := by
  by_cases due : expired before key .lookup = true
  · obtain ⟨value, deadline, entry, elapsed⟩ := (expired_lookup before key).mp due
    exact Data.ClockedStore.lookup_past_deadline before key value deadline entry elapsed
  · simp [passive, due] at h

theorem delete_effect_iff (db : Nat) (before : Database) (keys : List Key) (effect : Effect) :
    effect ∈ deleteEffects db before keys ↔
      ∃ key ∈ keys, (before.entries key).isSome ∧
        effect = ⟨⟨db, key⟩, if expired before key .lookup then .passiveExpiry else .delete⟩ := by
  simp only [deleteEffects, List.mem_flatMap, List.mem_eraseDups]
  constructor
  · rintro ⟨key, mem, emitted⟩
    by_cases present : (before.entries key).isSome <;> simp_all
  · rintro ⟨key, mem, present, rfl⟩
    exact ⟨key, mem, by simp [present]⟩

theorem delete_removes {db : Nat} {before : Database} {keys : List Key} {effect : Effect}
    (h : effect ∈ deleteEffects db before keys) :
    (Data.ClockedStore.deleteKeys before keys).2.entries effect.target.key = none := by
  obtain ⟨key, mem, _, rfl⟩ := (delete_effect_iff db before keys effect).mp h
  simp [Data.ClockedStore.deleteKeys_entries, mem]

theorem value_error (db : Nat) (before : Database) (key : Key) (command : ValueCommand)
    (err : Data.ClockedStore.Error) {effects : List Effect}
    (h : valueEffects db before key command (.error err) = .ok effects) :
    effects = if command.reachesLookup then passive db before key else [] := by
  cases command <;> simp_all [valueEffects, Except.isOk, Except.toBool]

theorem set_effects (limits : Limits) (db : Nat) (before : Database) (key : Key) (bytes : Bytes) :
    let reply := (Data.ClockedStore.stepValue limits before key (.set bytes)).1
    valueEffects db before key (.set bytes) reply =
      .ok (passive db before key ++ [⟨⟨db, key⟩, .write⟩]) := rfl

theorem setrange_effects (db : Nat) (before : Database) (key : Key) (offset : Int) (bytes : Bytes)
    (reply : Response) :
    valueEffects db before key (.setrange offset bytes) reply =
      .ok ((if (ValueCommand.setrange offset bytes).reachesLookup then passive db before key else []) ++
        if reply.isOk && !bytes.isEmpty then [⟨⟨db, key⟩, .write⟩] else []) := rfl

private theorem cleanup_visible (before : Database) (key : Key) :
    (before.cleanup .lookup key).entries key = before.visible key := by
  simp [Database.cleanup, Database.write, Database.visible]

theorem expiry_assignment (db : Nat) (before : Database) (key : Key) (when : Int)
    (guard : Guard) :
    let (reply, after) := Data.ClockedStore.applyExpiry before key when guard
    expiryEffects db before key reply after =
      if when.toNat ≤ maxMillis then
        passive db before key ++
          (match before.visible key with
          | none => []
          | some entry =>
            if guard.allows when entry.deadline then
              [⟨⟨db, key⟩, if when ≤ (before.now.val : Int) then .deadlineDelete else .deadlineSet⟩]
            else [])
      else [] := by
  by_cases bounded : when.toNat ≤ maxMillis
  · cases visible : before.visible key with
    | none =>
      simp [Data.ClockedStore.applyExpiry, cleanup_visible, bounded, visible, expiryEffects]
    | some entry =>
      obtain ⟨value, deadline⟩ := entry
      by_cases allowed : guard.allows when deadline = true
      · by_cases due : when ≤ (before.now.val : Int)
        · rw [Data.ClockedStore.expiry_at_or_before_now before key value deadline when guard
            visible bounded allowed due]
          simp [bounded, allowed, due, expiryEffects, Database.write]
        · rw [Data.ClockedStore.expiry_after_now before key value deadline when guard
            visible bounded allowed (Int.lt_of_not_ge due)]
          simp [bounded, allowed, due, expiryEffects, Database.write]
      · simp [Data.ClockedStore.applyExpiry, cleanup_visible, bounded, visible, allowed, expiryEffects]
  · simp [Data.ClockedStore.applyExpiry, bounded, expiryEffects]

theorem persist_effects (db : Nat) (before : Database) (key : Key) :
    let (reply, after) := Data.ClockedStore.persist before key
    dataEffects db before (.at key .persist) reply after =
      .ok (passive db before key ++
        if (before.visible key).any (·.deadline.isSome) then [⟨⟨db, key⟩, .persist⟩] else []) := by
  cases visible : before.visible key with
  | none =>
    simp [dataEffects, Data.ClockedStore.persist, cleanup_visible, visible]
  | some entry =>
    obtain ⟨value, deadline⟩ := entry
    cases deadline <;>
      simp [dataEffects, Data.ClockedStore.persist, cleanup_visible, visible]

theorem sample_due (s : Server) (db : Nat) (key : Key) {before : Database}
    (selected : s.database db = some before) (due : expired before key .active = true) :
    sample s db key = .ok ([⟨⟨db, key⟩, .activeExpiry⟩], s.sample db key) ∧
    ((s.sample db key).database db).bind (·.entries key) = none := by
  obtain ⟨value, deadline, entry, elapsed⟩ := (expired_active before key).mp due
  constructor
  · simp [sample, selected, due]
  · rw [ClockedSession.sample_database, selected]
    exact Data.ClockedStore.sample_at_or_past_deadline before key value deadline entry elapsed

end Silmaril.Proofs.Servers.Redis.ClockedTransaction.Effects
