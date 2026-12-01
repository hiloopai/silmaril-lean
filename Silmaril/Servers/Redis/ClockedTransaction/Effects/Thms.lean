module

public import Silmaril.Servers.Redis.ClockedTransaction.Effects.Defs
import Silmaril.Proofs.Servers.Redis.ClockedTransaction.Effects.Basic

public section

namespace Silmaril.Servers.Redis.ClockedTransaction.Effects

open Data (Limits)
open Data.ClockedStore (Database ValueCommand Response)
open ClockedSession (Server)
open Lifetime (maxMillis)
open Lifetime.Expiry (Guard)

/-- Forgetting touches recovers the full B4 slot, including the original
invocation and the complete next server. -/
theorem execute_erases (limits : Limits) (s : Server) (origin : Invocation Handler)
    {result : Result} (h : execute limits s origin = .ok result) :
    result.slot = ⟨origin, (ClockedTransaction.execute limits s origin.client origin.command).1,
      (ClockedTransaction.execute limits s origin.client origin.command).2⟩ :=
  Proofs.Servers.Redis.ClockedTransaction.Effects.execute_erases limits s origin h

/-- Data effects use the issuing client's selection at execution and the exact
B1 handler result, including errors after passive cleanup. -/
theorem execute_data (limits : Limits) (s : Server) (origin : Invocation Handler)
    (command : Data.ClockedStore.Command)
    (handler : origin.command = .session (.session (.data command)))
    {before : Database} (selected : s.database (s.session.connections origin.client).db = some before) :
    let execution := ClockedTransaction.execute limits s origin.client origin.command
    let (reply, after) := Data.ClockedStore.step limits before command
    execute limits s origin =
      (dataEffects (s.session.connections origin.client).db before command reply after).map
        (fun effects => ⟨⟨origin, execution.1, execution.2⟩, effects⟩) :=
  Proofs.Servers.Redis.ClockedTransaction.Effects.execute_data limits s origin command handler selected

/-- A logical expiry test examines a retained entry, with strict inequality. -/
theorem expired_lookup (before : Database) (key : Key) :
    expired before key .lookup = true ↔
      ∃ value deadline, before.entries key = some ⟨value, some deadline⟩ ∧
        deadline.val < before.now.val :=
  Proofs.Servers.Redis.ClockedTransaction.Effects.expired_lookup before key

/-- An active expiry sample includes equality in its cutoff. -/
theorem expired_active (before : Database) (key : Key) :
    expired before key .active = true ↔
      ∃ value deadline, before.entries key = some ⟨value, some deadline⟩ ∧
        deadline.val ≤ before.now.val :=
  Proofs.Servers.Redis.ClockedTransaction.Effects.expired_active before key

theorem passive_removes {db : Nat} {before : Database} {key : Key}
    (h : ⟨⟨db, key⟩, .passiveExpiry⟩ ∈ passive db before key) :
    (before.cleanup .lookup key).entries key = none :=
  Proofs.Servers.Redis.ClockedTransaction.Effects.passive_removes h

/-- A DEL signal names an actual member of the argv with a retained entry.
An overdue entry signals expiry and a live entry signals explicit deletion. -/
theorem delete_effect_iff (db : Nat) (before : Database) (keys : List Key) (effect : Effect) :
    effect ∈ deleteEffects db before keys ↔
      ∃ key ∈ keys, (before.entries key).isSome ∧
        effect = ⟨⟨db, key⟩, if expired before key .lookup then .passiveExpiry else .delete⟩ :=
  Proofs.Servers.Redis.ClockedTransaction.Effects.delete_effect_iff db before keys effect

theorem delete_removes {db : Nat} {before : Database} {keys : List Key} {effect : Effect}
    (h : effect ∈ deleteEffects db before keys) :
    (Data.ClockedStore.deleteKeys before keys).2.entries effect.target.key = none :=
  Proofs.Servers.Redis.ClockedTransaction.Effects.delete_removes h

/-- A supported value-handler error can contribute the earlier passive expiry
touch only if the handler reached lookup. -/
theorem value_error (db : Nat) (before : Database) (key : Key) (command : ValueCommand)
    (err : Data.ClockedStore.Error) {effects : List Effect}
    (h : valueEffects db before key command (.error err) = .ok effects) :
    effects = if command.reachesLookup then passive db before key else [] :=
  Proofs.Servers.Redis.ClockedTransaction.Effects.value_error db before key command err h

/-- Plain SET signals even when the retained entry is already identical. -/
theorem set_effects (limits : Limits) (db : Nat) (before : Database) (key : Key) (bytes : Bytes) :
    let reply := (Data.ClockedStore.stepValue limits before key (.set bytes)).1
    valueEffects db before key (.set bytes) reply =
      .ok (passive db before key ++ [⟨⟨db, key⟩, .write⟩]) :=
  Proofs.Servers.Redis.ClockedTransaction.Effects.set_effects limits db before key bytes

/-- The mutation touch depends on a successful nonempty write. -/
theorem setrange_effects (db : Nat) (before : Database) (key : Key) (offset : Int) (bytes : Bytes)
    (reply : Response) :
    valueEffects db before key (.setrange offset bytes) reply =
      .ok ((if (ValueCommand.setrange offset bytes).reachesLookup then passive db before key else []) ++
        if reply.isOk && !bytes.isEmpty then [⟨⟨db, key⟩, .write⟩] else []) :=
  Proofs.Servers.Redis.ClockedTransaction.Effects.setrange_effects db before key offset bytes reply

/-- After parsing, the expiry touch agrees with the B1 bound, lookup, options
and immediate deletion rules. Assigning the same deadline still signals. -/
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
      else [] :=
  Proofs.Servers.Redis.ClockedTransaction.Effects.expiry_assignment db before key when guard

theorem persist_effects (db : Nat) (before : Database) (key : Key) :
    let (reply, after) := Data.ClockedStore.persist before key
    dataEffects db before (.at key .persist) reply after =
      .ok (passive db before key ++
        if (before.visible key).any (·.deadline.isSome) then [⟨⟨db, key⟩, .persist⟩] else []) :=
  Proofs.Servers.Redis.ClockedTransaction.Effects.persist_effects db before key

theorem sample_due (s : Server) (db : Nat) (key : Key) {before : Database}
    (selected : s.database db = some before) (due : expired before key .active = true) :
    sample s db key = .ok ([⟨⟨db, key⟩, .activeExpiry⟩], s.sample db key) ∧
    ((s.sample db key).database db).bind (·.entries key) = none :=
  Proofs.Servers.Redis.ClockedTransaction.Effects.sample_due s db key selected due

theorem sample_not_due (s : Server) (db : Nat) (key : Key) {before : Database}
    (selected : s.database db = some before) (due : expired before key .active = false) :
    sample s db key = .ok ([], s.sample db key) := by
  simp [sample, selected, due]

end Silmaril.Servers.Redis.ClockedTransaction.Effects
