module

public import Silmaril.Servers.Redis.ClockedTransaction.Watch.Overlap.Defs
import Silmaril.Proofs.Servers.Redis.ClockedTransaction.Watch.LegacyListeners
import Silmaril.Servers.Redis.ClockedTransaction.Effects.Thms
import Silmaril.Servers.Redis.ClockedSession.Overlap.Thms
import Silmaril.Servers.Redis.ClockedSession.Wire.Thms

public section

namespace Silmaril.Proofs.Servers.Redis.ClockedTransaction.Watch.Legacy

open Silmaril.Servers.Redis hiding Reply
open Silmaril.Servers.Redis.ClockedTransaction.Watch
open Silmaril.Servers.Redis.ClockedTransaction.Watch.Legacy
open Silmaril.Servers.Redis.Data (Limits)
open Silmaril.Servers.Redis.Lifetime (Millis)
open Silmaril.Servers.Redis.SessionTransaction.Watch (WatchedKey)
open Silmaril.Servers.Redis.ClockedTransaction.Overlap.Legacy (Position liftHandler liftHandlerReply)
open Silmaril.Servers.Redis.ClockedTransaction.Effects (Effect)

private theorem handler_agrees (limits : Limits) (now : Millis) (s : Session.ServerState Store)
    (client : Nat) (handler : SessionTransaction.Command Silmaril.Servers.Redis.Command) :
    ClockedTransaction.execute limits (ClockedSession.Overlap.ofSession now s) client (liftHandler handler) =
      let (answer, next) := SessionTransaction.executeWith Silmaril.Servers.Redis.step client s handler
      (liftHandlerReply answer, ClockedSession.Overlap.ofSession now next) := by
  cases handler with
  | handlerError => rfl
  | session command =>
    have eq := ClockedSession.Overlap.command_ofSession limits now s ⟨client, command⟩
    cases step : Session.step s ⟨client, command⟩ with
    | mk answer next =>
      simp only [step] at eq
      simp only [liftHandler, ClockedTransaction.execute, ClockedSession.Wire.execute_session, eq,
        SessionTransaction.executeWith, step, liftHandlerReply]

private theorem retained_iff (now : Millis) (store : Store) (key : Key) :
    ((Data.ClockedStore.embedLifetime (Lifetime.Database.ofStore now store)).entries key).isSome =
      (store key).isSome := by
  cases h : store key <;> simp [Data.ClockedStore.embedLifetime, Lifetime.Database.ofStore, h]

private theorem persistent_data_effects (limits : Limits) (position : Position) (now : Millis)
    (old : Server) (client id : Nat) (command : Silmaril.Servers.Redis.Command)
    (admitted : SlotAdmitted old client (id, .transaction (.session (.data command)))) :
    let origin := (liftEntry position client (id, .transaction (.session (.data command)))).map
      (fun _ => liftHandler (.session (.data command)))
    let initial := ClockedSession.Overlap.ofSession now old.session
    let answer := (SessionTransaction.executeWith Silmaril.Servers.Redis.step client old.session (.session (.data command))).1
    ∃ annotated, ClockedTransaction.Effects.execute limits initial origin = .ok annotated ∧
      ∀ target, target ∈ annotated.effects.map ClockedTransaction.Effects.Effect.target ↔
        target ∈ SessionTransaction.Watch.entryModifications old.session client (.session (.data command)) answer := by
  let db := (old.session.connections client).db
  obtain ⟨store, selected⟩ := Option.isSome_iff_exists.mp admitted.2
  let initial := ClockedSession.Overlap.ofSession now old.session
  let before := Data.ClockedStore.embedLifetime (Lifetime.Database.ofStore now store)
  have configured : initial.database db = some before := by
    simp [initial, db, ClockedSession.Server.database, ClockedSession.Overlap.ofSession, selected, before,
      Data.ClockedStore.embedLifetime, Lifetime.Database.ofStore]
  have unexpired (key : Key) : ClockedTransaction.Effects.expired before key .lookup = false := by
    have unexpired := persistent_expired now old.session ⟨db, key⟩
    simpa [expired, initial, configured] using
      (show expired initial ⟨db, key⟩ = false from unexpired)
  let origin := (liftEntry position client (id, .transaction (.session (.data command)))).map
    (fun _ => liftHandler (.session (.data command)))
  let execution := ClockedTransaction.execute limits initial origin.client origin.command
  let answer := (SessionTransaction.executeWith Silmaril.Servers.Redis.step client old.session (.session (.data command))).1
  have coreAnswer :
      answer = .session (.data (Silmaril.Servers.Redis.step store command).1) := by
    simp [answer, SessionTransaction.executeWith, Session.stepWith, selected]
  have effects := ClockedTransaction.Effects.execute_data limits initial origin (.ofCore command) rfl configured
  cases command with
  | lpush | lpop => exact False.elim admitted.1
  | get key =>
    refine ⟨⟨⟨origin, execution.1, execution.2⟩, []⟩, ?_, ?_⟩
    · simp [Data.ClockedStore.Command.ofCore, ClockedTransaction.Effects.dataEffects,
        ClockedTransaction.Effects.valueEffects, ClockedTransaction.Effects.passive, unexpired, Except.map] at effects
      exact effects
    · intro target
      change _ ↔ target ∈ SessionTransaction.Watch.entryModifications _ _ _ answer
      rw [coreAnswer]
      simp [ SessionTransaction.Watch.entryModifications, SessionTransaction.Watch.modifiedKeys,
        selected]
  | set key value =>
    refine ⟨⟨⟨origin, execution.1, execution.2⟩, [⟨⟨db, key⟩, .write⟩]⟩, ?_, ?_⟩
    · simp [Data.ClockedStore.Command.ofCore, Data.ClockedStore.step, ClockedTransaction.Effects.dataEffects,
        ClockedTransaction.Effects.set_effects, ClockedTransaction.Effects.passive, unexpired, Except.map] at effects
      exact effects
    · intro target
      change _ ↔ target ∈ SessionTransaction.Watch.entryModifications _ _ _ answer
      rw [coreAnswer]
      simp [ Silmaril.Servers.Redis.step, SessionTransaction.Watch.entryModifications,
        SessionTransaction.Watch.modifiedKeys, selected, db]
  | del key more =>
    refine ⟨⟨⟨origin, execution.1, execution.2⟩, ClockedTransaction.Effects.deleteEffects db before (key :: more)⟩, ?_, ?_⟩
    · simp [Data.ClockedStore.Command.ofCore, ClockedTransaction.Effects.dataEffects, Except.map] at effects
      exact effects
    · intro target
      change _ ↔ target ∈ SessionTransaction.Watch.entryModifications _ _ _ answer
      rw [coreAnswer]
      simp only [List.mem_map]
      simp_rw [ClockedTransaction.Effects.delete_effect_iff]
      simp [ SessionTransaction.Watch.entryModifications, SessionTransaction.Watch.modifiedKeys,
        selected, db, List.mem_eraseDups, List.mem_filter, before, retained_iff, unexpired, and_assoc]

private theorem handlers_supported (handler : SessionTransaction.Command Silmaril.Servers.Redis.Command)
    (h : Supported (.transaction handler)) : supported (liftHandler handler) = true := by
  cases handler with
  | handlerError => rfl
  | session command =>
    cases command with
    | select | ping | echo => rfl
    | data command =>
      cases command with
      | get | set | del => rfl
      | lpush | lpop => exact False.elim h

theorem lift_supported (entry : Entry) (h : Supported entry.2) :
    match entry.2 with
    | .unwatch => True
    | .transaction handler => supported (liftHandler handler) = true := by
  rcases entry with ⟨id, cmd⟩
  cases cmd with
  | unwatch => trivial
  | transaction handler => exact handlers_supported handler h

private theorem slot_effect_agrees (limits : Limits) (position : Position) (now : Millis)
    (old : Server) (client id : Nat) (handler : SessionTransaction.Command Silmaril.Servers.Redis.Command)
    (admitted : SlotAdmitted old client (id, .transaction handler)) :
    let origin := (liftEntry position client (id, .transaction handler)).map (fun _ => liftHandler handler)
    let initial := ClockedSession.Overlap.ofSession now old.session
    let answer := (SessionTransaction.executeWith Silmaril.Servers.Redis.step client old.session handler).1
    ∃ annotated, ClockedTransaction.Effects.execute limits initial origin = .ok annotated ∧
      ∀ target, target ∈ annotated.effects.map ClockedTransaction.Effects.Effect.target ↔
        target ∈ SessionTransaction.Watch.entryModifications old.session client handler answer := by
  cases handler with
  | handlerError => exact ⟨_, rfl, fun _ => Iff.rfl⟩
  | session cmd =>
    cases cmd with
    | select | ping | echo =>
      refine ⟨_, rfl, ?_⟩
      intro target
      simp [SessionTransaction.Watch.entryModifications]
    | data cmd => exact persistent_data_effects limits position now old client id cmd admitted

theorem slot_legacy (limits : Limits) (position : Position) (now : Millis)
    (s : State) (old : Server) (client : Nat) (entry : Entry)
    (agree : Agrees position now s old) (admitted : SlotAdmitted old client entry) :
    ∃ slot next, runSlot limits s (liftEntry position client entry) = .ok (slot, next) ∧
      slotReply slot.reply = .handler (liftHandlerReply (old.executeEntry client entry.2).1) ∧
      Agrees position now next (old.executeEntry client entry.2).2 := by
  obtain ⟨server, queues, fresh, watches⟩ := agree
  obtain ⟨id, command⟩ := entry
  cases command with
  | unwatch =>
    refine ⟨_, s.clear client, rfl, rfl, server, queues, clear_fresh _ _ fresh, fun other => ?_⟩
    simp [SessionTransaction.Watch.Server.executeEntry, SessionTransaction.Watch.Server.setWatch, State.clear,
      registration_clear, watches other]
  | transaction handler =>
    obtain ⟨effects, execution, targets⟩ := slot_effect_agrees limits position now old client id handler admitted
    let origin := liftEntry position client (id, .transaction handler)
    have command : origin.command = .handler (liftHandler handler) := rfl
    have eff : ClockedTransaction.Effects.execute limits s.server (origin.map fun _ => liftHandler handler) = .ok effects := by
      rw [server]
      exact execution
    have erases := ClockedTransaction.Effects.execute_erases limits s.server _ eff
    rw [server] at erases
    have actual := handler_agrees limits now old.session client handler
    have post : effects.slot.after = ClockedSession.Overlap.ofSession now
        (SessionTransaction.executeWith Silmaril.Servers.Redis.step client old.session handler).2 := by
      have eq := congrArg ClockedTransaction.ExecutedSlot.after erases
      simpa [origin, liftEntry, Invocation.map, actual] using eq
    have answer : effects.slot.reply =
        liftHandlerReply (SessionTransaction.executeWith Silmaril.Servers.Redis.step client old.session handler).1 := by
      have eq := congrArg ClockedTransaction.ExecutedSlot.reply erases
      simpa [origin, liftEntry, Invocation.map, actual] using eq
    refine ⟨⟨origin, .handler effects.slot.reply, effects.slot.after, effects.effects⟩,
      s.signal effects.slot.after effects.effects, ?_, ?_, ?_⟩
    · change runSlot limits s origin = _
      simp [runSlot, command, eff, Except.mapError, Bind.bind, Except.bind, pure, Except.pure]
    · simpa [slotReply, SessionTransaction.Watch.Server.executeEntry] using answer
    · let executed := SessionTransaction.executeWith Silmaril.Servers.Redis.step client old.session handler
      let keys := SessionTransaction.Watch.entryModifications old.session client handler executed.1
      have shape : (old.executeEntry client (.transaction handler)).2 =
          keys.foldl SessionTransaction.Watch.Server.notifyModified { old with session := executed.2 } := by
        simp [SessionTransaction.Watch.Server.executeEntry, keys, executed]
      rw [shape]
      have legacyFrame (keys : List WatchedKey) (initial : Server) :
          let final := keys.foldl SessionTransaction.Watch.Server.notifyModified initial
          final.session = initial.session ∧ final.queues = initial.queues ∧
          ∀ other, final.watches other =
            keys.foldl SessionTransaction.Watch.Registration.notifyModified (initial.watches other) := by
        induction keys generalizing initial with
        | nil => exact ⟨rfl, rfl, fun _ => rfl⟩
        | cons key keys ih => exact ih (initial.notifyModified key)
      obtain ⟨sameSession, sameQueues, watch⟩ := legacyFrame keys { old with session := executed.2 }
      obtain ⟨nextFresh, deliveries⟩ := registration_deliverAll s.listeners effects.effects fresh
      refine ⟨by rw [sameSession]; exact post,
        fun other => by rw [sameQueues]; exact queues other, nextFresh, fun other => ?_⟩
      rw [watch other, show registration (s.signal effects.slot.after effects.effects).listeners other =
        _ from deliveries other, watches other, legacy_fold_targets, legacy_fold_targets]
      cases old.watches other with
      | dirty => rfl
      | listening keys =>
        change (if ∃ target ∈ effects.effects.map Effect.target, target ∈ keys then _ else _) = _
        simp_rw [targets]
        rfl

end Silmaril.Proofs.Servers.Redis.ClockedTransaction.Watch.Legacy
