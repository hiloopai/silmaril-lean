module

public import Silmaril.Servers.Redis.ClockedTransaction.Watch.Overlap.Defs
import Silmaril.Proofs.Servers.Redis.ClockedTransaction.Watch.Basic

public section

namespace Silmaril.Proofs.Servers.Redis.ClockedTransaction.Watch.Legacy

open Silmaril.Servers.Redis hiding Reply
open Silmaril.Servers.Redis.ClockedTransaction.Watch
open Silmaril.Servers.Redis.ClockedTransaction.Watch.Legacy
open Silmaril.Servers.Redis.ClockedTransaction.Effects (Effect)
open Silmaril.Servers.Redis.SessionTransaction.Watch (WatchedKey)

theorem registration_add (w : Listeners) (r : Registration) (client : Nat) :
    registration (w.add r) client =
      if client = r.client then (registration w client).add r.target else registration w client := by
  have keyMem : (w.forKey r.target).any (·.client == r.client) = true ↔
      r.target ∈ ((w.forClient r.client).reverse.map Registration.target) := by
    simp [List.any_eq_true, Listeners.forKey, Listeners.forClient, and_comm, and_left_comm, and_assoc]
  by_cases same : client = r.client
  · subst client
    by_cases dirty : w.dirty r.client = true
    · simp [Listeners.add, registration, dirty, SessionTransaction.Watch.Registration.add]
    · have clean : w.dirty r.client = false := by simpa using dirty
      cases duplicate : (w.forKey r.target).any (·.client == r.client)
      · have fresh : r.target ∉ (w.forClient r.client).reverse.map Registration.target :=
          fun mem => by simpa [duplicate] using keyMem.mpr mem
        have added := (add_order w r clean duplicate).2
        have stable : (w.add r).dirty r.client = false := by
          rw [Listeners.add, clean, duplicate]
          simp [clean]
        simp only [registration, stable, clean, added, Bool.false_eq_true, ite_false, List.reverse_append,
          List.reverse_singleton, List.singleton_append, List.map_cons,
          SessionTransaction.Watch.Registration.add, fresh, ite_true]
      · have unchanged : w.add r = w := by
          rw [Listeners.add, duplicate]
          simp
        rw [unchanged, registration]
        simp only [clean, Bool.false_eq_true, ite_false, SessionTransaction.Watch.Registration.add,
          keyMem.mp duplicate, ite_true]
  · unfold Listeners.add
    split
    · rfl
    · have others : ({ w with entries := w.entries ++ [r] }).forClient client = w.forClient client := by
        simp [Listeners.forClient, Ne.symm same]
      simp [registration, others]

theorem add_fresh (w : Listeners) (r : Registration)
    (fresh : ∀ a ∈ w.entries, a.stale = false) (live : r.stale = false) :
    ∀ a ∈ (w.add r).entries, a.stale = false := by
  unfold Listeners.add
  split
  · exact fresh
  · intro a mem
    rcases List.mem_append.mp mem with old | new
    · exact fresh a old
    · simpa using (show a = r from List.mem_singleton.mp new) ▸ live

theorem registration_clear (w : Listeners) (actor client : Nat) :
    registration (w.clear actor) client =
      if client = actor then .empty else registration w client := by
  by_cases same : client = actor
  · subst client
    simp [registration, Listeners.clear, Listeners.forClient, List.filter_filter]
  · obtain ⟨regs, dirty⟩ := clear_peer w actor client same
    simp [registration, regs, dirty, same]

theorem clear_fresh (w : Listeners) (actor : Nat)
    (fresh : ∀ a ∈ w.entries, a.stale = false) :
    ∀ a ∈ (w.clear actor).entries, a.stale = false := by
  intro a mem
  exact fresh a (List.mem_filter.mp mem).1

theorem registration_deliver (w : Listeners) (effect : Effect) (client : Nat)
    (fresh : ∀ a ∈ w.entries, a.stale = false) :
    registration (w.deliver effect) client = (registration w client).notifyModified effect.target := by
  have blocked : ∀ r ∈ w.forKey effect.target, r.stale = false :=
    fun r mem => fresh r (List.mem_filter.mp mem).1
  have hitIff : client ∈ w.invalidated effect ↔
      effect.target ∈ (w.forClient client).reverse.map Registration.target := by
    rw [invalidated_unblocked w effect client (.inr blocked)]
    simp only [List.mem_map, List.mem_reverse]
    constructor
    · rintro ⟨r, mem, target, _⟩
      exact ⟨r, mem, target⟩
    · rintro ⟨r, mem, target⟩
      exact ⟨r, mem, target, fresh r (List.mem_filter.mp mem).1⟩
  by_cases hit : client ∈ w.invalidated effect
  · rw [registration, (deliver_invalidated w effect client hit).1]
    simp only [ite_true]
    unfold registration
    cases dirty : w.dirty client <;>
      simp only [Bool.false_eq_true, ite_false, ite_true,
        SessionTransaction.Watch.Registration.notifyModified, hitIff.mp hit]
  · have absent : ∀ r ∈ w.forClient client, r.target ≠ effect.target := by
      intro r mem same
      exact hit (hitIff.mpr (List.mem_map.mpr ⟨r, List.mem_reverse.mpr mem, same⟩))
    obtain ⟨dirty, regs⟩ := deliver_peer w effect client absent
    have miss : effect.target ∉ (w.forClient client).reverse.map Registration.target :=
      fun h => hit (hitIff.mpr h)
    rw [registration, dirty, regs]
    unfold registration
    cases flag : w.dirty client <;>
      simp only [Bool.false_eq_true, ite_false, ite_true,
        SessionTransaction.Watch.Registration.notifyModified, miss]

theorem deliver_fresh (w : Listeners) (effect : Effect)
    (fresh : ∀ a ∈ w.entries, a.stale = false) :
    ∀ a ∈ (w.deliver effect).entries, a.stale = false := by
  intro a mem
  obtain ⟨r, survived, rfl⟩ := List.mem_map.mp mem
  have h := fresh r (List.mem_filter.mp survived).1
  split <;> simp [h]

theorem registration_deliverAll (w : Listeners) (events : List Effect)
    (fresh : ∀ a ∈ w.entries, a.stale = false) :
    (∀ a ∈ (w.deliverAll events).entries, a.stale = false) ∧
    ∀ client, registration (w.deliverAll events) client =
      (events.map Effect.target).foldl SessionTransaction.Watch.Registration.notifyModified (registration w client) := by
  induction events generalizing w with
  | nil => exact ⟨fresh, fun _ => rfl⟩
  | cons event fifo ih =>
    obtain ⟨live, agree⟩ := ih (w.deliver event) (deliver_fresh w event fresh)
    refine ⟨live, fun client => ?_⟩
    simp only [Listeners.deliverAll, List.foldl_cons, List.map_cons] at agree ⊢
    rw [agree, registration_deliver w event client fresh]

theorem legacy_fold_targets (r : SessionTransaction.Watch.Registration) (targets : List WatchedKey) :
    targets.foldl SessionTransaction.Watch.Registration.notifyModified r =
      match r with
      | .dirty => .dirty
      | .listening keys => if ∃ target ∈ targets, target ∈ keys then .dirty else r := by
  induction targets generalizing r with
  | nil => cases r <;> simp
  | cons target targets ih =>
    cases r with
    | dirty =>
      simpa [SessionTransaction.Watch.Registration.notifyModified] using
        (ih SessionTransaction.Watch.Registration.dirty)
    | listening keys =>
      by_cases hit : target ∈ keys <;>
        simp [SessionTransaction.Watch.Registration.notifyModified, hit, ih, List.mem_cons]

theorem persistent_expired (now : Lifetime.Millis) (s : Session.ServerState Store) (target : WatchedKey) :
    expired (ClockedSession.Overlap.ofSession now s) target = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨before, value, deadline, selected, entry, _⟩ := (expired_iff _ _).mp h
  cases h : s.databases target.db with
  | none => simp [ClockedSession.Overlap.ofSession, ClockedSession.Server.database, h] at selected
  | some store =>
    simp [ClockedSession.Overlap.ofSession, ClockedSession.Server.database, h] at selected
    subst before
    cases e : store target.key <;> simp [Data.ClockedStore.embedLifetime, Lifetime.Database.ofStore, e] at entry

theorem persistent_preflight (w : Listeners) (now : Lifetime.Millis) (s : Session.ServerState Store)
    (client : Nat) : w.newlyExpired (ClockedSession.Overlap.ofSession now s) client = false := by
  simp [Listeners.newlyExpired, persistent_expired]

end Silmaril.Proofs.Servers.Redis.ClockedTransaction.Watch.Legacy
