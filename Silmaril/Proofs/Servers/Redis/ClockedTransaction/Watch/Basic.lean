module

public import Silmaril.Servers.Redis.ClockedTransaction.Watch.Defs
import Silmaril.Servers.Redis.ClockedTransaction.Effects.Thms
import Silmaril.Servers.Redis.ClockedTransaction.Thms
import Mathlib.Data.List.TakeWhile

public section

namespace Silmaril.Proofs.Servers.Redis.ClockedTransaction.Watch

open Silmaril.Servers.Redis hiding Reply
open Silmaril.Servers.Redis.ClockedTransaction.Watch
open Silmaril.Servers.Redis.Data (Limits)
open Silmaril.Servers.Redis.SessionTransaction.Watch (WatchedKey)
open Silmaril.Servers.Redis.ClockedTransaction hiding State ExecutedSlot runBatch
open Silmaril.Servers.Redis.ClockedTransaction.Effects (Effect)
open Transaction.Dispatch (stepWith)

theorem add_duplicate (w : Listeners) (r old : Registration)
    (mem : old ∈ w.forKey r.target) (owner : old.client = r.client) :
    w.add r = w := by
  have present : (w.forKey r.target).any (·.client == r.client) = true :=
    List.any_eq_true.mpr ⟨old, mem, by simp [owner]⟩
  simp [Listeners.add, present]

theorem add_order (w : Listeners) (r : Registration) (clean : w.dirty r.client = false)
    (fresh : (w.forKey r.target).any (·.client == r.client) = false) :
    (w.add r).forKey r.target = w.forKey r.target ++ [r] ∧
    (w.add r).forClient r.client = w.forClient r.client ++ [r] := by
  rw [Listeners.add, clean, fresh]
  simp [Listeners.forKey, Listeners.forClient]

theorem clear_order (w : Listeners) (client : Nat) (target : WatchedKey) :
    (w.clear client).forKey target = (w.forKey target).filter (·.client != client) := by
  simp only [Listeners.clear, Listeners.forKey, List.filter_filter, Bool.and_comm]

theorem clear_peer (w : Listeners) (client other : Nat) (peer : other ≠ client) :
    (w.clear client).forClient other = w.forClient other ∧
    (w.clear client).dirty other = w.dirty other := by
  simp only [Listeners.clear, Listeners.forClient, ite_eq_right peer, List.filter_filter, and_true]
  congr 1
  funext r
  by_cases h : r.client = other <;> simp [h, peer]

theorem expired_iff (s : ClockedSession.Server) (target : WatchedKey) :
    expired s target = true ↔
      ∃ before value deadline, s.database target.db = some before ∧
        before.entries target.key = some ⟨value, some deadline⟩ ∧ deadline.val < s.now.val := by
  cases h : s.database target.db with
  | none => simp [expired, h]
  | some before =>
    have clock : before.now = s.now := by
      simp only [ClockedSession.Server.database] at h
      cases ht : s.session.databases target.db <;> simp [ht] at h
      exact (congrArg Data.ClockedStore.Database.now h).symm
    simp [expired, h, Effects.expired_lookup, clock]

theorem preflight_iff (w : Listeners) (s : ClockedSession.Server) (client : Nat) :
    w.newlyExpired s client = true ↔
      ∃ r ∈ w.forClient client, r.stale = false ∧ expired s r.target = true := by
  simp [Listeners.newlyExpired, List.any_eq_true]

theorem invalidated_member (w : Listeners) (e : Effect) (client : Nat)
    (h : client ∈ w.invalidated e) :
    ∃ r ∈ w.forClient client, r.target = e.target ∧ r.stale = false := by
  simp only [Listeners.invalidated, List.mem_map, List.mem_filter] at h
  obtain ⟨r, ⟨inPrefix, stale⟩, rfl⟩ := h
  have matched : r ∈ w.forKey e.target := List.takeWhile_subset _ inPrefix
  simp only [Listeners.forKey, List.mem_filter, beq_iff_eq] at matched
  exact ⟨r, by simp [Listeners.forClient, matched.1], matched.2, by simpa using stale⟩

theorem invalidated_unblocked (w : Listeners) (e : Effect) (client : Nat)
    (walk : e.retainedAfter = false ∨ ∀ r ∈ w.forKey e.target, r.stale = false) :
    client ∈ w.invalidated e ↔
      ∃ r ∈ w.forClient client, r.target = e.target ∧ r.stale = false := by
  refine ⟨invalidated_member w e client, ?_⟩
  rintro ⟨r, mem, target, stale⟩
  have all : (w.forKey e.target).takeWhile (fun r => !(e.retainedAfter && r.stale)) =
      w.forKey e.target := by
    apply List.takeWhile_eq_self_iff.mpr
    intro other ho
    rcases walk with absent | clean
    · simp [absent]
    · simp [clean other ho]
  simp only [Listeners.forClient, List.mem_filter, beq_iff_eq] at mem
  unfold Listeners.invalidated
  rw [all]
  simp only [List.mem_map, List.mem_filter, Listeners.forKey, beq_iff_eq]
  exact ⟨r, ⟨⟨mem.1, target⟩, by simp [stale]⟩, mem.2⟩

theorem retained_break (w : Listeners) (e : Effect) (retained : e.retainedAfter = true)
    (earlier suffix : List Registration) (stale : Registration)
    (order : w.forKey e.target = earlier ++ stale :: suffix)
    (fresh : ∀ r ∈ earlier, r.stale = false) (stop : stale.stale = true) :
    w.invalidated e = earlier.map Registration.client := by
  simp only [Listeners.invalidated, order, retained, Bool.true_and]
  have cut : (earlier ++ stale :: suffix).takeWhile (fun r => !r.stale) = earlier := by
    clear order
    induction earlier with
    | nil => simp [stop]
    | cons head tail ih =>
      have headFresh := fresh head (by simp)
      have tailFresh : ∀ r ∈ tail, r.stale = false := fun r hr => fresh r (by simp [hr])
      simp only [List.cons_append, List.takeWhile_cons, headFresh, Bool.not_false, ite_true]
      exact congrArg (head :: ·) (ih tailFresh)
  rw [cut, List.filter_eq_self.mpr]
  intro r mem
  simp [fresh r mem]

theorem deliver_invalidated (w : Listeners) (e : Effect) (client : Nat)
    (hit : client ∈ w.invalidated e) :
    (w.deliver e).dirty client = true ∧ (w.deliver e).forClient client = [] := by
  refine ⟨by simp [Listeners.deliver, hit], ?_⟩
  simp only [Listeners.deliver, Listeners.forClient, List.filter_map]
  have owner (r : Registration) :
      (if !e.retainedAfter && r.target == e.target then { r with stale := false } else r).client =
        r.client := by split <;> rfl
  simp only [Function.comp_def, owner, List.filter_filter, List.map_eq_nil_iff,
    List.filter_eq_nil_iff]
  intro r _
  by_cases h : r.client = client <;> simp [h, hit]

theorem deliver_survivor (w : Listeners) (e : Effect) (client : Nat)
    (miss : client ∉ w.invalidated e) :
    (w.deliver e).dirty client = w.dirty client ∧
    (w.deliver e).forClient client = (w.forClient client).map (fun r =>
      if !e.retainedAfter && r.target == e.target then { r with stale := false } else r) := by
  refine ⟨by simp [Listeners.deliver, miss], ?_⟩
  simp only [Listeners.deliver, Listeners.forClient, List.filter_map]
  have owner (r : Registration) :
      (if !e.retainedAfter && r.target == e.target then { r with stale := false } else r).client =
        r.client := by split <;> rfl
  simp only [Function.comp_def, owner, List.filter_filter]
  congr 1
  apply List.filter_congr
  intro r _
  by_cases h : r.client = client <;> simp [h, miss]

theorem deliver_peer (w : Listeners) (e : Effect) (client : Nat)
    (other : ∀ r ∈ w.forClient client, r.target ≠ e.target) :
    (w.deliver e).dirty client = w.dirty client ∧
    (w.deliver e).forClient client = w.forClient client := by
  have miss : client ∉ w.invalidated e := by
    intro hit
    obtain ⟨r, mem, target, _⟩ := invalidated_member w e client hit
    exact other r mem target
  obtain ⟨dirty, regs⟩ := deliver_survivor w e client miss
  refine ⟨dirty, regs.trans ?_⟩
  conv_rhs => rw [← List.map_id (w.forClient client)]
  exact List.map_congr_left (by intro r mem; simp [other r mem])

theorem deliverAll_peer (w : Listeners) (effects : List Effect) (client : Nat)
    (other : ∀ e ∈ effects, ∀ r ∈ w.forClient client, r.target ≠ e.target) :
    (w.deliverAll effects).dirty client = w.dirty client ∧
    (w.deliverAll effects).forClient client = w.forClient client := by
  induction effects generalizing w with
  | nil => exact ⟨rfl, rfl⟩
  | cons e tail ih =>
    obtain ⟨dirty, regs⟩ := deliver_peer w e client (other e (by simp))
    obtain ⟨td, tr⟩ := ih (w.deliver e) (by simpa [regs] using fun f hf => other f (List.mem_cons_of_mem e hf))
    exact ⟨td.trans dirty, tr.trans regs⟩

theorem passive_or_active_delete (w : Listeners) (target : WatchedKey) (kind : Effects.Kind)
    (deletion : kind = .passiveExpiry ∨ kind = .activeExpiry) (client : Nat)
    (stale : ∀ r ∈ w.forClient client, r.target = target → r.stale = true) :
    let e : Effect := ⟨target, kind⟩
    (w.deliver e).dirty client = w.dirty client ∧
    (w.deliver e).forClient client = (w.forClient client).map (fun r =>
      if r.target == target then { r with stale := false } else r) := by
  intro e
  have absent : e.retainedAfter = false := by rcases deletion with h | h <;> simp [e, h, Effect.retainedAfter]
  have miss : client ∉ w.invalidated e := by
    intro hit
    obtain ⟨r, mem, targetEq, live⟩ := invalidated_member w e client hit
    simp [stale r mem targetEq] at live
  simpa [e, absent] using deliver_survivor w e client miss

theorem set_invalidates (limits : Limits) (s : State) (origin : Invocation Queued)
    (key : Key) (bytes : Bytes) (handler : origin.command = .handler (.session (.session
      (.data (.at key (.value (.set bytes)))))))
    (target : WatchedKey) (r : Registration)
    (route : target = ⟨(s.server.session.connections origin.client).db, key⟩)
    {before : Data.ClockedStore.Database} (selected : s.server.database target.db = some before)
    (live : Effects.expired before key .lookup = false)
    (mem : r ∈ s.listeners.forKey target)
    (fresh : ∀ r ∈ s.listeners.forKey target, r.stale = false) :
    ∃ slot next, runSlot limits s origin = .ok (slot, next) ∧
      slot.effects = [⟨target, .write⟩] ∧ next.listeners.dirty r.client = true ∧
      next.listeners.forClient r.client = [] := by
  have data := Effects.execute_data limits s.server
    (origin.map fun _ => .session (.session (.data (.at key (.value (.set bytes))))))
    (.at key (.value (.set bytes))) rfl (by simpa [route, Invocation.map] using selected)
  simp only [Data.ClockedStore.step, Effects.dataEffects, Effects.set_effects, Effects.passive,
    live, Except.map] at data
  have hit : r.client ∈ s.listeners.invalidated ⟨target, .write⟩ := by
    apply (invalidated_unblocked _ _ _ (.inr fresh)).2
    simp only [Listeners.forKey, List.mem_filter, beq_iff_eq] at mem
    exact ⟨r, by simp [Listeners.forClient, mem.1], mem.2, fresh r (by simp [Listeners.forKey, mem])⟩
  have invalid := deliver_invalidated _ _ _ hit
  simp only [runSlot, handler, data, Except.mapError, pure, Except.pure]
  refine ⟨_, _, rfl, ?_, ?_⟩
  · simp [route, Invocation.map]
  · simpa [State.signal, Listeners.deliverAll, route, Invocation.map] using invalid

theorem slot_frame (limits : Limits) (s : State) (origin : Invocation Queued)
    {slot : ExecutedSlot} {next : State} (h : runSlot limits s origin = .ok (slot, next)) :
    slot.origin = origin ∧ slot.after = next.server ∧ next.queues = s.queues ∧
    next.server.now = s.server.now ∧
    (∀ other ≠ origin.client, next.server.session.connections other = s.server.session.connections other) ∧
    ∀ other ≠ origin.client,
      (∀ e ∈ slot.effects, ∀ r ∈ s.listeners.forClient other, r.target ≠ e.target) →
      next.listeners.dirty other = s.listeners.dirty other ∧
      next.listeners.forClient other = s.listeners.forClient other := by
  unfold runSlot at h
  split at h
  · cases h
    exact ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl, fun other peer _ =>
      let unchanged := clear_peer s.listeners origin.client other peer
      ⟨unchanged.2, unchanged.1⟩⟩
  · rename_i handler _
    cases eff : Effects.execute limits s.server (origin.map fun _ => handler) with
    | error reason => simp [eff, Except.mapError, Bind.bind, Except.bind] at h
    | ok result =>
      simp [eff, Except.mapError, Bind.bind, Except.bind] at h
      obtain ⟨rfl, rfl⟩ := h.symm
      have erases := Effects.execute_erases limits s.server _ eff
      refine ⟨rfl, rfl, rfl, ?_, ?_, ?_⟩
      · simpa [State.signal, erases, Invocation.map] using
          Silmaril.Servers.Redis.ClockedTransaction.execute_now limits s.server origin.client handler
      · intro other peer
        simpa [State.signal, erases, Invocation.map] using
          Silmaril.Servers.Redis.ClockedTransaction.execute_other_connection limits s.server
            origin.client other handler peer
      · intro other _ untouched
        exact deliverAll_peer s.listeners result.effects other untouched

theorem batch_frame (limits : Limits) (client : Nat) (s : State) (fifo : History Queued)
    {slots : List ExecutedSlot} {next : State} (h : runBatch limits client s fifo = .ok (slots, next)) :
    slots.map Watch.ExecutedSlot.origin = fifo ∧ next.queues = s.queues ∧ next.server.now = s.server.now ∧
    (∀ slot ∈ slots, slot.after.now = s.server.now) ∧
    (∀ other ≠ client, next.server.session.connections other = s.server.session.connections other) ∧
    ∀ other ≠ client,
      (∀ e ∈ slots.flatMap Watch.ExecutedSlot.effects, ∀ r ∈ s.listeners.forClient other, r.target ≠ e.target) →
      next.listeners.dirty other = s.listeners.dirty other ∧
      next.listeners.forClient other = s.listeners.forClient other := by
  induction fifo generalizing s slots next with
  | nil =>
    cases h
    exact ⟨rfl, rfl, rfl, by simp, fun _ _ => rfl, fun _ _ _ => ⟨rfl, rfl⟩⟩
  | cons origin fifo ih =>
    simp only [runBatch, bne_iff_ne] at h
    split at h
    · change Except.error _ = Except.ok _ at h
      contradiction
    rename_i owner
    have same : origin.client = client := by simpa using owner
    cases single : runSlot limits s origin with
    | error e => simp [single, Bind.bind, Except.bind] at h
    | ok first =>
      obtain ⟨slot, mid⟩ := first
      cases rest : runBatch limits client mid fifo with
      | error e => simp [single, rest, Bind.bind, Except.bind] at h
      | ok tail =>
        obtain ⟨later, final⟩ := tail
        simp [single, rest, Bind.bind, Except.bind] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨orig, post, queues, now, peer, watches⟩ := slot_frame limits s origin single
        obtain ⟨origins, qs, clock, clocks, peers, watchPeers⟩ := ih mid rest
        refine ⟨by simp [orig, origins], qs.trans queues, clock.trans now, ?_, ?_, ?_⟩
        · intro item mem
          rcases List.mem_cons.mp mem with rfl | hm
          · exact congrArg ClockedSession.Server.now post |>.trans now
          · exact (clocks item hm).trans now
        · intro other distinct
          exact (peers other distinct).trans (peer other (by simpa [same] using distinct))
        · intro other distinct untouched
          have peerOwner : other ≠ origin.client := by simpa [same] using distinct
          obtain ⟨dirty, regs⟩ := watches other peerOwner (fun e mem =>
            untouched e (List.mem_flatMap.mpr ⟨slot, by simp, mem⟩))
          obtain ⟨tailDirty, tailRegs⟩ := watchPeers other distinct (by
            intro e mem r registered
            rw [regs] at registered
            obtain ⟨item, included, touched⟩ := List.mem_flatMap.mp mem
            exact untouched e (List.mem_flatMap.mpr ⟨item, List.mem_cons_of_mem slot included, touched⟩)
              r registered)
          exact ⟨tailDirty.trans dirty, tailRegs.trans regs⟩

theorem add_unique (w : Listeners) (r : Registration) (unique : w.Unique) :
    (w.add r).Unique := by
  unfold Listeners.add
  split
  · exact unique
  · rename_i fresh
    change ((w.entries ++ [r]).map fun a => (a.client, a.target)).Nodup
    rw [List.map_append, List.nodup_append]
    refine ⟨unique, by simp, ?_⟩
    intro key mem other single same
    obtain rfl : other = (r.client, r.target) := by simpa using single
    obtain ⟨old, mem, eq⟩ := List.mem_map.mp mem
    obtain ⟨owner, target⟩ := Prod.mk.inj (eq.trans same)
    have seen : old ∈ w.forKey r.target := by simp [Listeners.forKey, mem, target]
    have present : (w.forKey r.target).any (·.client == r.client) = true :=
      List.any_eq_true.mpr ⟨old, seen, by simp [owner]⟩
    simp [present] at fresh

theorem clear_unique (w : Listeners) (client : Nat) (unique : w.Unique) :
    (w.clear client).Unique :=
  unique.sublist (List.filter_sublist.map _)

theorem deliver_unique (w : Listeners) (e : Effect) (unique : w.Unique) :
    (w.deliver e).Unique := by
  unfold Listeners.Unique Listeners.deliver
  rw [List.map_map]
  have key (r : Registration) :
      (fun a : Registration => (a.client, a.target))
        (if !e.retainedAfter && r.target == e.target then { r with stale := false } else r) =
        (r.client, r.target) := by split <;> rfl
  simp only [Function.comp_def, key]
  exact unique.sublist (List.filter_sublist.map _)

theorem slot_other_db (limits : Limits) (s : State) (origin : Invocation Queued)
    {slot : ExecutedSlot} {next : State} (h : runSlot limits s origin = .ok (slot, next))
    (db : Nat) (peer : db ≠ (s.server.session.connections origin.client).db) :
    next.server.database db = s.server.database db := by
  unfold runSlot at h
  split at h
  · cases h
    rfl
  · rename_i handler _
    cases eff : Effects.execute limits s.server (origin.map fun _ => handler) with
    | error reason => simp [eff, Except.mapError, Bind.bind, Except.bind] at h
    | ok result =>
      simp [eff, Except.mapError, Bind.bind, Except.bind] at h
      obtain ⟨rfl, rfl⟩ := h.symm
      have erases := Effects.execute_erases limits s.server _ eff
      simpa [State.signal, erases, Invocation.map] using
        Silmaril.Servers.Redis.ClockedTransaction.execute_other_database limits s.server
          origin.client db handler peer

end Silmaril.Proofs.Servers.Redis.ClockedTransaction.Watch
