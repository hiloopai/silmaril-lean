module

public import Silmaril.Servers.Redis.ClockedTransaction.Watch.Defs
import Silmaril.Proofs.Servers.Redis.ClockedTransaction.Watch.Basic
import Silmaril.Proofs.Servers.Redis.ClockedTransaction.Watch.Control

public section

namespace Silmaril.Servers.Redis.ClockedTransaction.Watch

open Data (Limits)
open Effects (Effect)
open SessionTransaction.Watch (WatchedKey)

/-- A repeated DB/key keeps the original registration, including its stale bit. -/
theorem add_duplicate (w : Listeners) (r old : Registration)
    (mem : old ∈ w.forKey r.target) (owner : old.client = r.client) :
    w.add r = w :=
  @Silmaril.Proofs.Servers.Redis.ClockedTransaction.Watch.add_duplicate w r old mem owner

/-- A fresh registration appends to both source list projections. -/
theorem add_order (w : Listeners) (r : Registration) (clean : w.dirty r.client = false)
    (fresh : (w.forKey r.target).any (·.client == r.client) = false) :
    (w.add r).forKey r.target = w.forKey r.target ++ [r] ∧
    (w.add r).forClient r.client = w.forClient r.client ++ [r] :=
  @Silmaril.Proofs.Servers.Redis.ClockedTransaction.Watch.add_order w r clean fresh

/-- Removing one client preserves the per-key order of all survivors. -/
theorem clear_order (w : Listeners) (client : Nat) (target : WatchedKey) :
    (w.clear client).forKey target = (w.forKey target).filter (·.client != client) :=
  @Silmaril.Proofs.Servers.Redis.ClockedTransaction.Watch.clear_order w client target

theorem clear_peer (w : Listeners) (client other : Nat) (peer : other ≠ client) :
    (w.clear client).forClient other = w.forClient other ∧
    (w.clear client).dirty other = w.dirty other :=
  @Silmaril.Proofs.Servers.Redis.ClockedTransaction.Watch.clear_peer w client other peer

/-- Preflight examines the retained deadline with the strict lookup cutoff. -/
theorem expired_iff (s : ClockedSession.Server) (target : WatchedKey) :
    expired s target = true ↔
      ∃ before value deadline, s.database target.db = some before ∧
        before.entries target.key = some ⟨value, some deadline⟩ ∧ deadline.val < s.now.val :=
  @Silmaril.Proofs.Servers.Redis.ClockedTransaction.Watch.expired_iff s target

theorem preflight_iff (w : Listeners) (s : ClockedSession.Server) (client : Nat) :
    w.newlyExpired s client = true ↔
      ∃ r ∈ w.forClient client, r.stale = false ∧ expired s r.target = true :=
  @Silmaril.Proofs.Servers.Redis.ClockedTransaction.Watch.preflight_iff w s client

theorem invalidated_member (w : Listeners) (e : Effect) (client : Nat)
    (h : client ∈ w.invalidated e) :
    ∃ r ∈ w.forClient client, r.target = e.target ∧ r.stale = false :=
  @Silmaril.Proofs.Servers.Redis.ClockedTransaction.Watch.invalidated_member w e client h

theorem invalidated_unblocked (w : Listeners) (e : Effect) (client : Nat)
    (walk : e.retainedAfter = false ∨ ∀ r ∈ w.forKey e.target, r.stale = false) :
    client ∈ w.invalidated e ↔
      ∃ r ∈ w.forClient client, r.target = e.target ∧ r.stale = false :=
  @Silmaril.Proofs.Servers.Redis.ClockedTransaction.Watch.invalidated_unblocked w e client walk

/-- A retained touch visits only live watchers preceding the first stale watcher. -/
theorem retained_break (w : Listeners) (e : Effect) (retained : e.retainedAfter = true)
    (earlier suffix : List Registration) (stale : Registration)
    (order : w.forKey e.target = earlier ++ stale :: suffix)
    (fresh : ∀ r ∈ earlier, r.stale = false) (stop : stale.stale = true) :
    w.invalidated e = earlier.map Registration.client :=
  @Silmaril.Proofs.Servers.Redis.ClockedTransaction.Watch.retained_break w e retained earlier suffix stale order fresh stop

/-- A delivery to a live watcher unregisters all of that client’s keys. -/
theorem deliver_invalidated (w : Listeners) (e : Effect) (client : Nat)
    (hit : client ∈ w.invalidated e) :
    (w.deliver e).dirty client = true ∧ (w.deliver e).forClient client = [] :=
  @Silmaril.Proofs.Servers.Redis.ClockedTransaction.Watch.deliver_invalidated w e client hit

theorem deliver_survivor (w : Listeners) (e : Effect) (client : Nat)
    (miss : client ∉ w.invalidated e) :
    (w.deliver e).dirty client = w.dirty client ∧
    (w.deliver e).forClient client = (w.forClient client).map (fun r =>
      if !e.retainedAfter && r.target == e.target then { r with stale := false } else r) :=
  @Silmaril.Proofs.Servers.Redis.ClockedTransaction.Watch.deliver_survivor w e client miss

/-- A client with no matching DB/key retains its watch state exactly. -/
theorem deliver_peer (w : Listeners) (e : Effect) (client : Nat)
    (other : ∀ r ∈ w.forClient client, r.target ≠ e.target) :
    (w.deliver e).dirty client = w.dirty client ∧
    (w.deliver e).forClient client = w.forClient client :=
  @Silmaril.Proofs.Servers.Redis.ClockedTransaction.Watch.deliver_peer w e client other

theorem deliverAll_peer (w : Listeners) (effects : List Effect) (client : Nat)
    (other : ∀ e ∈ effects, ∀ r ∈ w.forClient client, r.target ≠ e.target) :
    (w.deliverAll effects).dirty client = w.dirty client ∧
    (w.deliverAll effects).forClient client = w.forClient client :=
  @Silmaril.Proofs.Servers.Redis.ClockedTransaction.Watch.deliverAll_peer w effects client other

/-- Expiry deletion clears a stale snapshot without dirtying its client. -/
theorem passive_or_active_delete (w : Listeners) (target : WatchedKey) (kind : Effects.Kind)
    (deletion : kind = .passiveExpiry ∨ kind = .activeExpiry) (client : Nat)
    (stale : ∀ r ∈ w.forClient client, r.target = target → r.stale = true) :
    let e : Effect := ⟨target, kind⟩
    (w.deliver e).dirty client = w.dirty client ∧
    (w.deliver e).forClient client = (w.forClient client).map (fun r =>
      if r.target == target then { r with stale := false } else r) :=
  @Silmaril.Proofs.Servers.Redis.ClockedTransaction.Watch.passive_or_active_delete w target kind deletion client stale

/-- Plain SET signals on a visible key, including an identical retained value. -/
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
      next.listeners.forClient r.client = [] :=
  @Silmaril.Proofs.Servers.Redis.ClockedTransaction.Watch.set_invalidates limits s origin key bytes handler target r route before selected live mem fresh

theorem slot_frame (limits : Limits) (s : State) (origin : Invocation Queued)
    {slot : ExecutedSlot} {next : State} (h : runSlot limits s origin = .ok (slot, next)) :
    slot.origin = origin ∧ slot.after = next.server ∧ next.queues = s.queues ∧
    next.server.now = s.server.now ∧
    (∀ other ≠ origin.client, next.server.session.connections other = s.server.session.connections other) ∧
    ∀ other ≠ origin.client,
      (∀ e ∈ slot.effects, ∀ r ∈ s.listeners.forClient other, r.target ≠ e.target) →
      next.listeners.dirty other = s.listeners.dirty other ∧
      next.listeners.forClient other = s.listeners.forClient other :=
  @Silmaril.Proofs.Servers.Redis.ClockedTransaction.Watch.slot_frame limits s origin slot next h

/-- Every successful EXEC body preserves FIFO origins and the common clock. -/
theorem batch_frame (limits : Limits) (client : Nat) (s : State) (fifo : History Queued)
    {slots : List ExecutedSlot} {next : State} (h : runBatch limits client s fifo = .ok (slots, next)) :
    slots.map ExecutedSlot.origin = fifo ∧ next.queues = s.queues ∧ next.server.now = s.server.now ∧
    (∀ slot ∈ slots, slot.after.now = s.server.now) ∧
    (∀ other ≠ client, next.server.session.connections other = s.server.session.connections other) ∧
    ∀ other ≠ client,
      (∀ e ∈ slots.flatMap ExecutedSlot.effects, ∀ r ∈ s.listeners.forClient other, r.target ≠ e.target) →
      next.listeners.dirty other = s.listeners.dirty other ∧
      next.listeners.forClient other = s.listeners.forClient other :=
  @Silmaril.Proofs.Servers.Redis.ClockedTransaction.Watch.batch_frame limits client s fifo slots next h

theorem add_unique (w : Listeners) (r : Registration) (unique : w.Unique) :
    (w.add r).Unique :=
  @Silmaril.Proofs.Servers.Redis.ClockedTransaction.Watch.add_unique w r unique

theorem clear_unique (w : Listeners) (client : Nat) (unique : w.Unique) :
    (w.clear client).Unique :=
  @Silmaril.Proofs.Servers.Redis.ClockedTransaction.Watch.clear_unique w client unique

theorem deliver_unique (w : Listeners) (e : Effect) (unique : w.Unique) :
    (w.deliver e).Unique :=
  @Silmaril.Proofs.Servers.Redis.ClockedTransaction.Watch.deliver_unique w e unique

theorem slot_other_db (limits : Limits) (s : State) (origin : Invocation Queued)
    {slot : ExecutedSlot} {next : State} (h : runSlot limits s origin = .ok (slot, next))
    (db : Nat) (peer : db ≠ (s.server.session.connections origin.client).db) :
    next.server.database db = s.server.database db :=
  @Silmaril.Proofs.Servers.Redis.ClockedTransaction.Watch.slot_other_db limits s origin slot next h db peer

theorem watch_inside (limits : Limits) (s : State) (call : Invocation Action)
    (key : Key) (more : List Key) (action : call.command = .watch key more)
    (bounds : ClockedArgv.Fits limits (ListArgv.ascii "WATCH" :: key :: more))
    (rev : History Queued) (dirty : Bool) (queued : s.queues call.client = .multi rev dirty) :
    dispatch limits s call = .ok ⟨some .watchInsideMulti, [], [], s⟩ :=
  @Silmaril.Proofs.Servers.Redis.ClockedTransaction.Watch.watch_inside limits s call key more action bounds rev dirty queued

theorem watch_register (limits : Limits) (s : State) (call : Invocation Action)
    (key : Key) (more : List Key) (action : call.command = .watch key more)
    (bounds : ClockedArgv.Fits limits (ListArgv.ascii "WATCH" :: key :: more))
    (idle : s.queues call.client = .idle) (clean : s.listeners.dirty call.client = false)
    (db : Nat) (selected : (s.server.session.connections call.client).db = db)
    (before : Data.ClockedStore.Database) (configured : s.server.database db = some before) :
    dispatch limits s call =
      .ok ⟨some (.dispatch .ok), [], [], { s with listeners := ((key :: more).foldl
        (fun w k => w.add ⟨call.client, ⟨db, k⟩,
          ClockedTransaction.Effects.expired before k .lookup⟩) s.listeners) }⟩ :=
  @Silmaril.Proofs.Servers.Redis.ClockedTransaction.Watch.watch_register limits s call key more action bounds idle clean db selected before configured

theorem idle_controls (limits : Limits) (s : State) (client : Nat)
    (idle : s.queues client = .idle) :
    dispatchEntries limits s client .exec = .ok ⟨some (.dispatch (.error .execWithoutMulti)), [], [], s⟩ ∧
    dispatchEntries limits s client .discard =
      .ok ⟨some (.dispatch (.error .discardWithoutMulti)), [], [], s⟩ :=
  @Silmaril.Proofs.Servers.Redis.ClockedTransaction.Watch.idle_controls limits s client idle

/-- Dirty EXEC takes precedence even when the watch flag or preflight would fail. -/
theorem dirty_exec (limits : Limits) (s : State) (client : Nat) (rev : History Queued)
    (dirty : s.queues client = .multi rev true) :
    dispatchEntries limits s client .exec =
      .ok ⟨some (.dispatch (.error (.execAbort .previousErrors))), [], [],
        (s.clear client).setQueue client .idle⟩ :=
  @Silmaril.Proofs.Servers.Redis.ClockedTransaction.Watch.dirty_exec limits s client rev dirty

/-- Preflight or dirty CAS aborts a clean queue without running any slots. -/
theorem watch_abort (limits : Limits) (s : State) (client : Nat) (rev : History Queued)
    (queue : s.queues client = .multi rev false)
    (dirty : (s.listeners.newlyExpired s.server client || s.listeners.dirty client) = true) :
    dispatchEntries limits s client .exec =
      .ok ⟨some .nullExec, [], [], (s.clear client).setQueue client .idle⟩ :=
  @Silmaril.Proofs.Servers.Redis.ClockedTransaction.Watch.watch_abort limits s client rev queue dirty

theorem bad_exec (limits : Limits) (s : State) (client : Nat) :
    dispatchEntries limits s client
      (.rejected (.transaction (.session (.transaction (.wrongArity .exec))))) =
      .ok ⟨some (.dispatch (.error (.execAbort .wrongArity))), [], [],
        (s.clear client).setQueue client .idle⟩ :=
  @Silmaril.Proofs.Servers.Redis.ClockedTransaction.Watch.bad_exec limits s client

theorem discard_open (limits : Limits) (s : State) (client : Nat) (rev : History Queued)
    (dirty : Bool) (queue : s.queues client = .multi rev dirty) :
    dispatchEntries limits s client .discard =
      .ok ⟨some (.dispatch .ok), [], [], (s.clear client).setQueue client .idle⟩ :=
  @Silmaril.Proofs.Servers.Redis.ClockedTransaction.Watch.discard_open limits s client rev dirty queue

theorem watch_dirty_command (limits : Limits) (s : State) (client : Nat)
    (origin : Invocation Queued) (rev : History Queued) (dirty : Bool)
    (queue : s.queues client = .multi rev dirty) (watched : s.listeners.dirty client = true) :
    dispatchEntries limits s client (.command origin) = .ok ⟨some (.dispatch .queued), [], [], s⟩ :=
  @Silmaril.Proofs.Servers.Redis.ClockedTransaction.Watch.watch_dirty_command limits s client origin rev dirty queue watched

theorem queue_unwatch (limits : Limits) (s : State) (call : Invocation Action)
    (unwatch : call.command = .unwatch) (rev : History Queued)
    (queue : s.queues call.client = .multi rev false)
    (clean : s.listeners.dirty call.client = false) :
    dispatch limits s call = .ok ⟨some (.dispatch .queued), [], [],
      s.setQueue call.client (.multi (call.map (fun _ => .unwatch) :: rev) false)⟩ :=
  @Silmaril.Proofs.Servers.Redis.ClockedTransaction.Watch.queue_unwatch limits s call unwatch rev queue clean

theorem idle_unwatch (limits : Limits) (s : State) (call : Invocation Action)
    (unwatch : call.command = .unwatch) (idle : s.queues call.client = .idle) :
    dispatch limits s call = .ok ⟨some (.dispatch (.immediate .unwatch)), [], [], s.clear call.client⟩ :=
  @Silmaril.Proofs.Servers.Redis.ClockedTransaction.Watch.idle_unwatch limits s call unwatch idle

/-- The issuer unregisters before the first original slot. Touches follow FIFO order. -/
theorem exec_body (limits : Limits) (s : State) (client : Nat) (rev : History Queued)
    (queue : s.queues client = .multi rev false) (clean : s.listeners.dirty client = false)
    (visible : s.listeners.newlyExpired s.server client = false) :
    dispatchEntries limits s client .exec =
      (runBatch limits client ((s.clear client).setQueue client .idle) rev.reverse).map
        (fun (slots, next) => ⟨some (.dispatch (.exec (slots.map ExecutedSlot.reply))),
          slots, slots.flatMap ExecutedSlot.effects, next⟩) :=
  @Silmaril.Proofs.Servers.Redis.ClockedTransaction.Watch.exec_body limits s client rev queue clean visible

theorem entries_peer (limits : Limits) (s : State) (client other : Nat)
    (request : Request) (result : Result) (peer : other ≠ client)
    (h : dispatchEntries limits s client request = .ok result) :
    result.after.queues other = s.queues other :=
  @Silmaril.Proofs.Servers.Redis.ClockedTransaction.Watch.entries_peer limits s client other request result peer h

theorem dispatch_peer (limits : Limits) (s : State) (call : Invocation Action)
    (other : Nat) (result : Result) (peer : other ≠ call.client)
    (h : dispatch limits s call = .ok result) :
    result.after.queues other = s.queues other :=
  @Silmaril.Proofs.Servers.Redis.ClockedTransaction.Watch.dispatch_peer limits s call other result peer h

theorem sample_due (limits : Limits) (s : State) (db : Nat) (key : Key)
    (before : Data.ClockedStore.Database) (selected : s.server.database db = some before)
    (due : ClockedTransaction.Effects.expired before key .active = true) :
    let e : ClockedTransaction.Effects.Effect := ⟨⟨db, key⟩, .activeExpiry⟩
    runStep limits s (.sample db key) =
      .ok ⟨none, [], [e], s.signal (s.server.sample db key) [e]⟩ ∧
    ((s.server.sample db key).database db).bind (·.entries key) = none :=
  @Silmaril.Proofs.Servers.Redis.ClockedTransaction.Watch.sample_due limits s db key before selected due

end Silmaril.Servers.Redis.ClockedTransaction.Watch
