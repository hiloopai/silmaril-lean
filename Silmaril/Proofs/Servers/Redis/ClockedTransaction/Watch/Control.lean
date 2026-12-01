module

public import Silmaril.Servers.Redis.ClockedTransaction.Watch.Defs
import Silmaril.Proofs.Servers.Redis.ClockedTransaction.Watch.Basic
import Silmaril.Servers.Redis.ClockedTransaction.Effects.Thms

public section

namespace Silmaril.Proofs.Servers.Redis.ClockedTransaction.Watch

open Silmaril.Servers.Redis hiding Reply
open Silmaril.Servers.Redis.ClockedTransaction.Watch
open Silmaril.Servers.Redis.Data (Limits)
open Transaction.Dispatch (stepWith)

theorem watch_inside (limits : Limits) (s : State) (call : Invocation Action)
    (key : Key) (more : List Key) (action : call.command = .watch key more)
    (bounds : ClockedArgv.Fits limits (ListArgv.ascii "WATCH" :: key :: more))
    (rev : History Queued) (dirty : Bool) (queued : s.queues call.client = .multi rev dirty) :
    dispatch limits s call = .ok ⟨some .watchInsideMulti, [], [], s⟩ := by
  simp [dispatch, action, bounds, queued, pure, Except.pure]

theorem watch_register (limits : Limits) (s : State) (call : Invocation Action)
    (key : Key) (more : List Key) (action : call.command = .watch key more)
    (bounds : ClockedArgv.Fits limits (ListArgv.ascii "WATCH" :: key :: more))
    (idle : s.queues call.client = .idle) (clean : s.listeners.dirty call.client = false)
    (db : Nat) (selected : (s.server.session.connections call.client).db = db)
    (before : Data.ClockedStore.Database) (configured : s.server.database db = some before) :
    dispatch limits s call =
      .ok ⟨some (.dispatch .ok), [], [], { s with listeners := ((key :: more).foldl
        (fun w k => w.add ⟨call.client, ⟨db, k⟩,
          ClockedTransaction.Effects.expired before k .lookup⟩) s.listeners) }⟩ := by
  simp [dispatch, action, bounds, idle, clean, selected, configured, pure, Except.pure]

theorem idle_controls (limits : Limits) (s : State) (client : Nat)
    (idle : s.queues client = .idle) :
    dispatchEntries limits s client .exec = .ok ⟨some (.dispatch (.error .execWithoutMulti)), [], [], s⟩ ∧
    dispatchEntries limits s client .discard =
      .ok ⟨some (.dispatch (.error .discardWithoutMulti)), [], [], s⟩ := by
  have unchanged : s.setQueue client .idle = s := by
    cases s
    simp only [State.setQueue, State.mk.injEq, true_and, and_true]
    funext id
    by_cases same : id = client <;> simp_all
  simp [dispatchEntries, idle, closesWatchScope, stepWith, finish, unchanged, pure, Except.pure]

theorem dirty_exec (limits : Limits) (s : State) (client : Nat) (rev : History Queued)
    (dirty : s.queues client = .multi rev true) :
    dispatchEntries limits s client .exec =
      .ok ⟨some (.dispatch (.error (.execAbort .previousErrors))), [], [],
        (s.clear client).setQueue client .idle⟩ := by
  simp [dispatchEntries, dirty, closesWatchScope, stepWith, finish, pure, Except.pure]

theorem watch_abort (limits : Limits) (s : State) (client : Nat) (rev : History Queued)
    (queue : s.queues client = .multi rev false)
    (dirty : (s.listeners.newlyExpired s.server client || s.listeners.dirty client) = true) :
    dispatchEntries limits s client .exec =
      .ok ⟨some .nullExec, [], [], (s.clear client).setQueue client .idle⟩ := by
  simp [dispatchEntries, queue, closesWatchScope, dirty]

theorem bad_exec (limits : Limits) (s : State) (client : Nat) :
    dispatchEntries limits s client
      (.rejected (.transaction (.session (.transaction (.wrongArity .exec))))) =
      .ok ⟨some (.dispatch (.error (.execAbort .wrongArity))), [], [],
        (s.clear client).setQueue client .idle⟩ := by
  cases h : s.queues client <;> rfl

theorem discard_open (limits : Limits) (s : State) (client : Nat) (rev : History Queued)
    (dirty : Bool) (queue : s.queues client = .multi rev dirty) :
    dispatchEntries limits s client .discard =
      .ok ⟨some (.dispatch .ok), [], [], (s.clear client).setQueue client .idle⟩ := by
  simp [dispatchEntries, queue, closesWatchScope, stepWith, finish, pure, Except.pure]

theorem watch_dirty_command (limits : Limits) (s : State) (client : Nat)
    (origin : Invocation Queued) (rev : History Queued) (dirty : Bool)
    (queue : s.queues client = .multi rev dirty) (watched : s.listeners.dirty client = true) :
    dispatchEntries limits s client (.command origin) = .ok ⟨some (.dispatch .queued), [], [], s⟩ := by
  simp [dispatchEntries, queue, watched]

theorem queue_unwatch (limits : Limits) (s : State) (call : Invocation Action)
    (unwatch : call.command = .unwatch) (rev : History Queued)
    (queue : s.queues call.client = .multi rev false)
    (clean : s.listeners.dirty call.client = false) :
    dispatch limits s call = .ok ⟨some (.dispatch .queued), [], [],
      s.setQueue call.client (.multi (call.map (fun _ => .unwatch) :: rev) false)⟩ := by
  simp [dispatch, unwatch, dispatchEntries, queue, clean, closesWatchScope, stepWith, finish, pure, Except.pure]

theorem idle_unwatch (limits : Limits) (s : State) (call : Invocation Action)
    (unwatch : call.command = .unwatch) (idle : s.queues call.client = .idle) :
    dispatch limits s call = .ok ⟨some (.dispatch (.immediate .unwatch)), [], [], s.clear call.client⟩ := by
  have unchanged : s.setQueue call.client .idle = s := by
    cases s
    simp only [State.setQueue, State.mk.injEq, true_and, and_true]
    funext id
    by_cases same : id = call.client <;> simp_all
  simp [dispatch, unwatch, dispatchEntries, idle, closesWatchScope, stepWith, finish,
    unchanged, runSlot, Invocation.map, Bind.bind, Except.bind, pure, Except.pure]

/-- This equation places issuer cleanup before the first original FIFO slot.
An error from any slot is the result of the entire call. -/
theorem exec_body (limits : Limits) (s : State) (client : Nat) (rev : History Queued)
    (queue : s.queues client = .multi rev false) (clean : s.listeners.dirty client = false)
    (visible : s.listeners.newlyExpired s.server client = false) :
    dispatchEntries limits s client .exec =
      (runBatch limits client ((s.clear client).setQueue client .idle) rev.reverse).map
        (fun (slots, next) => ⟨some (.dispatch (.exec (slots.map ExecutedSlot.reply))),
          slots, slots.flatMap ExecutedSlot.effects, next⟩) := by
  simp [dispatchEntries, queue, clean, visible, closesWatchScope, stepWith, finish, pure, Except.pure]
  rfl

private theorem finish_peer (limits : Limits) (s : State) (client other : Nat)
    (plan : Transaction.Dispatch.Response (Invocation Queued) Rejection) (result : Result)
    (h : finish limits s client plan = .ok result) :
    result.after.queues other = s.queues other := by
  cases plan with
  | immediate origin =>
    cases one : runSlot limits s origin with
    | error e => simp [finish, one, Bind.bind, Except.bind] at h
    | ok pair =>
      obtain ⟨slot, next⟩ := pair
      simp [finish, one, Bind.bind, Except.bind, pure, Except.pure] at h
      subst result
      rw [(slot_frame limits s origin one).2.2.1]
  | exec fifo =>
    cases batch : runBatch limits client s fifo with
    | error e => simp [finish, batch, Bind.bind, Except.bind] at h
    | ok pair =>
      obtain ⟨slots, next⟩ := pair
      simp [finish, batch, Bind.bind, Except.bind, pure, Except.pure] at h
      subst result
      rw [(batch_frame limits client s fifo batch).2.1]
  | ok | queued | error => cases h; rfl

theorem entries_peer (limits : Limits) (s : State) (client other : Nat)
    (request : Request) (result : Result) (peer : other ≠ client)
    (h : dispatchEntries limits s client request = .ok result) :
    result.after.queues other = s.queues other := by
  have closed (queue : Queue) :
      ((if closesWatchScope (s.queues client) request then s.clear client else s).setQueue client queue).queues
        other = s.queues other := by
    split <;> simp [State.setQueue, State.clear, peer]
  unfold dispatchEntries at h
  dsimp only at h
  split at h
  · split at h
    · cases h
      exact closed .idle
    · exact (finish_peer _ _ _ _ _ _ h).trans (closed _)
  · split at h
    · cases h
      rfl
    · exact (finish_peer _ _ _ _ _ _ h).trans (closed _)
  · exact (finish_peer _ _ _ _ _ _ h).trans (closed _)

theorem dispatch_peer (limits : Limits) (s : State) (call : Invocation Action)
    (other : Nat) (result : Result) (peer : other ≠ call.client)
    (h : dispatch limits s call = .ok result) :
    result.after.queues other = s.queues other := by
  cases request : call.command with
  | watch key more =>
    by_cases bounds : ClockedArgv.Fits limits (ListArgv.ascii "WATCH" :: key :: more)
    · cases queue : s.queues call.client with
      | idle =>
        cases dirty : s.listeners.dirty call.client
        · cases cfg : s.server.database (s.server.session.connections call.client).db <;>
            simp [dispatch, request, bounds, queue, dirty, cfg, pure, Except.pure] at h
          subst result
          rfl
        · simp [dispatch, request, bounds, queue, dirty, pure, Except.pure] at h
          subst result
          rfl
      | multi rev dirty =>
        rw [watch_inside limits s call key more request bounds rev dirty queue] at h
        cases h
        rfl
    · simp [dispatch, request, bounds, Bind.bind, Except.bind] at h
  | unwatch | wrongArity =>
    exact entries_peer _ _ _ _ _ _ peer (by simpa only [dispatch, request] using h)
  | transaction action =>
    cases action with
    | command handler =>
      cases profile : supported handler
      · simp [dispatch, request, profile, Bind.bind, Except.bind] at h
      · exact entries_peer _ _ _ _ _ _ peer (by simpa [dispatch, request, profile] using h)
    | multi | discard | exec | rejected =>
      exact entries_peer _ _ _ _ _ _ peer (by simpa only [dispatch, request] using h)

theorem sample_due (limits : Limits) (s : State) (db : Nat) (key : Key)
    (before : Data.ClockedStore.Database) (selected : s.server.database db = some before)
    (due : ClockedTransaction.Effects.expired before key .active = true) :
    let e : ClockedTransaction.Effects.Effect := ⟨⟨db, key⟩, .activeExpiry⟩
    runStep limits s (.sample db key) =
      .ok ⟨none, [], [e], s.signal (s.server.sample db key) [e]⟩ ∧
    ((s.server.sample db key).database db).bind (·.entries key) = none := by
  obtain ⟨effects, absent⟩ := ClockedTransaction.Effects.sample_due s.server db key selected due
  exact ⟨by simp [runStep, effects, Except.mapError, Bind.bind, Except.bind, pure, Except.pure], absent⟩

end Silmaril.Proofs.Servers.Redis.ClockedTransaction.Watch
