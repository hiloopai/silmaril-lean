module

public import Silmaril.Servers.Redis.ClockedTransaction.Watch.Overlap.Defs
import Silmaril.Proofs.Servers.Redis.ClockedTransaction.Watch.LegacySlots
import Silmaril.Proofs.Servers.Redis.ClockedTransaction.Watch.LegacyListeners
import Silmaril.Proofs.Servers.Redis.ClockedTransaction.Watch.Control
import Silmaril.Proofs.Servers.Redis.ClockedTransaction.Watch.Basic

public section

namespace Silmaril.Proofs.Servers.Redis.ClockedTransaction.Watch.Legacy

open Silmaril.Servers.Redis hiding Reply
open Silmaril.Servers.Redis.ClockedTransaction.Watch
open Silmaril.Servers.Redis.ClockedTransaction.Watch.Legacy
open Silmaril.Servers.Redis.Data (Limits)
open Silmaril.Servers.Redis.Lifetime (Millis)
open Silmaril.Servers.Redis.ClockedTransaction.Overlap.Legacy
  (Position liftHandler liftHandlerReply liftRejection)
open Transaction.Dispatch (stepWith)

private theorem setQueue_agrees (position : Position) (now : Millis) (s : State) (old : Server)
    (agree : Agrees position now s old) (actor : Nat) (queue : SessionTransaction.Watch.Queue) :
    Agrees position now (s.setQueue actor (liftLegacyQueue position actor queue))
      (old.setQueue actor queue) := by
  refine ⟨agree.1, fun client => ?_, agree.2.2.1, agree.2.2.2⟩
  by_cases same : client = actor
  · subst client
    simp [State.setQueue, SessionTransaction.Watch.Server.setQueue]
  · simp [State.setQueue, SessionTransaction.Watch.Server.setQueue, same, agree.2.1 client]

private theorem clear_agrees (position : Position) (now : Millis) (s : State) (old : Server)
    (agree : Agrees position now s old) (actor : Nat) :
    Agrees position now (s.clear actor) (old.setWatch actor .empty) := by
  exact ⟨agree.1, agree.2.1, clear_fresh _ _ agree.2.2.1, fun client => by
    simp [State.clear, SessionTransaction.Watch.Server.setWatch, registration_clear, agree.2.2.2 client]⟩

private theorem dirty_eq (position : Position) (now : Millis) (s : State) (old : Server)
    (agree : Agrees position now s old) (actor : Nat) :
    s.listeners.dirty actor =
      match old.watches actor with
      | .dirty => true
      | .listening _ => false := by
  have flags := agree.2.2.2 actor
  cases h : s.listeners.dirty actor <;> simp [registration, h] at flags <;> rw [← flags]

private theorem queue_unchanged (s : State) (client : Nat) (q : Queue) (h : s.queues client = q) :
    s.setQueue client q = s := by
  cases s
  simp only [State.setQueue, State.mk.injEq, true_and, and_true]
  funext id
  by_cases eq : id = client <;> simp_all

private theorem aborts_agrees (reason : SessionTransaction.Rejection) :
    (Rejection.transaction (liftRejection reason)).aborts = reason.aborts := by
  cases reason with
  | transaction reason => cases reason with
    | unknownCommand => rfl
    | wrongArity name => cases name <;> rfl
  | selectWrongArity | echoWrongArity => rfl

private theorem execute_setQueue (old : Server) (other actor : Nat) (queue : SessionTransaction.Watch.Queue)
    (command : SessionTransaction.Watch.QueuedCommand) :
    (old.setQueue actor queue).executeEntry other command =
      let (answer, next) := old.executeEntry other command
      (answer, next.setQueue actor queue) := by
  cases command with
  | unwatch => rfl
  | transaction handler =>
    simp only [SessionTransaction.Watch.Server.executeEntry, SessionTransaction.Watch.Server.setQueue]
    cases SessionTransaction.executeWith Silmaril.Servers.Redis.step other old.session handler with
    | mk answer session =>
      dsimp only
      generalize SessionTransaction.Watch.entryModifications old.session other handler answer = keys
      induction keys generalizing old with
      | nil => rfl
      | cons key tail ih =>
        exact ih (old.notifyModified key)

private theorem fifo_setQueue (old : Server) (client : Nat) (queue : SessionTransaction.Watch.Queue)
    (fifo : List Entry) :
    SessionTransaction.Watch.Server.executeQueue client (old.setQueue client queue) fifo =
      let (answers, next) := SessionTransaction.Watch.Server.executeQueue client old fifo
      (answers, next.setQueue client queue) := by
  induction fifo generalizing old with
  | nil => rfl
  | cons entry fifo ih =>
    simp only [SessionTransaction.Watch.Server.executeQueue, Silmaril.Servers.Redis.runSchedule, execute_setQueue]
    cases h : old.executeEntry client entry.2 with
    | mk answer next =>
      have tail := ih next
      cases hr : SessionTransaction.Watch.Server.executeQueue client next fifo with
      | mk replies final =>
        simp only [hr] at tail
        simp only [tail, hr]


private theorem execute_session (old : Server) (client : Nat)
    (command : SessionTransaction.Watch.QueuedCommand) :
    (old.executeEntry client command).2.session =
      match command with
      | .unwatch => old.session
      | .transaction handler =>
        (SessionTransaction.executeWith Silmaril.Servers.Redis.step client old.session handler).2 := by
  cases command with
  | unwatch => rfl
  | transaction handler =>
    simp only [SessionTransaction.Watch.Server.executeEntry]
    cases h : SessionTransaction.executeWith Silmaril.Servers.Redis.step client old.session handler with
    | mk answer session =>
      simp only []
      have session_fold (initial : Server) (keys : List SessionTransaction.Watch.WatchedKey) :
          (keys.foldl SessionTransaction.Watch.Server.notifyModified initial).session = initial.session := by
        induction keys generalizing initial with
        | nil => rfl
        | cons key keys ih => exact ih (initial.notifyModified key)
      exact session_fold _ _

private theorem fifo_admitted_congr (client : Nat) (old next : Server) (fifo : List Entry)
    (same : old.session = next.session) :
    FIFOAdmitted client old fifo ↔ FIFOAdmitted client next fifo := by
  induction fifo generalizing old next with
  | nil => rfl
  | cons entry fifo ih =>
    simp only [FIFOAdmitted]
    have sessions : (old.executeEntry client entry.2).2.session =
        (next.executeEntry client entry.2).2.session := by
      simp only [execute_session]
      rw [same]
    have slots : SlotAdmitted old client entry = SlotAdmitted next client entry := by
      simp only [SlotAdmitted, same]
    rw [slots, ih _ _ sessions]

private theorem batch_legacy (limits : Limits) (position : Position) (now : Millis)
    (s : State) (old : Server) (client : Nat) (fifo : List Entry)
    (agree : Agrees position now s old) (admitted : FIFOAdmitted client old fifo) :
    ∃ slots next, runBatch limits client s (fifo.map (liftEntry position client)) = .ok (slots, next) ∧
      let expected := SessionTransaction.Watch.Server.executeQueue client old fifo
      slots.map (fun slot => slotReply slot.reply) =
        expected.1.map (fun op => .handler (liftHandlerReply op.resp)) ∧
      Agrees position now next expected.2 := by
  induction fifo generalizing s old with
  | nil => exact ⟨[], s, rfl, rfl, agree⟩
  | cons entry fifo ih =>
    obtain ⟨oneAdmitted, tailAdmitted⟩ := admitted
    obtain ⟨slot, mid, ran, answer, agrees⟩ := slot_legacy limits position now s old client entry
      agree oneAdmitted
    obtain ⟨slots, next, ranTail, answers, final⟩ := ih mid _ agrees tailAdmitted
    refine ⟨slot :: slots, next, ?_, ?_⟩
    · have owner : (liftEntry position client entry).client = client := rfl
      simp [runBatch, owner, ran, ranTail, Bind.bind, Except.bind, pure, Except.pure]
    · cases h : old.executeEntry client entry.2 with
      | mk first after =>
        rw [h] at answer answers final
        exact ⟨by simp [SessionTransaction.Watch.Server.executeQueue, Silmaril.Servers.Redis.runSchedule, h, answer, answers],
          by simpa [SessionTransaction.Watch.Server.executeQueue, Silmaril.Servers.Redis.runSchedule, h] using final⟩

private theorem watch_list (w : Listeners) (old : SessionTransaction.Watch.Registration)
    (client db : Nat) (keys : List Key)
    (live : ∀ r ∈ w.entries, r.stale = false) (agree : registration w client = old) :
    let next := keys.foldl (fun reg key => reg.add ⟨client, ⟨db, key⟩, false⟩) w
    (∀ r ∈ next.entries, r.stale = false) ∧
    ∀ other, registration next other =
      if other = client then keys.foldl (fun reg key => reg.add ⟨db, key⟩) old
      else registration w other := by
  induction keys generalizing w old with
  | nil =>
    refine ⟨live, fun other => ?_⟩
    by_cases same : other = client <;> simp_all
  | cons key keys ih =>
    let next := w.add ⟨client, ⟨db, key⟩, false⟩
    have nextLive := add_fresh w ⟨client, ⟨db, key⟩, false⟩ live rfl
    have nextAgrees : registration next client = old.add ⟨db, key⟩ := by
      simp [next, registration_add, agree]
    obtain ⟨live, eq⟩ := ih next (old.add ⟨db, key⟩) nextLive nextAgrees
    refine ⟨live, fun other => ?_⟩
    simp only [List.foldl_cons]
    rw [eq other]
    by_cases same : other = client <;> simp [same, next, registration_add]

private theorem entries_legacy (limits : Limits) (position : Position) (now : Millis)
    (s : State) (old : Server) (client : Nat) (request : SessionTransaction.Watch.DispatchRequest)
    (agree : Agrees position now s old) (admitted : DispatchAdmitted old client request) :
    ∃ result, dispatchEntries limits s client (liftDispatch position client request) = .ok result ∧
      let expected := old.dispatchEntries client request
      result.reply.map reply = some (liftResponse expected.1) ∧ Agrees position now result.after expected.2 := by
  have queues := agree.2.1 client
  have flags := dirty_eq position now s old agree client
  have clear := clear_agrees position now s old agree client
  have visible : s.listeners.newlyExpired s.server client = false := by
    rw [agree.1]
    exact persistent_preflight _ _ _ _
  cases request with
  | multi | discard | rejected =>
    first
      | rename_i reason
        have aborts := aborts_agrees reason
        cases h : old.queues client <;> cases hr : reason.aborts <;>
          simp [dispatchEntries, liftDispatch, queues, closesWatchScope, stepWith, aborts, h, hr,
            finish, pure, Except.pure, SessionTransaction.Watch.Server.dispatchEntries,
            SessionTransaction.Watch.closesWatchScope, Transaction.Dispatch.Queue.markDirty,
            liftResponse, ClockedTransaction.Overlap.Legacy.liftReply, liftB4Reply, liftB4Error, reply]
        all_goals first | exact setQueue_agrees _ _ _ _ agree _ _ | exact setQueue_agrees _ _ _ _ clear _ _
      | cases h : old.queues client <;>
          simp [dispatchEntries, liftDispatch, queues, liftLegacyQueue, closesWatchScope, stepWith, h,
            finish, pure, Except.pure, SessionTransaction.Watch.Server.dispatchEntries,
            SessionTransaction.Watch.closesWatchScope,
            liftResponse, ClockedTransaction.Overlap.Legacy.liftReply, liftB4Reply, liftB4Error, reply]
        all_goals first | exact setQueue_agrees _ _ _ _ agree _ _ | exact setQueue_agrees _ _ _ _ clear _ _
  | command entry =>
    cases h : old.queues client with
    | idle =>
      have nowIdle : s.queues client = .idle := by simpa [h, liftLegacyQueue] using queues
      have unchanged := queue_unchanged s client .idle nowIdle
      obtain ⟨slot, next, ran, answer, state⟩ := slot_legacy limits position now s old client entry agree (admitted.2 h)
      have final := setQueue_agrees position now next _ state client .idle
      have noQueue : next.setQueue client .idle = next :=
        queue_unchanged next client .idle ((Silmaril.Proofs.Servers.Redis.ClockedTransaction.Watch.slot_frame limits s (liftEntry position client entry) ran).2.2.1 ▸ nowIdle)
      change Agrees position now (next.setQueue client .idle) _ at final
      rw [noQueue] at final
      simp [dispatchEntries, liftDispatch, nowIdle, closesWatchScope, stepWith, finish, unchanged,
        ran, Bind.bind, Except.bind, pure, Except.pure, answer, reply, liftResponse,
        ClockedTransaction.Overlap.Legacy.liftReply, liftB4Reply, SessionTransaction.Watch.Server.dispatchEntries,
        SessionTransaction.Watch.closesWatchScope, h, final]
    | multi rev dirty =>
      cases hw : old.watches client <;> cases dirty <;>
        simp [dispatchEntries, liftDispatch, queues, h, hw, flags, liftLegacyQueue, stepWith,
          closesWatchScope, finish, pure, Except.pure, SessionTransaction.Watch.Server.dispatchEntries,
          SessionTransaction.Watch.closesWatchScope, liftResponse, reply, liftB4Reply,
          ClockedTransaction.Overlap.Legacy.liftReply]
      all_goals first | exact agree | exact setQueue_agrees _ _ _ _ agree _ _
  | exec =>
    cases h : old.queues client with
    | idle =>
      simp [dispatchEntries, liftDispatch, queues, h, liftLegacyQueue, closesWatchScope, stepWith,
        finish, pure, Except.pure, SessionTransaction.Watch.Server.dispatchEntries, SessionTransaction.Watch.closesWatchScope,
        liftResponse, reply, liftB4Reply, liftB4Error, ClockedTransaction.Overlap.Legacy.liftReply]
      exact setQueue_agrees _ _ _ _ agree _ _
    | multi rev dirty =>
      cases dirty with
      | true =>
        simp [dispatchEntries, liftDispatch, queues, h, liftLegacyQueue, closesWatchScope, stepWith,
          finish, pure, Except.pure, SessionTransaction.Watch.Server.dispatchEntries, SessionTransaction.Watch.closesWatchScope,
          liftResponse, reply, liftB4Reply, liftB4Error, ClockedTransaction.Overlap.Legacy.liftReply]
        exact setQueue_agrees _ _ _ _ clear _ _
      | false =>
        cases hw : old.watches client with
        | dirty =>
          simp [dispatchEntries, liftDispatch, queues, h, hw, flags, liftLegacyQueue, visible,
            closesWatchScope, SessionTransaction.Watch.Server.dispatchEntries, SessionTransaction.Watch.closesWatchScope,
            liftResponse, reply]
          exact setQueue_agrees _ _ _ _ clear _ _
        | listening keys =>
          let start := (s.clear client).setQueue client .idle
          let oldStart := (old.setWatch client .empty).setQueue client .idle
          have agrees := setQueue_agrees position now _ _ clear client .idle
          have initial : FIFOAdmitted client oldStart rev.reverse :=
            (fifo_admitted_congr client old oldStart rev.reverse rfl).mp
              (by simpa [DispatchAdmitted, h, hw] using admitted)
          obtain ⟨slots, next, ran, answers, final⟩ :=
            batch_legacy limits position now start oldStart client rev.reverse agrees initial
          have baseline := fifo_setQueue (old.setWatch client .empty) client .idle rev.reverse
          change SessionTransaction.Watch.Server.executeQueue client oldStart rev.reverse = _ at baseline
          rw [baseline] at answers final
          simp [dispatchEntries, liftDispatch, queues, h, hw, flags, liftLegacyQueue, visible,
            closesWatchScope, stepWith, finish, ← List.map_reverse, ran, start, Bind.bind, Except.bind,
            pure, Except.pure, SessionTransaction.Watch.Server.dispatchEntries, SessionTransaction.Watch.closesWatchScope,
            liftResponse, reply, liftB4Reply, ClockedTransaction.Overlap.Legacy.liftReply, List.map_map,
            Function.comp_def, answers, final]

theorem dispatch_legacy (limits : Limits) (position : Position) (now : Millis)
    (s : State) (old : Server) (client occurrence : Nat) (request : ClockedTransaction.Watch.Legacy.Request)
    (agree : Agrees position now s old) (admitted : Admitted limits old client request) :
    ∃ result, dispatch limits s (liftCall position client occurrence request) = .ok result ∧
      let expected := old.dispatch client request
      result.reply.map reply = some (liftResponse expected.1) ∧ Agrees position now result.after expected.2 := by
  have queues := agree.2.1 client
  have flags := dirty_eq position now s old agree client
  cases request with
  | transaction request =>
    have comparison := entries_legacy limits position now s old client
      (SessionTransaction.Watch.liftRequest request) agree admitted
    cases request with
    | multi | exec | discard | rejected =>
      simpa [dispatch, liftCall, liftDispatch, liftRequest, ClockedTransaction.toRequest,
        Invocation.map, SessionTransaction.Watch.Server.dispatch, SessionTransaction.Watch.liftRequest]
        using comparison
    | command entry =>
      obtain ⟨id, handler⟩ := entry
      have permitted : supported (liftHandler handler) = true :=
        lift_supported (id, .transaction handler) admitted.1
      simpa [dispatch, liftCall, liftDispatch, liftEntry, liftRequest,
        ClockedTransaction.toRequest, Invocation.map, permitted,
        SessionTransaction.Watch.Server.dispatch, SessionTransaction.Watch.liftRequest,
        SessionTransaction.Watch.liftEntry] using comparison
  | unwatch id =>
    have comparison := entries_legacy limits position now s old client (.command (id, .unwatch)) agree
      ⟨True.intro, fun _ => ⟨True.intro, True.intro⟩⟩
    simpa [dispatch, liftCall, liftDispatch, liftEntry, Invocation.map,
      SessionTransaction.Watch.Server.dispatch] using comparison
  | wrongArity control =>
    let queue := (old.queues client).markDirty
    have final := setQueue_agrees position now s old agree client queue
    cases h : old.queues client <;>
      simp [dispatch, liftCall, dispatchEntries, queues, h, closesWatchScope, liftLegacyQueue,
        Rejection.aborts, stepWith, finish, pure, Except.pure, reply,
        Transaction.Dispatch.Queue.markDirty, SessionTransaction.Watch.Server.dispatch,
        liftResponse, queue] at final ⊢
    all_goals exact final
  | watch key more =>
    obtain ⟨bounds, configured⟩ := admitted
    cases h : old.queues client with
    | multi rev dirty =>
      simp [dispatch, liftCall, bounds, queues, h, liftLegacyQueue, pure, Except.pure,
        SessionTransaction.Watch.Server.dispatch, reply, liftResponse, agree]
    | idle =>
      cases hw : old.watches client with
      | dirty =>
        let db := (old.session.connections client).db
        have listDirty (args : List Key) : args.foldl
            (fun r k => r.add ⟨db, k⟩) SessionTransaction.Watch.Registration.dirty = .dirty := by
          induction args with
          | nil => rfl
          | cons head tail ih => exact ih
        have oldSame : old.setWatch client .dirty = old := by
          cases old
          simp only [SessionTransaction.Watch.Server.setWatch, SessionTransaction.Watch.Server.mk.injEq,
            true_and]
          funext id
          by_cases same : id = client <;> simp_all
        have answer : old.dispatch client (.watch key more) = (.transaction .ok, old) := by
          simp only [SessionTransaction.Watch.Server.dispatch, h, hw, listDirty (key :: more), db,
            oldSame]
        rw [answer]
        exact ⟨⟨some (.dispatch .ok), [], [], s⟩,
          by simp [dispatch, liftCall, bounds, queues, h, hw, flags, liftLegacyQueue,
          pure, Except.pure], rfl, agree⟩
      | listening keys =>
        let db := (old.session.connections client).db
        obtain ⟨store, existsDb⟩ := Option.isSome_iff_exists.mp (configured h (by simp [hw]))
        let before := Data.ClockedStore.embedLifetime (Lifetime.Database.ofStore now store)
        have selected : (s.server.session.connections client).db = db := by
          rw [agree.1]
          rfl
        have found : s.server.database db = some before := by
          simp [agree.1, ClockedSession.Overlap.ofSession, ClockedSession.Server.database, db, before, existsDb,
            Data.ClockedStore.embedLifetime, Lifetime.Database.ofStore]
        have live (key : Key) : ClockedTransaction.Effects.expired before key .lookup = false := by
          have h := persistent_expired now old.session ⟨db, key⟩
          rw [← agree.1] at h
          simpa [expired, found] using h
        obtain ⟨fresh, watches⟩ := watch_list s.listeners (.listening keys) client db (key :: more)
          agree.2.2.1 (agree.2.2.2 client |>.trans hw)
        simp only [hw] at flags
        let call : Invocation Action := ⟨occurrence, client, .watch key more,
          (position occurrence).1, (position occurrence).2⟩
        change ∃ result, dispatch limits s call = .ok result ∧ _
        have idle : s.queues client = .idle := by simpa [h, liftLegacyQueue] using queues
        have shape := watch_register limits s call key more rfl bounds idle flags db selected before found
        rw [shape]
        simp only [SessionTransaction.Watch.Server.dispatch, h]
        refine ⟨_, rfl, rfl, agree.1, agree.2.1, ?_, fun other => ?_⟩
        · simpa only [live] using fresh
        · change registration ((key :: more).foldl
            (fun w k => w.add ⟨client, ⟨db, k⟩, ClockedTransaction.Effects.expired before k .lookup⟩)
            s.listeners) other = _
          simp only [live, watches, SessionTransaction.Watch.Server.setWatch]
          by_cases same : other = client <;> simp [same, agree.2.2.2, hw, db]

end Silmaril.Proofs.Servers.Redis.ClockedTransaction.Watch.Legacy
