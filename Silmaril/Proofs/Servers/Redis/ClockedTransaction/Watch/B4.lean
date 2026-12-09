module

public import Silmaril.Servers.Redis.ClockedTransaction.Watch.Overlap.Defs
import Silmaril.Servers.Redis.ClockedTransaction.Effects.Thms
import Silmaril.Proofs.Servers.Redis.ClockedTransaction.Watch.Control

public section

namespace Silmaril.Proofs.Servers.Redis.ClockedTransaction.Watch

open Silmaril.Servers.Redis hiding Reply
open Silmaril.Servers.Redis.ClockedTransaction.Watch
open Silmaril.Servers.Redis.Data (Limits)
open Transaction.Dispatch (stepWith)

private theorem clear_empty (client : Nat) : Listeners.empty.clear client = .empty := by
  simp [Listeners.clear, Listeners.empty]

private theorem deliver_empty (events : List ClockedTransaction.Effects.Effect) :
    Listeners.empty.deliverAll events = .empty := by
  induction events with
  | nil => rfl
  | cons event events ih =>
    have same : Listeners.empty.deliver event = .empty := by
      simp [Listeners.deliver, Listeners.invalidated, Listeners.forKey, Listeners.empty]
    change (Listeners.empty.deliver event).deliverAll events = _
    rw [same, ih]

private theorem slot_b4 (limits : Limits) (s : State) (origin : Invocation ClockedTransaction.Handler)
    (clean : s.listeners = .empty) {result : ClockedTransaction.Effects.Result}
    (allowed : ClockedTransaction.Effects.execute limits s.server origin = .ok result) :
    let step := ClockedTransaction.execute limits s.server origin.client origin.command
    let slot : ExecutedSlot := ⟨origin.map Queued.handler, .handler step.1, step.2, result.effects⟩
    runSlot limits s (origin.map Queued.handler) =
      .ok (slot, { s with server := step.2 }) ∧
    slot.erase = some ⟨origin, step.1, step.2⟩ := by
  have erases := ClockedTransaction.Effects.execute_erases limits s.server origin allowed
  have same : (origin.map Queued.handler).map (fun _ => origin.command) = origin := by cases origin; rfl
  have command : (origin.map Queued.handler).command = .handler origin.command := rfl
  simp only [runSlot, command, same, allowed]
  simp [erases, State.signal, clean, deliver_empty, ExecutedSlot.erase, command, same,
    Except.mapError, Bind.bind, Except.bind, pure, Except.pure]

private theorem batch_b4 (limits : Limits) (client : Nat) (s : State)
    (fifo : History ClockedTransaction.Handler) (clean : s.listeners = .empty)
    (allowed : BatchAdmitted limits client s.server fifo) :
    ∃ slots, let run := ClockedTransaction.runBatch limits client s.server fifo
      runBatch limits client s (fifo.map (·.map Queued.handler)) =
        .ok (slots, { s with server := run.2 }) ∧
      slots.map ExecutedSlot.erase = run.1.map some ∧
      slots.map ExecutedSlot.reply = (run.1.map ClockedTransaction.ExecutedSlot.reply).map .handler := by
  induction fifo generalizing s with
  | nil => exact ⟨[], rfl, rfl, rfl⟩
  | cons origin rest ih =>
    obtain ⟨owner, ⟨annotated, admission⟩, tail⟩ := allowed
    subst client
    let step := ClockedTransaction.execute limits s.server origin.client origin.command
    let slot : ExecutedSlot :=
      ⟨origin.map Queued.handler, .handler step.1, step.2, annotated.effects⟩
    have same := slot_b4 limits s origin clean admission
    obtain ⟨slots, hbatch, herase, hreply⟩ := ih { s with server := step.2 } clean tail
    refine ⟨slot :: slots, ?_, ?_, ?_⟩
    · have owner' : (origin.map Queued.handler).client = origin.client := rfl
      simp only [List.map_cons, runBatch, owner', bne_self_eq_false, Bool.false_eq_true,
        ite_false]
      rw [same.1]
      simp only [Bind.bind, Except.bind, ClockedTransaction.runBatch]
      rw [hbatch]
      rfl
    · change slot.erase :: slots.map ExecutedSlot.erase = _
      rw [show slot.erase = _ from same.2]
      simp [ClockedTransaction.runBatch, step, herase]
    · simp [ClockedTransaction.runBatch, step, hreply, slot]

private theorem queue_eq (s : ClockedTransaction.State) (client : Nat)
    (q : ClockedTransaction.Queue) :
    (State.ofB4 s).setQueue client (liftQueue q) =
      State.ofB4 { s with queues := fun id => if id = client then q else s.queues id } := by
  simp only [State.setQueue, State.ofB4, State.mk.injEq, true_and, and_true]
  funext id
  split <;> rfl

private theorem clear_b4 (s : ClockedTransaction.State) (client : Nat) :
    (State.ofB4 s).clear client = State.ofB4 s := by
  simp [State.clear, State.ofB4, clear_empty]

theorem dispatch_b4 (limits : Limits) (s : ClockedTransaction.State)
    (call : Invocation ClockedTransaction.Action) (allowed : B4Admitted limits s call) :
    ∃ result, dispatch limits (State.ofB4 s) (call.map .transaction) = .ok result ∧
      let expected := ClockedTransaction.dispatch limits s call
      result.reply = some (liftB4Reply expected.1) ∧
      result.slots.map ExecutedSlot.erase = expected.2.1.map some ∧
      result.after = State.ofB4 expected.2.2 := by
  let expected := ClockedTransaction.dispatch limits s call
  have ordinary (effects : List ClockedTransaction.Effects.Effect)
      (h : dispatch limits (State.ofB4 s) (call.map .transaction) =
        .ok ⟨some (liftB4Reply expected.1), [], effects, State.ofB4 expected.2.2⟩)
      (empty : expected.2.1 = []) :
      ∃ result, dispatch limits (State.ofB4 s) (call.map .transaction) = .ok result ∧
        result.reply = some (liftB4Reply expected.1) ∧
        result.slots.map ExecutedSlot.erase = expected.2.1.map some ∧
        result.after = State.ofB4 expected.2.2 :=
    ⟨_, h, rfl, by rw [empty]; rfl, rfl⟩
  cases action : call.command with
  | multi | discard =>
    cases queue : s.queues call.client <;>
      refine ordinary [] ?_ ?_ <;> simp [expected, dispatch, dispatchEntries, action, queue, State.ofB4, Invocation.map,
        liftQueue, liftRequest, ClockedTransaction.toRequest, closesWatchScope,
        stepWith, finish, pure, Except.pure, ClockedTransaction.dispatch,
        ClockedTransaction.dispatchUsing, liftB4Reply, liftB4Error, clear_empty, State.clear,
        State.setQueue]
    all_goals
      funext id
      split <;> rfl
  | rejected reason =>
    have aborts : (Rejection.transaction reason).aborts = reason.aborts := rfl
    cases queue : s.queues call.client <;> cases ab : reason.aborts <;>
      refine ordinary [] ?_ ?_ <;> simp [expected, dispatch, dispatchEntries, action, queue, State.ofB4, Invocation.map,
        liftQueue, liftRequest, ClockedTransaction.toRequest, closesWatchScope, ab, aborts,
        stepWith, finish, pure, Except.pure, ClockedTransaction.dispatch,
        ClockedTransaction.dispatchUsing, liftB4Reply, liftB4Error, clear_empty, State.clear,
        State.setQueue, Transaction.Dispatch.Queue.markDirty]
    all_goals
      funext id
      split <;> rfl
  | command handler =>
    have admits := allowed.1
    rw [action] at admits
    obtain ⟨profile, admitIdle⟩ := admits
    cases queue : s.queues call.client with
    | idle =>
      obtain ⟨eff, heff⟩ := admitIdle queue
      have start : (State.ofB4 s).setQueue call.client .idle = State.ofB4 s := by
        rw [← show liftQueue .idle = .idle from rfl, queue_eq]
        congr 1
        cases s
        simp only [ClockedTransaction.State.mk.injEq, true_and]
        funext id
        by_cases eq : id = call.client <;> simp_all
      have step := slot_b4 limits (State.ofB4 s) (call.map fun _ => handler) rfl heff
      have same : (call.map (fun _ => handler)).map Queued.handler =
          call.map (fun _ => Queued.handler handler) := by cases call; rfl
      dsimp only at step
      rw [same] at step
      have watched :
          dispatch limits (State.ofB4 s) (call.map .transaction) =
            finish limits (State.ofB4 s) call.client
              (.immediate (call.map fun _ => Queued.handler handler)) := by
        simp only [dispatch, Invocation.map, action, profile, Bool.not_true, Bool.false_eq_true,
          ite_false, liftRequest, ClockedTransaction.toRequest]
        have idle : (State.ofB4 s).queues call.client = .idle := by simp [State.ofB4, queue, liftQueue]
        simp only [dispatchEntries, idle, closesWatchScope, Bool.false_eq_true, ite_false, stepWith]
        exact congrArg (fun x => finish limits x call.client _) start
      refine ordinary eff.effects ?_ ?_
      · rw [watched]
        simp only [finish, step.1, Bind.bind, Except.bind, pure, Except.pure]
        simp [expected, ClockedTransaction.dispatch, ClockedTransaction.dispatchUsing,
          ClockedTransaction.toRequest, action, queue, stepWith, liftB4Reply, Invocation.map]
        simp only [State.ofB4, State.mk.injEq, true_and, and_true]
        funext id
        by_cases same : id = call.client
        · subst id
          simp [queue, liftQueue]
        · simp [same]
      · simp [expected, ClockedTransaction.dispatch, ClockedTransaction.dispatchUsing,
          ClockedTransaction.toRequest, action, queue, stepWith]
    | multi fifo dirty =>
      cases dirty <;>
        refine ordinary [] ?_ ?_ <;> simp [expected, dispatch, dispatchEntries, action, queue, State.ofB4,
          Invocation.map, profile, liftQueue, liftRequest, ClockedTransaction.toRequest,
          closesWatchScope, stepWith, finish, pure, Except.pure,
          ClockedTransaction.dispatch, ClockedTransaction.dispatchUsing, liftB4Reply,
          Listeners.empty, State.setQueue]
      all_goals
        funext id
        split <;> rfl
  | exec =>
    cases queue : s.queues call.client with
    | idle =>
      refine ordinary [] ?_ ?_ <;> simp [expected, dispatch, dispatchEntries, action, queue, State.ofB4, Invocation.map,
        liftQueue, liftRequest, ClockedTransaction.toRequest, closesWatchScope,
        stepWith, finish, pure, Except.pure, ClockedTransaction.dispatch,
        ClockedTransaction.dispatchUsing, liftB4Reply, liftB4Error, State.setQueue]
      funext id
      split <;> rfl
    | multi rev dirty =>
      cases dirty with
      | true =>
        refine ordinary [] ?_ ?_ <;> simp [expected, dispatch, dispatchEntries, action, queue, State.ofB4, Invocation.map,
          liftQueue, liftRequest, ClockedTransaction.toRequest, closesWatchScope,
          stepWith, finish, pure, Except.pure, ClockedTransaction.dispatch,
          ClockedTransaction.dispatchUsing, liftB4Reply, liftB4Error, clear_empty, State.clear,
          State.setQueue]
        funext id
        split <;> rfl
      | false =>
        have fifo := allowed.2 rev.reverse (by simp [ClockedTransaction.execFIFO, action, queue])
        let start := (State.ofB4 s).setQueue call.client .idle
        obtain ⟨slots, batch, erased, replies⟩ := batch_b4 limits call.client start rev.reverse rfl fifo
        have before : dispatch limits (State.ofB4 s) (call.map .transaction) =
            dispatchEntries limits (State.ofB4 s) call.client .exec := by
          simp [dispatch, Invocation.map, action, liftRequest, ClockedTransaction.toRequest]
        rw [before, exec_body limits _ _ (rev.map (·.map Queued.handler))
          (by simp [State.ofB4, liftQueue, queue]) rfl rfl,
          clear_b4, ← List.map_reverse]
        rw [show runBatch limits call.client ((State.ofB4 s).setQueue call.client .idle)
          (rev.reverse.map (·.map Queued.handler)) = _ from batch]
        refine ⟨_, rfl, ?_⟩
        simp [ClockedTransaction.dispatch, ClockedTransaction.dispatchUsing, ClockedTransaction.toRequest,
          action, queue, stepWith, liftB4Reply, erased, replies, start,
          State.ofB4, State.setQueue, State.mk.injEq]
        funext id
        split <;> rfl

theorem advance_b4 (limits : Limits) (s : ClockedTransaction.State) (now : Lifetime.Millis)
    (forward : s.server.now.val ≤ now.val) :
    let next := { s with server := { s.server with now } }
    ClockedTransaction.runStep limits s (.advance now) = some (none, [], next) ∧
    runStep limits (State.ofB4 s) (.advance now) = .ok ⟨none, [], [], State.ofB4 next⟩ := by
  simp [ClockedTransaction.runStep, runStep, State.ofB4, forward]

theorem sample_b4 (limits : Limits) (s : ClockedTransaction.State) (db : Nat) (key : Key)
    (before : Data.ClockedStore.Database) (configured : s.server.database db = some before) :
    ∃ events, let next := { s with server := s.server.sample db key }
      ClockedTransaction.runStep limits s (.sample db key) = some (none, [], next) ∧
      runStep limits (State.ofB4 s) (.sample db key) =
        .ok ⟨none, [], events, State.ofB4 next⟩ := by
  refine ⟨if ClockedTransaction.Effects.expired before key .active then [⟨⟨db, key⟩, .activeExpiry⟩] else [],
    rfl, ?_⟩
  simp [runStep, State.ofB4, ClockedTransaction.Effects.sample, configured, State.signal,
    deliver_empty, Except.mapError, Bind.bind, Except.bind, pure, Except.pure]

end Silmaril.Proofs.Servers.Redis.ClockedTransaction.Watch
