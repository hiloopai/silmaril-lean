module

public import Silmaril.Servers.Redis.ClockedTransaction.Watch.Wire.Defs
import Silmaril.Servers.Redis.ClockedTransaction.Watch.Thms
import Silmaril.Servers.Redis.Trace.Thms
import Silmaril.Proofs.Servers.Redis.ClockedTransaction.Watch.Wire.Replay

public section

namespace Silmaril.Proofs.Servers.Redis.ClockedTransaction.Watch.Wire

open Silmaril.Servers.Redis hiding Observation Reply
open Silmaril.Servers.Redis.ClockedTransaction.Watch hiding Input
open Silmaril.Servers.Redis.ClockedTransaction.Watch.Wire hiding Exclusion
open Silmaril.Servers.Redis.Data (Limits)
open Silmaril.Servers.Redis.ClockedSession.Wire (Schedule call? shape)
open Transaction.Dispatch (stepWith)

private theorem finish_origins (limits : Limits) (s : State) (client : Nat)
    (plan : Transaction.Dispatch.Response (Invocation Queued) Rejection) (result : Result)
    (h : finish limits s client plan = .ok result) :
    result.after.queues = s.queues ∧
    ∀ slot ∈ result.slots, ∃ fifo, plan = .exec fifo ∧ slot.origin ∈ fifo := by
  cases plan with
  | immediate origin =>
    cases one : runSlot limits s origin with
    | error reason => simp [finish, one, Bind.bind, Except.bind] at h
    | ok pair =>
      obtain ⟨slot, next⟩ := pair
      simp [finish, one, Bind.bind, Except.bind, pure, Except.pure] at h
      subst result
      exact ⟨(slot_frame limits s origin one).2.2.1, by simp⟩
  | exec fifo =>
    cases batch : runBatch limits client s fifo with
    | error reason => simp [finish, batch, Bind.bind, Except.bind] at h
    | ok pair =>
      obtain ⟨slots, next⟩ := pair
      simp [finish, batch, Bind.bind, Except.bind, pure, Except.pure] at h
      subst result
      have frame := batch_frame limits client s fifo batch
      refine ⟨frame.2.1, fun slot member => ⟨fifo, rfl, ?_⟩⟩
      rw [← frame.1]
      exact List.mem_map.mpr ⟨slot, member, rfl⟩
  | ok | queued | error =>
    cases h
    exact ⟨rfl, by simp⟩

private theorem plan_origins (request : Request) (queue : Queue) :
    let plan := stepWith (fun _ origin => (origin, ())) (fun _ fifo => (fifo, ()))
      Rejection.aborts () queue request
    (∀ origin ∈ queueOrigins plan.2.1, origin ∈ queueOrigins queue ∨ request = .command origin) ∧
    (∀ fifo, plan.1 = .exec fifo → ∀ origin ∈ fifo, origin ∈ queueOrigins queue) := by
  cases request with
  | multi | discard => cases queue <;> simp [stepWith, queueOrigins]
  | command origin =>
    cases queue with
    | idle => simp [stepWith, queueOrigins]
    | multi _ dirty =>
      cases dirty with
      | false =>
        simp [stepWith, queueOrigins]
        exact fun _ mem => .inl mem
      | true =>
        simp [stepWith, queueOrigins]
        exact fun _ mem => .inl mem
  | exec =>
    cases queue with
    | idle => simp [stepWith, queueOrigins]
    | multi _ dirty => cases dirty <;> simp [stepWith, queueOrigins]
  | rejected reason =>
    cases aborts : reason.aborts <;> cases queue <;>
      simp [stepWith, aborts, queueOrigins, Transaction.Dispatch.Queue.markDirty]

private theorem entries_origins (limits : Limits) (s : State) (client : Nat)
    (request : Request) (result : Result)
    (h : dispatchEntries limits s client request = .ok result) :
    (∀ owner origin, origin ∈ queueOrigins (result.after.queues owner) →
      origin ∈ queueOrigins (s.queues owner) ∨ request = .command origin) ∧
    ∀ slot ∈ result.slots, slot.origin ∈ queueOrigins (s.queues client) := by
  let plan := stepWith (fun _ origin => (origin, ())) (fun _ fifo => (fifo, ())) Rejection.aborts
    () (s.queues client) request
  let start := if closesWatchScope (s.queues client) request then s.clear client else s
  have orig := plan_origins request (s.queues client)
  have same : start.queues = s.queues := by
    unfold start
    split <;> rfl
  have ordinary (ran : finish limits (start.setQueue client plan.2.1) client plan.1 = .ok result) :
      (∀ owner origin, origin ∈ queueOrigins (result.after.queues owner) →
        origin ∈ queueOrigins (s.queues owner) ∨ request = .command origin) ∧
      ∀ slot ∈ result.slots, slot.origin ∈ queueOrigins (s.queues client) := by
    obtain ⟨queues, slots⟩ := finish_origins _ _ _ _ _ ran
    refine ⟨fun owner origin member => ?_, fun slot member => ?_⟩
    · have shape : result.after.queues owner = if owner = client then plan.2.1 else s.queues owner := by
        simp [queues, State.setQueue, same]
      by_cases actor : owner = client
      · subst owner
        exact orig.1 origin (by simpa [shape] using member)
      · exact .inl (by simpa [shape, actor] using member)
    · obtain ⟨fifo, executed, mem⟩ := slots slot member
      exact orig.2 fifo executed slot.origin mem
  unfold dispatchEntries at h
  dsimp only at h
  split at h
  · split at h
    · cases h
      refine ⟨fun owner origin member => .inl ?_, by simp⟩
      change origin ∈ queueOrigins ((start.setQueue client .idle).queues owner) at member
      by_cases isActor : owner = client
      · simp [State.setQueue, isActor, queueOrigins] at member
      · simpa [State.setQueue, same, isActor] using member
    · exact ordinary h
  · split at h
    · cases h
      exact ⟨fun _ _ member => .inl member, by simp⟩
    · exact ordinary h
  · exact ordinary h

private theorem call_origins (limits : Limits) (s : State) (call : Invocation Action) (result : Result)
    (h : dispatch limits s call = .ok result) :
    (∀ client origin, origin ∈ queueOrigins (result.after.queues client) →
      origin ∈ queueOrigins (s.queues client) ∨ queuedOrigin call = some origin) ∧
    ∀ slot ∈ result.slots, slot.origin ∈ queueOrigins (s.queues call.client) := by
  have useEntries (request : Request)
      (ran : dispatchEntries limits s call.client request = .ok result)
      (forms : ∀ origin, request = .command origin → queuedOrigin call = some origin) :
      (∀ client origin, origin ∈ queueOrigins (result.after.queues client) →
        origin ∈ queueOrigins (s.queues client) ∨ queuedOrigin call = some origin) ∧
      ∀ slot ∈ result.slots, slot.origin ∈ queueOrigins (s.queues call.client) := by
    obtain ⟨keep, slots⟩ := entries_origins limits s call.client request result ran
    exact ⟨fun client origin member => (keep client origin member).imp_right (forms origin), slots⟩
  cases action : call.command with
  | unwatch =>
    apply useEntries _ (by simpa only [dispatch, action] using h)
    intro origin command
    simpa only [queuedOrigin, action, Option.some.injEq, Transaction.Dispatch.Request.command.injEq] using command
  | wrongArity =>
    apply useEntries _ (by simpa only [dispatch, action] using h)
    intro origin impossible
    contradiction
  | watch key more =>
    by_cases bounds : ClockedArgv.Fits limits (ListArgv.ascii "WATCH" :: key :: more)
    · cases queue : s.queues call.client with
      | idle =>
        cases dirty : s.listeners.dirty call.client
        · cases cfg : s.server.database (s.server.session.connections call.client).db <;>
            simp [dispatch, action, bounds, queue, dirty, cfg, pure, Except.pure] at h
          subst result
          exact ⟨fun _ _ member => .inl member, by simp⟩
        · simp [dispatch, action, bounds, queue, dirty, pure, Except.pure] at h
          subst result
          exact ⟨fun _ _ member => .inl member, by simp⟩
      | multi rev dirty =>
        rw [watch_inside limits s call key more action bounds rev dirty queue] at h
        cases h
        exact ⟨fun _ _ member => .inl member, by simp⟩
    · simp [dispatch, action, bounds, Bind.bind, Except.bind] at h
  | transaction request =>
    have entered (ran : dispatchEntries limits s call.client
        (liftRequest (call.map fun _ => request)) = .ok result) :
        (∀ client origin, origin ∈ queueOrigins (result.after.queues client) →
          origin ∈ queueOrigins (s.queues client) ∨ queuedOrigin call = some origin) ∧
        ∀ slot ∈ result.slots, slot.origin ∈ queueOrigins (s.queues call.client) :=
      useEntries _ ran (by intro origin eq; simp [queuedOrigin, action, eq])
    cases request with
    | command handler =>
      cases yes : supported handler
      · simp [dispatch, action, yes, Bind.bind, Except.bind] at h
      · exact entered (by simpa [dispatch, action, yes] using h)
    | multi | exec | discard | rejected =>
      exact entered (by simpa only [dispatch, action] using h)

private theorem step_origins (limits : Limits) (s : State) (prior : List Input)
    (known : PendingFrom prior s) (event : Input) (result : Result)
    (h : TypedStep limits s (toTyped event) result) :
    PendingFrom (prior ++ [event]) result.after ∧
    ∀ slot ∈ result.slots, ∃ source ∈ prior, Input.supplies source slot.origin := by
  have still : PendingFrom (prior ++ [event]) s := by
    intro client origin member
    obtain ⟨source, earlier, supplies⟩ := known client origin member
    exact ⟨source, List.mem_append_left _ earlier, supplies⟩
  cases event with
  | call call =>
    cases h with
    | call ran =>
      obtain ⟨pending, slots⟩ := call_origins _ _ _ _ ran
      refine ⟨fun client origin member => ?_, fun slot member => ?_⟩
      · rcases pending client origin member with previous | fresh
        · exact still client origin previous
        · exact ⟨_, by simp, call, rfl, fresh⟩
      · exact known call.client slot.origin (slots slot member)
  | advance now =>
    cases h
    exact ⟨still, by simp⟩
  | sample db key =>
    cases h
    exact ⟨still, by simp⟩

private theorem earlier_source {limits : Limits} {s final : State} {events : List Input}
    {log : List Observation} (trace : Replay limits s events log final)
    (prior : List Input) (known : PendingFrom prior s)
    (before after : List Observation) (entry : Observation)
    (split : log = before ++ entry :: after) (slot : ExecutedSlot) (mem : slot ∈ entry.result.slots) :
    ∃ source ∈ prior ++ before.map Observation.event, Input.supplies source slot.origin := by
  induction trace generalizing prior before with
  | nil => cases before <;> simp at split
  | @cons s _ event result events tail step _ ih =>
    obtain ⟨pending, emitted⟩ := step_origins _ _ prior known event result step
    cases before with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at split
      obtain ⟨rfl, _⟩ := split
      simpa using emitted slot mem
    | cons first rest =>
      simp only [List.cons_append, List.cons.injEq] at split
      obtain ⟨rfl, eq⟩ := split
      simpa [List.append_assoc] using ih (prior ++ [event]) pending rest eq

theorem replay_slot_source {limits : Limits} {s : ClockedSession.Server} {final : State}
    {events : List Input} {before after : List Observation} {entry : Observation}
    (trace : Replay limits (.start s) events (before ++ entry :: after) final)
    (slot : ExecutedSlot) (mem : slot ∈ entry.result.slots) :
    ∃ source ∈ before, Input.supplies source.event slot.origin := by
  obtain ⟨event, found, supplies⟩ := earlier_source trace [] (by intro _ _ h; cases h)
    before after entry rfl slot mem
  obtain ⟨source, earlier, rfl⟩ := List.mem_map.mp (by simpa using found)
  exact ⟨source, earlier, supplies⟩

theorem replay_slot_frame {limits : Limits} {s : ClockedSession.Server} {final : State}
    {events : List Input} {before after : List Observation} {entry : Observation}
    (trace : Replay limits (.start s) events (before ++ entry :: after) final)
    (slot : ExecutedSlot) (mem : slot ∈ entry.result.slots) :
    ∃ call, originFrame? before slot.origin = some call ∧
      (∃ earlier ∈ before, earlier.event = .call call) ∧
      queuedOrigin (call.map Frame.action) = some slot.origin := by
  have found : (originFrame? before slot.origin).isSome := by
    unfold originFrame?
    rw [List.findSome?_isSome_iff]
    obtain ⟨earlier, member, call, event, origin⟩ := replay_slot_source trace slot mem
    exact ⟨earlier, member, by simp [event, origin]⟩
  obtain ⟨call, located⟩ := Option.isSome_iff_exists.mp found
  have found := List.exists_of_findSome?_eq_some located
  obtain ⟨earlier, member, hit⟩ := found
  cases event : earlier.event with
  | advance _ | sample _ _ => simp [event] at hit
  | call candidate =>
    by_cases matched : queuedOrigin (candidate.map Frame.action) = some slot.origin
    · simp [event, matched] at hit
      subst candidate
      exact ⟨call, located, ⟨earlier, member, event⟩, matched⟩
    · simp [event, matched] at hit

theorem framed_raw {limits : Limits} {clients : List ClientLog} {history : History Frame}
    (framing : Framed limits clients history) (call : Invocation Frame) (member : call ∈ history) :
    ∃ log ∈ clients, ∃ slot ∈ log.slots, call.id = slot.id ∧ call.client = log.client ∧
      call.invoked = slot.invoked ∧ call.returned = slot.returned ∧
      (∃ before after, log.bytes = before ++ call.command.raw ++ after) ∧
      Silmaril.Servers.Redis.Wire.FrameAt limits.maxBulkLen call.command.raw call.command.argv ∧
      Parses limits call.command.argv call.command.action := by
  obtain ⟨distinct, histories, paired, rfl⟩ := framing
  clear distinct
  have clientFrame (owner : Nat) (raw : Bytes) (slots : List WireHistory.Slot) (calls : History Frame)
      (decodes : Decodes limits owner raw slots calls) (mem : call ∈ calls) :
      ∃ slot ∈ slots, call.id = slot.id ∧ call.client = owner ∧
        call.invoked = slot.invoked ∧ call.returned = slot.returned ∧
        (∃ before after, raw = before ++ call.command.raw ++ after) ∧
        Silmaril.Servers.Redis.Wire.FrameAt limits.maxBulkLen call.command.raw call.command.argv ∧
        Parses limits call.command.argv call.command.action := by
    induction decodes with
    | nil => cases mem
    | @cons frame argv request rest slot slots calls framed parsed _ ih =>
      rcases List.mem_cons.mp mem with head | tail
      · subst call
        obtain ⟨raw, args, grammar⟩ := parsed
        exact ⟨slot, by simp, rfl, rfl, rfl, rfl, ⟨[], rest, by simp [raw]⟩,
          by simpa [raw, args] using framed, by simpa [args] using grammar⟩
      · obtain ⟨source, member, id, client, start, stop, ⟨leading, trailing, split⟩, grammar, admitted⟩ := ih tail
        exact ⟨source, List.mem_cons_of_mem _ member, id, client, start, stop,
          ⟨frame ++ leading, trailing, by simp [split, List.append_assoc]⟩, grammar, admitted⟩
  induction paired with
  | nil => cases member
  | @cons log calls clients histories localFraming _ ih =>
    rcases List.mem_append.mp member with head | tail
    · exact ⟨log, by simp, clientFrame log.client log.bytes log.slots calls localFraming.2 head⟩
    · obtain ⟨source, includes, witness⟩ := ih tail
      exact ⟨source, List.mem_cons_of_mem _ includes, witness⟩

theorem wire_slot_frame {limits : Limits} {s : ClockedSession.Server} {clients : List ClientLog}
    {schedule : Schedule} {final : State} {before after : List Observation} {entry : Observation}
    (replay : WireReplay limits s clients schedule (before ++ entry :: after) final)
    (slot : ExecutedSlot) (mem : slot ∈ entry.result.slots) :
    ∃ call, originFrame? before slot.origin = some call ∧
      queuedOrigin (call.map Frame.action) = some slot.origin ∧
      ∃ log ∈ clients, ∃ slotInfo ∈ log.slots, call.id = slotInfo.id ∧ call.client = log.client ∧
        call.invoked = slotInfo.invoked ∧ call.returned = slotInfo.returned ∧
        (∃ leading trailing, log.bytes = leading ++ call.command.raw ++ trailing) ∧
        Silmaril.Servers.Redis.Wire.FrameAt limits.maxBulkLen call.command.raw call.command.argv ∧
        Parses limits call.command.argv call.command.action := by
  obtain ⟨history, framing, order, _⟩ := wireReplay_order replay
  obtain ⟨_, _, _, _, _, _, _, trace⟩ := replay
  obtain ⟨call, found, ⟨earlier, prior, source⟩, origin⟩ := replay_slot_frame trace slot mem
  have chosen : call ∈ (before ++ entry :: after).filterMap (call? ∘ Observation.event) :=
    List.mem_filterMap.mpr ⟨earlier, List.mem_append_left _ prior, by simp [source, call?]⟩
  exact ⟨call, found, origin, framed_raw framing call (order.2.1.mem_iff.mp chosen)⟩

end Silmaril.Proofs.Servers.Redis.ClockedTransaction.Watch.Wire
