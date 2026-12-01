module

public import Silmaril.Servers.Redis.ClockedTransaction.Wire.Defs
import Silmaril.Servers.Redis.ClockedTransaction.Thms
import Silmaril.Servers.Redis.ClockedSession.Wire.Thms
import Silmaril.Servers.Redis.WireHistory.Thms
import Silmaril.Servers.Redis.Trace.Thms

public section

namespace Silmaril.Proofs.Servers.Redis.ClockedTransaction.Wire

open Silmaril.Servers.Redis hiding Reply Observation run
open Silmaril.Servers.Redis.ClockedTransaction
open Silmaril.Servers.Redis.ClockedTransaction.Wire
open Silmaril.Servers.Redis.ClockedSession (Server)
open Silmaril.Servers.Redis.ClockedSession.Wire (Schedule call? shape)
open Silmaril.Servers.Redis.Data (Limits)

theorem decode_iff (limits : Limits) (argv : List Bytes) (action : Action) :
    decode limits argv = .ok action ↔ Parses limits argv action := by
  simp only [Parses, ← ClockedSession.Wire.decode_iff]
  cases base : ClockedSession.Wire.decode limits argv with
  | ok request => simp [decode, base, eq_comm]
  | error failure =>
    cases failure with
    | inr reason => simp [decode, base, eq_comm]
    | inl reason =>
      cases reason <;> cases argv <;> simp [decode, base]

theorem decodeClientWith_iff {Req : Type}
    {decode : Nat → Bytes → List WireHistory.Slot → Option (History Req)}
    {decodes : Nat → Bytes → List WireHistory.Slot → History Req → Prop}
    (agrees : ∀ client bytes slots calls, decode client bytes slots = some calls ↔ decodes client bytes slots calls)
    (log : ClientLog) (calls : History Req) :
    decodeClientWith decode log = some calls ↔
      log.slots.Pairwise (fun a b => a.invoked < b.invoked ∧ a.returned < b.returned) ∧
      decodes log.client log.bytes log.slots calls := by
  by_cases ordered : log.slots.Pairwise (fun a b => a.invoked < b.invoked ∧ a.returned < b.returned) <;>
    simp [decodeClientWith, ordered, agrees]

theorem decodeHistoryWith_iff {Req : Type}
    {decode : Nat → Bytes → List WireHistory.Slot → Option (History Req)}
    {decodes : Nat → Bytes → List WireHistory.Slot → History Req → Prop}
    (agrees : ∀ client bytes slots calls, decode client bytes slots = some calls ↔ decodes client bytes slots calls)
    (clients : List ClientLog) (history : History Req) :
    decodeHistoryWith decode clients = some history ↔ FramedWith decodes clients history := by
  have scanned (clients : List ClientLog) (logs : List (History Req)) :
      clients.mapM (decodeClientWith decode) = some logs ↔
        List.Forall₂ (fun log calls =>
          log.slots.Pairwise (fun a b => a.invoked < b.invoked ∧ a.returned < b.returned) ∧
          decodes log.client log.bytes log.slots calls) clients logs := by
    induction clients generalizing logs with
    | nil => cases logs <;> simp [pure]
    | cons log rest ih =>
      cases logs with
      | nil => simp [List.mapM_cons, bind, Option.bind_eq_some_iff, pure]
      | cons head tail =>
        simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure,
          Option.some.injEq, List.cons.injEq, List.forall₂_cons]
        constructor
        · rintro ⟨_, one, _, after, rfl, rfl⟩
          exact ⟨(decodeClientWith_iff agrees ..).mp one, (ih _).mp after⟩
        · rintro ⟨one, after⟩
          exact ⟨_, (decodeClientWith_iff agrees ..).mpr one, _, (ih _).mpr after, rfl, rfl⟩
  by_cases order : (clients.map WireHistory.ClientLog.client).Nodup
  · simp only [decodeHistoryWith, order, ite_true, FramedWith, true_and, Option.map_eq_some_iff, scanned]
    exact exists_congr fun _ => and_congr_right fun _ => eq_comm
  · simp [decodeHistoryWith, FramedWith, order]

theorem decodeClient_iff (limits : Limits) (log : ClientLog) (calls : History Action) :
    decodeClient limits log = some calls ↔
      log.slots.Pairwise (fun a b => a.invoked < b.invoked ∧ a.returned < b.returned) ∧
      Decodes limits log.client log.bytes log.slots calls :=
  decodeClientWith_iff (WireHistory.decodeLogWithAt_iff (decode_iff limits)) log calls

theorem decodeHistory_iff (limits : Limits) (clients : List ClientLog) (history : History Action) :
    decodeHistory limits clients = some history ↔ Framed limits clients history :=
  decodeHistoryWith_iff (WireHistory.decodeLogWithAt_iff (decode_iff limits)) clients history

theorem tape_iff {Req : Type} (schedule : Schedule) (order : History Req)
    (events : List (ClockedSession.Event (Invocation Req))) :
    tape schedule order = some events ↔
      events.filterMap call? = order ∧ events.map shape = schedule.map shape := by
  induction schedule generalizing order events with
  | nil => cases order <;> cases events <;> simp [tape]
  | cons position rest ih =>
    cases position <;> cases events with
    | nil => cases order <;> simp [tape, shape]
    | cons event tail =>
      cases event <;> cases order <;>
        simp [tape, List.filterMap_cons, call?, shape, Option.map_eq_some_iff, ih, and_assoc] <;> grind

theorem runWire_iff (limits : Limits) (s : Server) (clients : List ClientLog)
    (schedule : Schedule) (log : List Observation) (final : State) :
    runWire limits s clients schedule = some (log, final) ↔
      WireReplay limits s clients schedule log final := by
  simp only [runWire, bind, Option.bind_eq_some_iff, decodeHistory_iff, tape_iff, run_iff, WireReplay]
  constructor
  · rintro ⟨history, framed, order, choices, events, ⟨calls, positions⟩, replay⟩
    exact ⟨history, order, events, framed, choices, calls, positions, replay⟩
  · rintro ⟨history, order, events, framed, choices, calls, positions, replay⟩
    exact ⟨history, framed, order, choices, events, ⟨calls, positions⟩, replay⟩

theorem schedule_for {Req : Type} (events : List (ClockedSession.Event (Invocation Req))) (choices : List Nat)
    (count : choices.length = (events.filterMap call?).length) :
    ∃ schedule : Schedule, schedule.filterMap call? = choices ∧ schedule.map shape = events.map shape := by
  induction events generalizing choices with
  | nil =>
    have empty : choices = [] := List.length_eq_zero_iff.mp count
    subst choices
    exact ⟨[], rfl, rfl⟩
  | cons event rest ih =>
    cases event with
    | call call =>
      cases choices with
      | nil => simp [call?] at count
      | cons index tail =>
        obtain ⟨schedule, selected, same⟩ := ih tail (by simpa [List.filterMap_cons, call?] using count)
        exact ⟨.call index :: schedule, by simp [call?, selected], by simp [shape, same]⟩
    | advance now =>
      obtain ⟨schedule, selected, same⟩ := ih choices (by simpa [List.filterMap_cons, call?] using count)
      exact ⟨.advance now :: schedule, selected, by simp [shape, same]⟩
    | sample db key =>
      obtain ⟨schedule, selected, same⟩ := ih choices (by simpa [List.filterMap_cons, call?] using count)
      exact ⟨.sample db key :: schedule, selected, by simp [shape, same]⟩

theorem wireReplay_complete {limits : Limits} {s : Server} {clients : List ClientLog}
    {history : History Action} {events : List Input} {log : List Observation} {final : State}
    (frames : Framed limits clients history) (order : SCOrder history (events.filterMap call?))
    (replay : Replay limits (.start s) events log final) :
    ∃ schedule, schedule.map shape = events.map shape ∧
      runWire limits s clients schedule = some (log, final) := by
  obtain ⟨choices, chosen⟩ := Trace.scSchedule_complete order
  obtain ⟨schedule, indices, shapeEq⟩ :=
    schedule_for events choices ((Trace.scSchedule_sound chosen).2.trans order.2.1.length_eq.symm)
  exact ⟨schedule, shapeEq, (runWire_iff ..).mpr
    ⟨history, _, events, frames, by rw [indices, chosen], rfl, shapeEq.symm, replay⟩⟩

private theorem replay_events {limits : Limits} {s final : State} {events : List Input}
    {log : List Observation} (h : Replay limits s events log final) :
    log.map Observation.event = events := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons, ih]

theorem wireReplay_order {limits : Limits} {s : Server} {clients : List ClientLog}
    {schedule : Schedule} {log : List Observation} {final : State}
    (h : WireReplay limits s clients schedule log final) :
    ∃ history order, Framed limits clients history ∧ SCOrder history order ∧
      log.filterMap (call? ∘ Observation.event) = order ∧
      log.map (shape ∘ Observation.event) = schedule.map shape := by
  obtain ⟨history, order, events, framed, chosen, calls, positions, replay⟩ := h
  have eventsEq := replay_events replay
  refine ⟨history, order, framed, (Trace.scSchedule_sound chosen).1, ?_, ?_⟩
  · rwa [← List.filterMap_map, eventsEq]
  · rwa [← List.map_map, eventsEq]

end Silmaril.Proofs.Servers.Redis.ClockedTransaction.Wire
