module

public import Silmaril.Servers.Redis.ClockedTransaction.Watch.Wire.Defs
import Silmaril.Servers.Redis.ClockedTransaction.Wire.Thms
import Silmaril.Servers.Redis.WireHistory.Thms
import Silmaril.Servers.Redis.Trace.Thms

public section

namespace Silmaril.Proofs.Servers.Redis.ClockedTransaction.Watch.Wire

open Silmaril.Servers.Redis hiding Observation Reply run
open Silmaril.Servers.Redis.ClockedTransaction.Watch hiding Input
open Silmaril.Servers.Redis.ClockedTransaction.Watch.Wire hiding Exclusion
open Silmaril.Servers.Redis.ClockedSession (Server)
open Silmaril.Servers.Redis.ClockedSession.Wire (Schedule call? shape)
open Silmaril.Servers.Redis.Data (Limits)

theorem decode_iff (limits : Limits) (argv : List Bytes) (action : Action) :
    decode limits argv = .ok action ↔ Parses limits argv action := by
  cases control : control? limits argv with
  | some decoded => simp [decode, Parses, control]
  | none =>
    cases base : ClockedTransaction.Wire.decode limits argv with
    | error reason =>
      simp [decode, Parses, control, ← ClockedTransaction.Wire.decode_iff, base,
        Except.mapError, Bind.bind, Except.bind]
    | ok request =>
      cases profile : supportedB4 request <;>
        simp [decode, Parses, control, ← ClockedTransaction.Wire.decode_iff, base,
          profile, Except.mapError, Bind.bind, Except.bind, pure, Except.pure]
      exact eq_comm

theorem annotate_iff (limits : Limits) (argv : List Bytes) (wire rest : Bytes) (frame : Frame) :
    annotate limits argv (wire ++ rest) rest = .ok frame ↔ ParsesFrame limits wire argv frame := by
  cases h : decode limits argv with
  | error reason =>
    simp [annotate, h, ParsesFrame, ← decode_iff, Except.map]
  | ok action =>
    cases frame
    simp [annotate, h, ParsesFrame, ← decode_iff, Except.map, Frame.mk.injEq, eq_comm]

theorem decodeHistory_iff (limits : Limits) (clients : List ClientLog) (history : History Frame) :
    decodeHistory limits clients = some history ↔ Framed limits clients history :=
  ClockedTransaction.Wire.decodeHistoryWith_iff
    (WireHistory.decodeLogUsingAt_iff (annotate_iff limits)) clients history

theorem typedStep_iff (limits : Limits) (s : State) (event : ClockedTransaction.Watch.Input) (result : Result) :
    ClockedTransaction.Watch.runStep limits s event = .ok result ↔ TypedStep limits s event result := by
  constructor
  · intro h
    cases event with
    | call _ => exact .call h
    | advance now =>
      by_cases forward : s.server.now.val ≤ now.val
      · simp [ClockedTransaction.Watch.runStep, forward] at h
        subst result
        exact .advance forward
      · simp [ClockedTransaction.Watch.runStep, forward] at h
    | sample db key =>
      cases hs : ClockedTransaction.Effects.sample s.server db key with
      | error reason => simp [ClockedTransaction.Watch.runStep, hs, Except.mapError, Bind.bind, Except.bind] at h
      | ok pair =>
        obtain ⟨effects, next⟩ := pair
        simp [ClockedTransaction.Watch.runStep, hs, Except.mapError, Bind.bind, Except.bind, pure, Except.pure] at h
        subst result
        exact .sample hs
  · intro step
    cases step with
    | call h => exact h
    | advance forward => simp [ClockedTransaction.Watch.runStep, forward]
    | sample h => simp [ClockedTransaction.Watch.runStep, h, Except.mapError, Bind.bind, Except.bind, pure, Except.pure]

theorem run_iff (limits : Limits) (s : State) (index : Nat) (events : List Input)
    (log : List Observation) (final : State) :
    run limits s index events = .ok (log, final) ↔ Replay limits s events log final := by
  constructor
  · induction events generalizing s index log final with
    | nil =>
      intro h
      cases h
      exact .nil
    | cons event events ih =>
      intro h
      cases one : ClockedTransaction.Watch.runStep limits s (toTyped event) with
      | error e => simp [run, one, Except.mapError, Bind.bind, Except.bind] at h
      | ok result =>
        cases tail : run limits result.after (index + 1) events with
        | error e => simp [run, one, tail, Except.mapError, Bind.bind, Except.bind] at h
        | ok outcome =>
          obtain ⟨observations, next⟩ := outcome
          simp [run, one, tail, Except.mapError, Bind.bind, Except.bind, pure, Except.pure] at h
          obtain ⟨rfl, rfl⟩ := h
          exact .cons ((typedStep_iff ..).mp one) (ih _ _ _ _ tail)
  · intro replay
    induction replay generalizing index with
    | nil => rfl
    | cons first _ ih =>
      rw [← typedStep_iff] at first
      simp [run, first, ih, Except.mapError, Bind.bind, Except.bind, pure, Except.pure]

theorem replay_events {limits : Limits} {s final : State} {events : List Input}
    {log : List Observation} (h : Replay limits s events log final) :
    log.map Observation.event = events := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons, ih]

theorem replay_typed_iff (limits : Limits) (s final : State) (events : List Input) (log : List Observation) :
    Replay limits s events log final ↔ log.map Observation.event = events ∧
      TypedReplay limits s (events.map toTyped) (log.map Observation.result) final := by
  constructor
  · intro replay
    refine ⟨replay_events replay, ?_⟩
    induction replay with
    | nil => exact .nil
    | cons first _ ih => exact .cons first ih
  · rintro ⟨rfl, typed⟩
    induction log generalizing s with
    | nil =>
      cases typed
      exact .nil
    | cons head tail ih =>
      cases head
      cases typed with
      | cons first rest => exact .cons first (ih _ rest)

theorem runWire_iff (limits : Limits) (s : Server) (clients : List ClientLog)
    (schedule : Schedule) (log : List Observation) (final : State) :
    runWire limits s clients schedule = .ok (log, final) ↔
      WireReplay limits s clients schedule log final := by
  have phases :
      runWire limits s clients schedule = .ok (log, final) ↔
        ∃ history order events,
          decodeHistory limits clients = some history ∧
          Trace.scSchedule? history (schedule.filterMap call?) = some order ∧
          ClockedTransaction.Wire.tape schedule order = some events ∧
          run limits (.start s) 0 events = .ok (log, final) := by
    cases decoded : decodeHistory limits clients with
    | none => simp [runWire, decoded]
    | some history =>
      cases chosen : Trace.scSchedule? history (schedule.filterMap call?) with
      | none => simp [runWire, decoded, chosen]
      | some order =>
        cases packed : ClockedTransaction.Wire.tape schedule order <;>
          simp [runWire, decoded, chosen, packed]
  simp only [phases, decodeHistory_iff, ClockedTransaction.Wire.tape_iff, run_iff, WireReplay, and_assoc]

theorem wireReplay_order {limits : Limits} {s : Server} {clients : List ClientLog}
    {schedule : Schedule} {log : List Observation} {final : State}
    (h : WireReplay limits s clients schedule log final) :
    ∃ history, Framed limits clients history ∧
      SCOrder history (log.filterMap (call? ∘ Observation.event)) ∧
      log.map (shape ∘ Observation.event) = schedule.map shape := by
  obtain ⟨history, order, events, framing, checked, calls, shapeEq, replay⟩ := h
  refine ⟨history, framing, ?_, ?_⟩
  · simpa only [← List.filterMap_map, replay_events replay, calls] using (Trace.scSchedule_sound checked).1
  · rwa [← List.map_map, replay_events replay]

theorem wireReplay_complete {limits : Limits} {s : Server} {clients : List ClientLog}
    {history : History Frame} {events : List Input} {log : List Observation} {final : State}
    (frames : Framed limits clients history) (order : SCOrder history (events.filterMap call?))
    (replay : Replay limits (.start s) events log final) :
    ∃ schedule, schedule.map shape = events.map shape ∧
      runWire limits s clients schedule = .ok (log, final) := by
  obtain ⟨choices, checked⟩ := Trace.scSchedule_complete order
  obtain ⟨schedule, indices, positions⟩ := ClockedTransaction.Wire.schedule_for events choices
    ((Trace.scSchedule_sound checked).2.trans order.2.1.length_eq.symm)
  exact ⟨schedule, positions, (runWire_iff ..).mpr
    ⟨history, _, events, frames, by rw [indices, checked], rfl, positions.symm, replay⟩⟩

end Silmaril.Proofs.Servers.Redis.ClockedTransaction.Watch.Wire
