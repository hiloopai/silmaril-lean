module

public import Silmaril.Servers.Redis.ClockedTransaction.Watch.Wire.Defs
import Silmaril.Proofs.Servers.Redis.ClockedTransaction.Watch.Wire.Replay
import Silmaril.Proofs.Servers.Redis.ClockedTransaction.Watch.Wire.Origins

public section

namespace Silmaril.Servers.Redis.ClockedTransaction.Watch.Wire

open Data (Limits)
open ClockedSession (Server)
open ClockedSession.Wire (Schedule call? shape)

theorem decode_iff (limits : Limits) (argv : List Bytes) (action : Action) :
    decode limits argv = .ok action ↔ Parses limits argv action :=
  @Silmaril.Proofs.Servers.Redis.ClockedTransaction.Watch.Wire.decode_iff limits argv action

/-- The retained raw bytes are the whole consumed frame, independent of the supplied suffix. -/
theorem annotate_iff (limits : Limits) (argv : List Bytes) (wire rest : Bytes) (frame : Frame) :
    annotate limits argv (wire ++ rest) rest = .ok frame ↔ ParsesFrame limits wire argv frame :=
  @Silmaril.Proofs.Servers.Redis.ClockedTransaction.Watch.Wire.annotate_iff limits argv wire rest frame

theorem decodeHistory_iff (limits : Limits) (clients : List ClientLog) (history : History Frame) :
    decodeHistory limits clients = some history ↔ Framed limits clients history :=
  @Silmaril.Proofs.Servers.Redis.ClockedTransaction.Watch.Wire.decodeHistory_iff limits clients history

theorem typedStep_iff (limits : Limits) (s : State) (event : ClockedTransaction.Watch.Input) (result : Result) :
    ClockedTransaction.Watch.runStep limits s event = .ok result ↔ TypedStep limits s event result :=
  @Silmaril.Proofs.Servers.Redis.ClockedTransaction.Watch.Wire.typedStep_iff limits s event result

theorem run_iff (limits : Limits) (s : State) (index : Nat) (events : List Input)
    (log : List Observation) (final : State) :
    run limits s index events = .ok (log, final) ↔ Replay limits s events log final :=
  @Silmaril.Proofs.Servers.Redis.ClockedTransaction.Watch.Wire.run_iff limits s index events log final

theorem replay_events {limits : Limits} {s final : State} {events : List Input}
    {log : List Observation} (h : Replay limits s events log final) :
    log.map Observation.event = events :=
  @Silmaril.Proofs.Servers.Redis.ClockedTransaction.Watch.Wire.replay_events limits s final events log h

/-- The framed tape projects to the typed replay with the same results and final state. -/
theorem replay_typed_iff (limits : Limits) (s final : State) (events : List Input) (log : List Observation) :
    Replay limits s events log final ↔ log.map Observation.event = events ∧
      TypedReplay limits s (events.map toTyped) (log.map Observation.result) final :=
  @Silmaril.Proofs.Servers.Redis.ClockedTransaction.Watch.Wire.replay_typed_iff limits s final events log

/-- Soundness and completeness at the exact supplied SC order and environment positions. -/
theorem runWire_iff (limits : Limits) (s : Server) (clients : List ClientLog)
    (schedule : Schedule) (log : List Observation) (final : State) :
    runWire limits s clients schedule = .ok (log, final) ↔
      WireReplay limits s clients schedule log final :=
  @Silmaril.Proofs.Servers.Redis.ClockedTransaction.Watch.Wire.runWire_iff limits s clients schedule log final

/-- An accepted replay uses all the original calls once in client program order. -/
theorem wireReplay_order {limits : Limits} {s : Server} {clients : List ClientLog}
    {schedule : Schedule} {log : List Observation} {final : State}
    (h : WireReplay limits s clients schedule log final) :
    ∃ history, Framed limits clients history ∧
      SCOrder history (log.filterMap (call? ∘ Observation.event)) ∧
      log.map (shape ∘ Observation.event) = schedule.map shape :=
  @Silmaril.Proofs.Servers.Redis.ClockedTransaction.Watch.Wire.wireReplay_order limits s clients schedule log final h

/-- Every admitted SC order and relational trace has a supplied index tape. -/
theorem wireReplay_complete {limits : Limits} {s : Server} {clients : List ClientLog}
    {history : History Frame} {events : List Input} {log : List Observation} {final : State}
    (frames : Framed limits clients history) (order : SCOrder history (events.filterMap call?))
    (replay : Replay limits (.start s) events log final) :
    ∃ schedule, schedule.map shape = events.map shape ∧
      runWire limits s clients schedule = .ok (log, final) :=
  @Silmaril.Proofs.Servers.Redis.ClockedTransaction.Watch.Wire.wireReplay_complete limits s clients history events log final frames order replay

/-- Locate a call in its original client byte log with the complete occurrence metadata. -/
theorem framed_raw {limits : Limits} {clients : List ClientLog} {history : History Frame}
    (framing : Framed limits clients history) (call : Invocation Frame) (member : call ∈ history) :
    ∃ log ∈ clients, ∃ slot ∈ log.slots, call.id = slot.id ∧ call.client = log.client ∧
      call.invoked = slot.invoked ∧ call.returned = slot.returned ∧
      (∃ before after, log.bytes = before ++ call.command.raw ++ after) ∧
      Silmaril.Servers.Redis.Wire.FrameAt limits.maxBulkLen call.command.raw call.command.argv ∧
      Parses limits call.command.argv call.command.action :=
  @Silmaril.Proofs.Servers.Redis.ClockedTransaction.Watch.Wire.framed_raw limits clients history framing call member

theorem replay_slot_source {limits : Limits} {s : ClockedSession.Server} {final : State}
    {events : List Input} {before after : List Observation} {entry : Observation}
    (trace : Replay limits (.start s) events (before ++ entry :: after) final)
    (slot : ExecutedSlot) (mem : slot ∈ entry.result.slots) :
    ∃ source ∈ before, Input.supplies source.event slot.origin :=
  @Silmaril.Proofs.Servers.Redis.ClockedTransaction.Watch.Wire.replay_slot_source limits s final events before after entry trace slot mem

/-- The frame lookup succeeds for every EXEC slot and points to a preceding outer frame. -/
theorem replay_slot_frame {limits : Limits} {s : ClockedSession.Server} {final : State}
    {events : List Input} {before after : List Observation} {entry : Observation}
    (trace : Replay limits (.start s) events (before ++ entry :: after) final)
    (slot : ExecutedSlot) (mem : slot ∈ entry.result.slots) :
    ∃ call, originFrame? before slot.origin = some call ∧
      (∃ earlier ∈ before, earlier.event = .call call) ∧
      queuedOrigin (call.map Frame.action) = some slot.origin :=
  @Silmaril.Proofs.Servers.Redis.ClockedTransaction.Watch.Wire.replay_slot_frame limits s final events before after entry trace slot mem

/-- Each EXEC slot links to an actual earlier frame in the originating client byte log. -/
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
        Parses limits call.command.argv call.command.action :=
  @Silmaril.Proofs.Servers.Redis.ClockedTransaction.Watch.Wire.wire_slot_frame limits s clients schedule final before after entry replay slot mem

end Silmaril.Servers.Redis.ClockedTransaction.Watch.Wire
