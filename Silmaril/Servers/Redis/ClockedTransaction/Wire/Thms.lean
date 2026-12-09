module

public import Silmaril.Servers.Redis.ClockedTransaction.Wire.Defs
import Silmaril.Proofs.Servers.Redis.ClockedTransaction.Wire.Replay

public section

namespace Silmaril.Servers.Redis.ClockedTransaction.Wire

open Data (Limits)
open ClockedSession (Server)
open ClockedSession.Wire (Schedule call? shape)

theorem decode_iff (limits : Limits) (argv : List Bytes) (action : Action) :
    decode limits argv = .ok action ↔ Parses limits argv action :=
  Proofs.Servers.Redis.ClockedTransaction.Wire.decode_iff limits argv action

theorem decodeClient_iff (limits : Limits) (log : ClientLog) (calls : History Action) :
    decodeClient limits log = some calls ↔
      log.slots.Pairwise (fun a b => a.invoked < b.invoked ∧ a.returned < b.returned) ∧
      Decodes limits log.client log.bytes log.slots calls :=
  Proofs.Servers.Redis.ClockedTransaction.Wire.decodeClient_iff limits log calls

theorem decodeHistory_iff (limits : Limits) (clients : List ClientLog) (history : History Action) :
    decodeHistory limits clients = some history ↔ Framed limits clients history :=
  Proofs.Servers.Redis.ClockedTransaction.Wire.decodeHistory_iff limits clients history

theorem decodeHistoryWith_iff {Req : Type}
    {decode : Nat → Bytes → List WireHistory.Slot → Option (History Req)}
    {decodes : Nat → Bytes → List WireHistory.Slot → History Req → Prop}
    (agrees : ∀ client bytes slots calls, decode client bytes slots = some calls ↔ decodes client bytes slots calls)
    (clients : List ClientLog) (history : History Req) :
    decodeHistoryWith decode clients = some history ↔ FramedWith decodes clients history :=
  Proofs.Servers.Redis.ClockedTransaction.Wire.decodeHistoryWith_iff agrees clients history

theorem tape_iff {Req : Type} (schedule : Schedule) (order : History Req)
    (events : List (ClockedSession.Event (Invocation Req))) :
    tape schedule order = some events ↔
      events.filterMap call? = order ∧ events.map shape = schedule.map shape :=
  Proofs.Servers.Redis.ClockedTransaction.Wire.tape_iff schedule order events

theorem schedule_for {Req : Type} (events : List (ClockedSession.Event (Invocation Req)))
    (choices : List Nat) (count : choices.length = (events.filterMap call?).length) :
    ∃ schedule : Schedule, schedule.filterMap call? = choices ∧ schedule.map shape = events.map shape :=
  Proofs.Servers.Redis.ClockedTransaction.Wire.schedule_for events choices count

/-- Soundness and completeness for a fixed explicit choice trace and the exact
outer and inner observations, including the ending state. -/
theorem runWire_iff (limits : Limits) (s : Server) (clients : List ClientLog)
    (schedule : Schedule) (log : List Observation) (final : State) :
    runWire limits s clients schedule = some (log, final) ↔
      WireReplay limits s clients schedule log final :=
  Proofs.Servers.Redis.ClockedTransaction.Wire.runWire_iff limits s clients schedule log final

/-- Every SC order of the framed calls with legal environment events has an
executable choice trace retaining the positions and payloads of those events. -/
theorem wireReplay_complete {limits : Limits} {s : Server} {clients : List ClientLog}
    {history : History Action} {events : List Input} {log : List Observation} {final : State}
    (frames : Framed limits clients history) (order : SCOrder history (events.filterMap call?))
    (replay : Replay limits (.start s) events log final) :
    ∃ schedule, schedule.map shape = events.map shape ∧
      runWire limits s clients schedule = some (log, final) :=
  Proofs.Servers.Redis.ClockedTransaction.Wire.wireReplay_complete frames order replay

theorem wireReplay_order {limits : Limits} {s : Server} {clients : List ClientLog}
    {schedule : Schedule} {log : List Observation} {final : State}
    (h : WireReplay limits s clients schedule log final) :
    ∃ history order, Framed limits clients history ∧ SCOrder history order ∧
      log.filterMap (call? ∘ Observation.event) = order ∧
      log.map (shape ∘ Observation.event) = schedule.map shape :=
  Proofs.Servers.Redis.ClockedTransaction.Wire.wireReplay_order h

end Silmaril.Servers.Redis.ClockedTransaction.Wire

end
