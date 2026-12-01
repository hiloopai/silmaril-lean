module

public import Silmaril.Servers.Redis.ClockedTransaction.Watch.Wire.Overlap.Defs
import Silmaril.Proofs.Servers.Redis.ClockedTransaction.Watch.Wire.Overlap

public section

namespace Silmaril.Servers.Redis.ClockedTransaction.Watch.Wire

open Data (Limits)
open ClockedSession.Wire (Schedule call?)

theorem decode_b4 (limits : Limits) (argv : List Bytes) (action : ClockedTransaction.Action)
    (ordinary : control? limits argv = none) :
    decode limits argv = .ok (.transaction action) ↔
      ClockedTransaction.Wire.decode limits argv = .ok action ∧ supportedB4 action = true :=
  @Silmaril.Proofs.Servers.Redis.ClockedTransaction.Watch.Wire.decode_b4 limits argv action ordinary

/-- Exact watch-free comparison with B4 for admitted steps and configured supplied samples. -/
theorem replay_b4 (limits : Limits) (s final : ClockedTransaction.State) (events : List Input)
    (baseEvents : List ClockedTransaction.Input) (baseLog : List ClockedTransaction.Observation)
    (projection : events.mapM toB4 = some baseEvents)
    (replay : ClockedTransaction.Replay limits s baseEvents baseLog final)
    (admitted : LogAdmittedB4 limits s baseLog) :
    ∃ log, Replay limits (State.ofB4 s) events log (State.ofB4 final) ∧
      List.Forall₂ AgreesB4 log baseLog :=
  @Silmaril.Proofs.Servers.Redis.ClockedTransaction.Watch.Wire.replay_b4 limits s final events baseEvents baseLog projection replay admitted

theorem runWire_from_b4 (limits : Limits) (s : ClockedSession.Server) (clients : List ClientLog)
    (schedule : Schedule) (history order : History Frame) (events : List Input)
    (baseEvents : List ClockedTransaction.Input) (baseLog : List ClockedTransaction.Observation)
    (final : ClockedTransaction.State)
    (framed : Framed limits clients history)
    (selected : Trace.scSchedule? history (schedule.filterMap call?) = some order)
    (positions : ClockedTransaction.Wire.tape schedule order = some events)
    (projection : events.mapM toB4 = some baseEvents)
    (replayed : ClockedTransaction.Replay limits (.start s) baseEvents baseLog final)
    (admitted : LogAdmittedB4 limits (.start s) baseLog) :
    ∃ log, runWire limits s clients schedule = .ok (log, State.ofB4 final) ∧
      List.Forall₂ AgreesB4 log baseLog :=
  @Silmaril.Proofs.Servers.Redis.ClockedTransaction.Watch.Wire.runWire_from_b4 limits s clients schedule history order events baseEvents baseLog final framed selected positions projection replayed admitted

end Silmaril.Servers.Redis.ClockedTransaction.Watch.Wire
