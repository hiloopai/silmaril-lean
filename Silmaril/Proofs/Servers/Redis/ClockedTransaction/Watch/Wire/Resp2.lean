module

public import Silmaril.Servers.Redis.ClockedTransaction.Watch.Wire.Resp2.Defs
import Silmaril.Proofs.Servers.Redis.ClockedTransaction.Watch.Wire.Replay

public section

namespace Silmaril.Proofs.Servers.Redis.ClockedTransaction.Watch.Wire.Resp2

open Silmaril.Servers.Redis hiding Observation
open Silmaril.Servers.Redis.ClockedTransaction.Watch (State)
open Silmaril.Servers.Redis.ClockedTransaction.Watch.Wire
open Silmaril.Servers.Redis.ClockedTransaction.Watch.Wire.Resp2
open Silmaril.Servers.Redis.ClockedSession.Wire (Schedule)
open Silmaril.Servers.Redis.Data (Limits)

theorem checkWire_iff (limits : Limits) (s : ClockedSession.Server) (clients : List ClientLog)
    (schedule : Schedule) (observed : Transcript) (log : List Observation) (final : State) :
    checkWire limits s clients schedule observed = .ok (log, final) ↔
      WireReplay limits s clients schedule log final ∧ transcript clients log = .ok observed := by
  rw [← runWire_iff]
  cases replay : runWire limits s clients schedule with
  | error reason => simp [checkWire, replay, Except.mapError, Bind.bind, Except.bind]
  | ok outcome =>
    obtain ⟨trace, next⟩ := outcome
    cases observedAt : transcript clients trace with
    | error reason =>
      simp [checkWire, replay, observedAt, Except.mapError, Bind.bind, Except.bind]
      rintro rfl rfl
      simp [observedAt]
    | ok expected =>
      by_cases matchReply : observed = expected
      · simp [checkWire, replay, observedAt, Except.mapError, Bind.bind, Except.bind, pure, Except.pure, matchReply]
        rintro rfl rfl
        exact observedAt
      · simp [checkWire, replay, observedAt, Except.mapError, Bind.bind, Except.bind, matchReply]
        rintro rfl rfl
        simp [observedAt, Ne.symm matchReply]

end Silmaril.Proofs.Servers.Redis.ClockedTransaction.Watch.Wire.Resp2
