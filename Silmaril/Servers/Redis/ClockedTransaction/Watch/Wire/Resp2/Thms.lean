module

public import Silmaril.Servers.Redis.ClockedTransaction.Watch.Wire.Resp2.Defs
import Silmaril.Proofs.Servers.Redis.ClockedTransaction.Watch.Wire.Resp2

public section

namespace Silmaril.Servers.Redis.ClockedTransaction.Watch.Wire.Resp2

open Data (Limits)
open ClockedSession.Wire (Schedule)

/-- A checked transcript succeeds exactly on the relational replay and its complete RESP2 observations. -/
theorem checkWire_iff (limits : Limits) (s : ClockedSession.Server) (clients : List ClientLog)
    (schedule : Schedule) (observed : Transcript) (log : List Observation) (final : State) :
    checkWire limits s clients schedule observed = .ok (log, final) ↔
      WireReplay limits s clients schedule log final ∧ transcript clients log = .ok observed :=
  @Silmaril.Proofs.Servers.Redis.ClockedTransaction.Watch.Wire.Resp2.checkWire_iff limits s clients schedule observed log final

end Silmaril.Servers.Redis.ClockedTransaction.Watch.Wire.Resp2
