module

public import Silmaril.Servers.Redis.Data.AdmissibleHistory.Defs
import Silmaril.Proofs.Servers.Redis.Data.AdmissibleHistory.Projection
import Silmaril.Proofs.Servers.Redis.Data.AdmissibleHistory.Legacy

public section

namespace Silmaril.Servers.Redis.Data.AdmissibleHistory

variable {Req Resp : Type}

/-- Replaying a finite choice trace yields an admissible history with the same identified
operations, concrete replies and final store. -/
theorem replay_sound {handler : State.Atomic Store Req Resp} {initial final : Store}
    {history : Completed Req Resp} {choices : List Nat} {log : List (State.Op Req Resp)}
    (h : replay handler initial (history, choices) (log, final)) :
    admissible handler initial history (log, final) :=
  Proofs.Servers.Redis.Data.AdmissibleHistory.replay_sound h

/-- Every admissible outcome is replayed by some finite choice trace with exactly that log
and final store. -/
theorem replay_complete {handler : State.Atomic Store Req Resp} {initial final : Store}
    {history : Completed Req Resp} {log : List (State.Op Req Resp)}
    (h : admissible handler initial history (log, final)) :
    ∃ choices, replay handler initial (history, choices) (log, final) :=
  Proofs.Servers.Redis.Data.AdmissibleHistory.replay_complete h

/-- The projected traces over all finite choice lists are exactly the serial traces of
admissible logs with the specified final store. -/
theorem project_iff {handler : State.Atomic Store Req Resp} {initial final : Store}
    {history : Completed Req Resp} {trace : Servers.Trace (State.sig Req Resp)} :
    (∃ choices, project handler initial (history, choices) (trace, final)) ↔
      ∃ log, admissible handler initial history (log, final) ∧ serialTrace log = trace :=
  Proofs.Servers.Redis.Data.AdmissibleHistory.project_iff

/-- The projected serial core trace satisfies the machine specification with the final store
fixed to the observed store. -/
theorem serialTrace_legal {handler : State.Atomic Store Req Resp} {initial final : Store}
    {history : Completed Req Resp} {log : List (State.Op Req Resp)}
    (h : admissible handler initial history (log, final)) :
    Sen.lin (fun ops => handler.machine.Run initial ops final) (serialTrace log) :=
  Proofs.Servers.Redis.Data.AdmissibleHistory.serialTrace_legal h

/-- On embedded core inputs, the entire typed outcome set is the image of the old SC outcome
set with matching replies. The image preserves order, IDs, replies and the whole final store. -/
theorem legacy_iff (limits : Limits) (initial : Redis.Store) (history : Redis.History)
    (reply : Nat → Redis.Reply) (outcome : Outcome Sequential.Request Response) :
    admissible (Sequential.atomic limits) (Legacy.embedStore initial)
      (embedLegacy history reply) outcome ↔
      ∃ old, Redis.sc initial history old ∧ MatchesReplies reply old.1 ∧
        embedLegacyObservation old = outcome :=
  Proofs.Servers.Redis.Data.AdmissibleHistory.legacy_iff limits initial history reply outcome

end Silmaril.Servers.Redis.Data.AdmissibleHistory
