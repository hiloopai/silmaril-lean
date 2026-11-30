module

public import Silmaril.Servers.Redis.Game.Defs
public import Silmaril.Servers.Redis.Institution.Thms
import Silmaril.Proofs.Servers.Redis.Game

public section

namespace Silmaril.Servers.Redis.Game

/-- The game's receptive strategy has exactly the traces of the Redis LTS. -/
theorem lts_denotes_strategy (initial : Store) : (lts initial).Denotes (strategy initial) :=
  Proofs.Servers.Redis.Game.lts_denotes_strategy initial

/-- A completed play is exactly the identified command/reply log of a deterministic run,
with the same ending store. The intermediate pending configuration tracks the game turn. -/
theorem completed_run_iff {initial final : Store} {play : List Move} :
    (lts initial).Run (.ready initial) play (.ready final) ↔
      ∃ schedule, play = logPlay (run initial schedule).1 ∧ (run initial schedule).2 = final :=
  Proofs.Servers.Redis.Game.completed_run_iff

/-- The game and server institution observe the same exchanges of a sequential log. -/
theorem toTrace_logPlay (log : List (State.Op Command Reply)) :
    toTrace (logPlay log) = logTrace log :=
  Proofs.Servers.Redis.Game.toTrace_logPlay log

/-- A completed play from a schedule of fresh IDs projects to a trace of the closed server. -/
theorem run_play_model (initial : Store) (schedule : List (Nat × Command))
    (unique : (schedule.map Prod.fst).Nodup) :
    (model initial).Tr (toTrace (logPlay (run initial schedule).1)) :=
  Proofs.Servers.Redis.Game.run_play_model initial schedule unique

/-- Every real-time schedule has a completed game play. Its projection is the server's
sequential execution in that order, with replies and occurrence IDs preserved. -/
theorem concurrent_play {initial : Store} {history : History} {outcome : Observation}
    (h : concurrent initial history outcome) :
    (lts initial).Run (.ready initial) (logPlay outcome.1) (.ready outcome.2) ∧
      (model initial).Tr (toTrace (logPlay outcome.1)) :=
  Proofs.Servers.Redis.Game.concurrent_play h

end Silmaril.Servers.Redis.Game
