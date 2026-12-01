module

public import Silmaril.Servers.Redis.Data.SortedSets.Defs
import all Silmaril.Servers.Redis.Data.SortedSets.Defs

public section

namespace Silmaril.Servers.Redis.Data.SortedSets

theorem zscore_step (store : Store) (key : Key) (member : Bytes) :
    step store (.zscore key member) =
      ((readScore store key member).map (ScoreObservation.reply ∘ ScoreObservation.single), store) := by
  simp only [step, execute]
  cases readScore store key member <;> rfl

theorem zmscore_step (store : Store) (key : Key) (member : Bytes) (more : List Bytes) :
    step store (.zmscore key member more) =
      ((readScores store key (member :: more)).map (ScoreObservation.reply ∘ ScoreObservation.multiple), store) := by
  simp only [step, execute]
  cases readScores store key (member :: more) <;> rfl

end Silmaril.Servers.Redis.Data.SortedSets
