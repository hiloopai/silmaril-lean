module

public import Silmaril.Servers.Redis.Data.SortedSets.ScoreObservation.Defs
import Silmaril.Proofs.Servers.Redis.Data.SortedSets.ScoreObservation.Projection

public section

namespace Silmaril.Servers.Redis.Data.SortedSets.ScoreObservation

theorem item_injective : Function.Injective item :=
  Proofs.Servers.Redis.Data.SortedSets.ScoreObservation.item_injective

/-- Logical reply equality recovers the entire typed observation, including
each occurrence's exact score or missing marker and its position. -/
theorem reply_injective : Function.Injective reply :=
  Proofs.Servers.Redis.Data.SortedSets.ScoreObservation.reply_injective

end Silmaril.Servers.Redis.Data.SortedSets.ScoreObservation
