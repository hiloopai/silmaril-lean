module

public import Silmaril.Logic.Milawa.Level11.Cleanup.Guard.Defs
import Silmaril.Proofs.Logic.Milawa.Level11.CleanupGuard

public section

namespace Silmaril.Milawa.Level11

/-- Every undischarged normalized goal contains a clause from the ordered
cleanup result. The proof follows the source superset-removal traversal. -/
theorem cleanup_cover {old new : Goals} (result : cleanupGoals old = some new) :
    CleanupCover old new :=
  Proofs.cleanup_cover result

end Silmaril.Milawa.Level11
