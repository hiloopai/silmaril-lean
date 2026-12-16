module

public import Silmaril.SSA.KrishnaswamiPoolContexts.RA.Thms
public import Silmaril.SSA.KrishnaswamiPoolLawsR.RA.Adequacy.Thms

/-!
# Neel Krishnaswami’s RA SSA layer

Public import for `lean/SSA/RA.lean` in *ssa-v2* at
`3548d4609196fb85f5663512b73679f7edd3fe5a`. See `docs/ssa/ssa-v2/krishnaswami-pool-laws-r.md`.
-/

-- RA contextual adequacy now reaches the SC stuckness and validity proofs.
-- Export their existing SC spellings here, without importing the entire SC layer.

namespace SSA.SC.Pool

export _root_.SSA.Pool (ShowsStuckS StuckAt TakeQ Valid dead_beside_iff dead_names
  dead_of_step_free dead_rel stuckAt_halt take_lift take_reach_inv validRuns_iff_valid)

namespace Env

export _root_.SSA.Pool.Env (take takeMulAction)

end Env

namespace Env.Named

export _root_.SSA.Pool.Env.Named (take)

end Env.Named

namespace EquivS

export _root_.SSA.Pool.EquivSRev (validRuns_iff)

end EquivS

namespace Le

export _root_.SSA.Pool.LeRev (replace_stuck)

end Le

namespace LeS

export _root_.SSA.Pool.LeSRev (replace_stuck_via_sound validRuns)

end LeS

namespace ShowsLeS

export _root_.SSA.Pool.ShowsLeS (replace_stuck)

end ShowsLeS

namespace ShowsStuckS

export _root_.SSA.Pool.ShowsStuckS (mono refl trans)

end ShowsStuckS

namespace StuckAt

export _root_.SSA.Pool.StuckAt (of_halt)

end StuckAt

namespace TakeQ

export _root_.SSA.Pool.TakeQ (rec run smul took)

end TakeQ

namespace Valid

export _root_.SSA.Pool.Valid (conseq here okAt reach sound tr)

end Valid

namespace ValidRuns

export _root_.SSA.Pool.ValidRuns (valid)

end ValidRuns

end SSA.SC.Pool
