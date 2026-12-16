module

public import Silmaril.SSA.KrishnaswamiValidity.SC.Thms
public import Silmaril.SSA.KrishnaswamiRuns.Compatibility.Thms
public import Silmaril.SSA.KrishnaswamiRuns.Std.ValidNotSafe.Thms
public import Silmaril.SSA.KrishnaswamiRuns.Thread.PoolStuck.Thms

/-!
# Neel Krishnaswami’s SC SSA layer

Public import for `lean/SSA/SC.lean` in *ssa-v2* at
`5f29657e4c03b9bd407e591ba9a912bad3c82c35`. See `docs/ssa/ssa-v2/krishnaswami-runs.md`.
-/

-- Preserve earlier SC names and export the generalized run theorems.

namespace SSA.SC.Pool

export _root_.SSA.Pool (TakeQ fjBot fjBot_equivS fjBot_equivS_fjBot fjBot_not_safeD fjBot_safeD
  fjBot_validRuns fjRet_not_safeD fjRet_validRuns fjThen fjThen_not_safeD fjThen_safeD
  fjThen_validRuns fork_join_not_safeD supports_fjBot supports_fjThen take_lift take_reach_inv)

end SSA.SC.Pool

namespace SSA.SC.Pool.Env

export _root_.SSA.Pool.Env (take takeMulAction)

end SSA.SC.Pool.Env

namespace SSA.SC.Pool.Env.Named

export _root_.SSA.Pool.Env.Named (take)

end SSA.SC.Pool.Env.Named

namespace SSA.SC.Pool.EquivS

export _root_.SSA.Pool.EquivSRev (validRuns_iff)

end SSA.SC.Pool.EquivS

namespace SSA.SC.Pool.LeS

export _root_.SSA.Pool.LeSRev (replace_stuck_via_sound validRuns)

end SSA.SC.Pool.LeS

namespace SSA.SC.Pool.ShowsLeS

export _root_.SSA.Pool.ShowsLeS (replace_stuck)

end SSA.SC.Pool.ShowsLeS

namespace SSA.SC.Pool.TakeQ

export _root_.SSA.Pool.TakeQ (rec run smul took)

end SSA.SC.Pool.TakeQ

namespace SSA.SC.Std

export _root_.SSA.Std (empF mt_read_iff n5 n5Post n5_not_safeD n5_validRuns n7 n7Post n7_equivS
  n7_not_safeD n7_validRuns n7_zero_safeD readRet readRet_not_safeD readRet_safeD supports_n5
  supports_n7 supports_ptAnyF supports_readRet)

end SSA.SC.Std

namespace SSA.SC.Std

export _root_.SSA.Std.Fml (ptAnyF)

end SSA.SC.Std
