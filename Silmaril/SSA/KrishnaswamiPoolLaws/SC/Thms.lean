module

public import Silmaril.SSA.KrishnaswamiRuns.SC.Thms
public import Silmaril.SSA.KrishnaswamiPoolLaws.Compatibility.Thms
public import Silmaril.SSA.KrishnaswamiPoolLaws.Thread.PoolValidForget.Thms
public import Silmaril.SSA.KrishnaswamiPoolLaws.Thread.PoolValidFork.Thms
public import Silmaril.SSA.KrishnaswamiPoolLaws.Thread.PoolValidFrame.Thms

/-!
# Neel Krishnaswami’s SC SSA layer

Public import for `lean/SSA/SC.lean` in *ssa-v2* at
`0073283811a26494f0d9949b79fb87b73d97a6fe`. See `docs/ssa/ssa-v2/krishnaswami-pool-laws.md`.
-/

-- Preserve earlier SC names and export the generalized run theorems.

namespace SSA.SC.Pool

export _root_.SSA.Pool (ChildAt ForkPre FrGone ParentAt Valid validRuns_iff_valid)

end SSA.SC.Pool

namespace SSA.SC.Pool.Both

export _root_.SSA.Pool.Both (okAt)

end SSA.SC.Pool.Both

namespace SSA.SC.Pool.ForkPre

export _root_.SSA.Pool.ForkPre (mk okAt rec tr)

end SSA.SC.Pool.ForkPre

namespace SSA.SC.Pool.FrGone

export _root_.SSA.Pool.FrGone (reach tr)

end SSA.SC.Pool.FrGone

namespace SSA.SC.Pool.FrRelOf

export _root_.SSA.Pool.FrRelOf (okAt)

end SSA.SC.Pool.FrRelOf

namespace SSA.SC.Pool.LFault

export _root_.SSA.Pool.LFault (rename)

end SSA.SC.Pool.LFault

namespace SSA.SC.Pool.Step

export _root_.SSA.Pool.Step (out_val_other)

end SSA.SC.Pool.Step

namespace SSA.SC.Pool.ThrFault

export _root_.SSA.Pool.ThrFault (more smul unframe)

end SSA.SC.Pool.ThrFault

namespace SSA.SC.Pool.Valid

export _root_.SSA.Pool.Valid (conseq here okAt reach sound tr)

end SSA.SC.Pool.Valid

namespace SSA.SC.Pool.ValidRuns

export _root_.SSA.Pool.ValidRuns (forget forget_const fork frame valid)

end SSA.SC.Pool.ValidRuns
