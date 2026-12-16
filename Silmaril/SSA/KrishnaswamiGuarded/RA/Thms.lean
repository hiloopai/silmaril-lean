module

public import Silmaril.SSA.KrishnaswamiSyntax.RA.Thms
public import Silmaril.SSA.KrishnaswamiGuarded.RA.Assn.Thms
public import Silmaril.SSA.KrishnaswamiGuarded.RA.Atomic.GhostStage.Thms
public import Silmaril.SSA.KrishnaswamiGuarded.RA.Atomic.RelabelRuns.Thms
public import Silmaril.SSA.KrishnaswamiGuarded.RA.LawsAlong.Thms
public import Silmaril.SSA.KrishnaswamiGuarded.RA.Spec.Thms

/-!
# Neel Krishnaswami’s RA SSA layer

Public import for `lean/SSA/RA.lean` in *ssa-v2* at
`899e2461a94d6d3108c5cbcc73d59fafacb5d69e`. See `docs/ssa/ssa-v2/krishnaswami-guarded.md`.
-/

-- The new RA dependencies include PoolValidForget. Expose its historical SC
-- spellings here as well, without importing the entire SC layer.
public section

namespace SSA.SC.Pool.LFault
export _root_.SSA.Pool.LFault (rename)
end SSA.SC.Pool.LFault

namespace SSA.SC.Pool.ThrFault
export _root_.SSA.Pool.ThrFault (more smul)
end SSA.SC.Pool.ThrFault

namespace SSA.SC.Pool.ValidRuns
export _root_.SSA.Pool.ValidRuns (forget forget_const)
end SSA.SC.Pool.ValidRuns
