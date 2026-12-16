module

public import Silmaril.SSA.KrishnaswamiValidity.RA.Thms
public import Silmaril.SSA.KrishnaswamiRuns.Compatibility.Thms
public import Silmaril.SSA.KrishnaswamiRuns.RA.Atomic.RelabelRuns.Thms

/-!
# Neel Krishnaswami’s RA SSA layer

Public import for `lean/SSA/RA.lean` in *ssa-v2* at
`5f29657e4c03b9bd407e591ba9a912bad3c82c35`. See `docs/ssa/ssa-v2/krishnaswami-runs.md`.
-/

-- This RA layer now reaches PoolFault. Provide its SC names without importing the SC root.

namespace SSA.SC.Pool

export _root_.SSA.Pool (LFault ThrFault not_thrFault_acquire not_thrFault_act not_thrFault_destroy
  not_thrFault_detach not_thrFault_fork not_thrFault_iff_step not_thrFault_join
  not_thrFault_newlock not_thrFault_release not_thrFault_step not_thrFault_stop)

end SSA.SC.Pool

namespace SSA.SC.Pool.Fault

export _root_.SSA.Pool.Fault (lfault)

end SSA.SC.Pool.Fault

namespace SSA.SC.Pool.Good

export _root_.SSA.Pool.GoodRev (run_not_lfault)

end SSA.SC.Pool.Good

namespace SSA.SC.Pool.GoodQ

export _root_.SSA.Pool.GoodQRev (not_lfault)

end SSA.SC.Pool.GoodQ

namespace SSA.SC.Pool.LFault

export _root_.SSA.Pool.LFault (mono)

end SSA.SC.Pool.LFault

namespace SSA.SC.Pool.ThrFault

export _root_.SSA.Pool.ThrFault (acquire act destroy detach fork frame join mono newlock
  of_step_none rec release stop)

end SSA.SC.Pool.ThrFault
