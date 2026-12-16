module

public import Silmaril.SSA.KrishnaswamiMessage.SC.Thms
public import Silmaril.SSA.KrishnaswamiBridge.Conc.TermNode.Thms
public import Silmaril.SSA.KrishnaswamiBridge.Sig.EEqv.Thms
public import Silmaril.SSA.KrishnaswamiBridge.Std.Stuck.Thms
public import Silmaril.SSA.KrishnaswamiBridge.Thread.PoolFault.Thms

/-!
# Neel Krishnaswami’s SC SSA layer

Public import for `lean/SSA/SC.lean` in *ssa-v2* at
`e62cbca451533ba53a47f62ce5b214cf3ce59a7f`. See `docs/ssa/ssa-v2/krishnaswami-bridge.md`.
-/

-- Preserve the SC spellings in addition to the historical Pool and Std namespaces.

namespace SSA.SC.Pool

export _root_.SSA.Pool (LFault ShowsStuckS StuckAt ThrFault cell2 cjoin_half cjoin_half_free
  dead_beside_iff dead_names dead_of_step_free dead_rel fitsAt_held fitsAt_two halfCell heldTbl
  join_cell join_cell2 join_cell_cell2 not_showsStuckS_acquire_acquire
  not_showsStuckS_acquire_release not_stuckAt_ret not_thrFault_acquire not_thrFault_act
  not_thrFault_destroy not_thrFault_detach not_thrFault_fork not_thrFault_iff_step
  not_thrFault_join not_thrFault_newlock not_thrFault_release not_thrFault_step not_thrFault_stop
  start_held stuckAt_acquire_held stuckAt_halt supports_cell supports_cell2 tbl2 tbl2_lk_left
  tbl2_lk_ne tbl2_lk_right)

end SSA.SC.Pool

namespace SSA.SC.Pool.Env

export _root_.SSA.Pool.Env (acq acq_named)

end SSA.SC.Pool.Env

namespace SSA.SC.Pool.Env.acq

export _root_.SSA.Pool.Env.acq (instMulAction)

end SSA.SC.Pool.Env.acq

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

namespace SSA.SC.Pool.Le

export _root_.SSA.Pool.LeRev (replace_stuck)

end SSA.SC.Pool.Le

namespace SSA.SC.Pool.LeS

export _root_.SSA.Pool.LeSRev (replace_stuck)

end SSA.SC.Pool.LeS

namespace SSA.SC.Pool.ShowsStuckS

export _root_.SSA.Pool.ShowsStuckS (mono refl trans)

end SSA.SC.Pool.ShowsStuckS

namespace SSA.SC.Pool.StuckAt

export _root_.SSA.Pool.StuckAt (of_halt)

end SSA.SC.Pool.StuckAt

namespace SSA.SC.Pool.ThrFault

export _root_.SSA.Pool.ThrFault (acquire act destroy detach fork frame join mono newlock
  of_step_none rec release stop)

end SSA.SC.Pool.ThrFault

namespace SSA.SC.Std

export _root_.SSA.Std (n1_not_showsStuckS not_showsStuckS_acquire_acquire_std)

end SSA.SC.Std
