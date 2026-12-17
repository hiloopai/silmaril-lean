module

public import Silmaril.SSA.DeterministicDoneBind.Loop.Thms

/-! Revised §7.14 sequencing and iteration for Neel Krishnaswami's SC pool.
See the [guide](../../../docs/ssa/ssa-v2/comparisons/deterministic-done-bind.md). -/

public section

namespace SSA.Pool.DetThruDone
export _root_.SSA.Pool.DoneBind (seq dagger loop)
end SSA.Pool.DetThruDone

namespace SSA.SC.Pool.DetThruDone
export _root_.SSA.Pool.DoneBind (seq dagger loop)
end SSA.SC.Pool.DetThruDone
