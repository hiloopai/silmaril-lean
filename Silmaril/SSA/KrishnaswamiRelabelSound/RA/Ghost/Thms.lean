module

public import Silmaril.SSA.KrishnaswamiRelabelSound.Thread.Relabel.Thms
public import Silmaril.SSA.KrishnaswamiBridge.RA.Atomic.RelabelSound.Thms

/-!
# Restricting the ghost extension of a machine with views

Neel Krishnaswami moved `Over.restrict_machT` to `lean/SSA/RA/Ghost.lean`
at *ssa-v2* `b386361f1474bef0a1fa8e1767dde391a16f02b7`.
-/

public section

namespace SSA.RelabelSound.RAV.Over

export SSA.RAV.Over (restrict_machT)

end SSA.RelabelSound.RAV.Over
