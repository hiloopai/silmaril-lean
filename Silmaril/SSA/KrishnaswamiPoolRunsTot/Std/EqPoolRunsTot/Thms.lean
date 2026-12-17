module

public import Silmaril.SSA.KrishnaswamiPoolRunsTot.Conc.EqPoolRunsTot.Thms
public import Silmaril.SSA.KrishnaswamiSoundRuns.Std.SoundRunsOrder.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/EqPoolRunsTot.lean
   Revision 3a3081d7765744e3923f6407a11dfff9a05bec73.
   See docs/ssa/ssa-v2/comparisons/krishnaswami-pool-total.md. -/

public section

namespace SSA.Designated.SC.Std

open _root_.SSA.Designated.Ref
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- The standard heap satisfies the corrected total return premise for read-only discard. -/
theorem _root_.SSA.SC.Std.roEndsTot_std : RoEndsTot (thr 𝔸) (eff 𝔸) :=
  _root_.SSA.Ref.roEndsTot

export _root_.SSA.SC.Std (roEndsTot_std)

end SSA.Designated.SC.Std
