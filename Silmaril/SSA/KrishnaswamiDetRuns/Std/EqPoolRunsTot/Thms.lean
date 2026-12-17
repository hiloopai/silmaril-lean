module

public import Silmaril.SSA.KrishnaswamiDetRuns.Conc.EqPoolRunsTot.Thms
public import Silmaril.SSA.KrishnaswamiDetRuns.Std.SoundRunsOrder.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/EqPoolRunsTot.lean
   Revision 4b3f8f5b7262073b5b7288ca9a6c4dc4423496b1. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.V4b3f8f5b.SC.Std

open SSA.Designated.SC.Std

/-- The heap instance needs no additional law to exclude bottom at a start. -/
theorem roEndsTot_std {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] : Ref.RoEndsTot (thr 𝔸) (eff 𝔸) :=
  Ref.roEndsTot

end SSA.V4b3f8f5b.SC.Std
