module

public import Silmaril.SSA.KrishnaswamiPEProved.Thread.PoolSidesPEInv.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolSidesPEMove.lean
   Revision 2d0080c609ab86c94ceec0991a2a93b69b488fdf. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA.V2d0080c6.SC.Pool

namespace PEMove

/-- At a name: the two pairs of cells are the same, or the first pair is not changed and neither is
the second. -/
def Rel {β : Type u} (a a' b b' : Option β) : Prop := (b = a ∧ b' = a') ∨ (a = a' ∧ b = b')

end PEMove

end SSA.V2d0080c6.SC.Pool
