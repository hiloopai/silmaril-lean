module

public import Silmaril.SSA.KrishnaswamiBridge.Sig.Des.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Syntax/Sig/Des.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA

open _root_.SSA.Ref

/-- **The designated things of a signature**, the base designation: the action of choice and
the base type of the locations. -/
structure Sig.BaseDes (S : Sig) where
  /-- the action of choice, `flip : 1 → 1 + 1` -/
  flip : S.Flip
  /-- the type of locations -/
  loc : S.Base

/-- **The designated names of the thread layer** of a signature: the base types of the names of
threads and of locks.  It is beside `Sig.BaseDes` and does not extend it: a statement about an
interpretation names the base designation alone. -/
@[ext]
structure Sig.ThrDes (S : Sig) where
  /-- the type of thread names -/
  tid : S.Base
  /-- the type of lock names -/
  lck : S.Base

end SSA
