module

public import Silmaril.SSA.KrishnaswamiDec16.Ref.Model.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Syntax/Sig/Des.lean
   Revision e62cbca451533ba53a47f62ce5b214cf3ce59a7f. See docs/ssa/ssa-v2/krishnaswami-bridge.md. -/

@[expose] public section

namespace SSA

/-- **The designated things of a signature**: the action of choice and the three base types of
names. -/
structure Sig.Des (S : Sig) where
  /-- the action of choice, `flip : 1 → 1 + 1` -/
  flip : S.Flip
  /-- the type of locations -/
  loc : S.Base
  /-- the type of thread names -/
  tid : S.Base
  /-- the type of lock names -/
  lck : S.Base

end SSA
