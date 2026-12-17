module

public import Silmaril.SSA.RunEffectStarts.Lock.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Std.Fml.Thms

/-! A standard heap assertion for **Neel Krishnaswami**'s fitting-start
question at `9ec707a6a204412aa593cb94d6ebdd81dbcd44e3`,
`notes/concurrent/invariant-safety.md` §7.10 (L1). -/

@[expose] public section

namespace SSA.RunEffects.Starts

open Nom Pool SepAlg Designated Designated.Ref Designated.SC.Std
open scoped ProdAlg

variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]

/-- An unheld lock protects one heap cell, with unrestricted contents. -/
def protectedCell (b : A) : SSA.Std.Fml A := ⟨.ptAny b, 0⟩

/-- The variables are the lock, the owned address and the protected address. -/
abbrev context : Ctx SSA.Std.sigD16 := [Ty.base .lck, Ty.base .loc, Ty.base .loc]

/-- Own a cell and the whole unheld lock. The assertion does not test for aliasing. -/
noncomputable def ownsWithLock : FmlIn (thr A) context :=
  ((BodyIn.ptAny (.var (.s .z))).star
    ((BodyIn.ptAny (.var (.s (.s .z)))).lock 1 zero_lt_one le_rfl (.var .z) 0)).fml 1

end SSA.RunEffects.Starts
