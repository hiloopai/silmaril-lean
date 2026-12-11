module

public import Silmaril.Logic.Lem.Recursion.Spine.Mutual.Thms
public import Silmaril.Logic.Lem.Recursion.Spine.Ordered.Thms
public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Batch

/-! # Restore the simultaneous names in the target equations -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Spine.Mutual.Branches
open Core
variable {n k : Nat} {F : Fragment} {S : Signature n k} {a : Ty n} {p : Positions S a}

/-- Close each list split at its original position. The simultaneous
compiler substitutes the actual global peers into these open terms. -/
def bodies (u : Branches F p) (D : Hom Data.fragment F) (L : Hom Lists.fragment F) :
    HigherOrder.Mutual.Bodies F S := fun i =>
  Ordered.dispatchAt D L (p i) ((p i).insert (Ordered.weaken (u.base i))) (.lam (.lam ((p i).insert (u.step i))))

end Silmaril.Logic.Lem.Recursion.Spine.Mutual.Branches
