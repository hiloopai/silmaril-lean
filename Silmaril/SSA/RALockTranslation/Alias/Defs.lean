module

public import Silmaril.SSA.RALockTranslation.Known.Thms
public import Silmaril.SSA.RALockTranslation.Pointers.Thms
public import Silmaril.SSA.RetainedNames.TwoReads.Thms

/-! How initial knowledge affects Neel Krishnaswami's hidden-pointer
example (§8.8). See NOTICES/KrishnaswamiSSA and the topic guide. -/

@[expose] public section

namespace SSA.RALockTranslation

open Nom RA SepAlg Machine LockNames Silmaril.SSA.RARawTriples
open scoped Pointwise

variable {A : Type} [DecidableEq A] [Infinite A]

/-- Exclude one possible pointer from the replies of the guarded read. -/
def exceptName (b : A) : Set (Val A × Heap A) :=
  {z | z.1 ≠ .name b ∧ z.2 = Heap.empty}

end SSA.RALockTranslation
