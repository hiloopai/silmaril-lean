module

public import Silmaril.SSA.TypedCompleteness.Chains.Thms

/- New results over Neel Krishnaswami's ssa-v2, lab-assertions.md §6.4.
   See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.TypedCompleteness.Exchange

open Nom SepAlg Ref SSA.Std HeapTypicality
open scoped Pointwise
open Silmaril.SSA.AssertionCompleteness (realize)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A : sig.Ty}

/-- Allocate two cells and pass the two addresses to the rest of the
program. Neither initializer mentions these addresses. -/
def first (v z : Tm sig .pure Γ (.base .val))
    (t : Reg sig (.base .loc :: .base .loc :: Γ) (.arr A)) : Reg sig Γ (.arr A) :=
  .op .alloc v (.op .alloc z.wk t)

/-- Reverse the order of the actions but retain the same logical use
of each address in the continuation. -/
def second (v z : Tm sig .pure Γ (.base .val))
    (t : Reg sig (.base .loc :: .base .loc :: Γ) (.arr A)) : Reg sig Γ (.arr A) :=
  first z v (t.ren Ren.swap)

end SSA.TypedCompleteness.Exchange
