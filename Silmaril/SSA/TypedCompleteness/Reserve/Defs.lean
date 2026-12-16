module

public import Silmaril.SSA.TypedCompleteness.Core.Thms
public import Silmaril.SSA.TypedCompleteness.ChainEquations.Thms

/- New results over Neel Krishnaswami's ssa-v2, lab-assertions.md §6.4.
   See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.TypedCompleteness.Reserve

open Nom SepAlg Ref SSA.Std HeapTypicality

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig}

/-- Default initializer for a cell whose value will be supplied later. -/
def zero : Tm sig .pure Γ (.base .val) := Tm.pop (S := sig) (.num 0) .unit

/-- Preallocate exactly the indicated number of zero cells, then
use a direct block without allocation. The tail may free cells. -/
inductive Prepared (A : sig.Ty) : {Γ : Ctx sig} → ℕ → RTm (model N) Γ (.arr A) .reg → Prop
  | done {Γ d r} : Block (Γ := Γ) A d 0 r → Prepared A 0 r
  | more {Γ n r} : Prepared (Γ := .base .loc :: Γ) A n r →
      Prepared (Γ := Γ) A (n + 1) (.op .alloc zero r)

end SSA.TypedCompleteness.Reserve
