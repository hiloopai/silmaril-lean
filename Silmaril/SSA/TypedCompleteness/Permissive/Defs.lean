module

public import Silmaril.SSA.TypedCompleteness.Existing.Thms
public import Silmaril.SSA.RestrictiveExits.Sequential.Thms

/- New results over Neel Krishnaswami's ssa-v2, lab-assertions.md §6.4.
   See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.TypedCompleteness.Permissive

open Nom SepAlg Ref SSA.Std HeapTypicality
open scoped Pointwise
open Silmaril.SSA.AssertionCompleteness (realize)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A : sig.Ty}

/-- Typed C2 restricted to one completely permissive exit. -/
def FreePost (N : Type) [DecidableEq N] [Infinite N] : Prop :=
  ∀ {Γ A} (P : Assn (model N) Γ), CompleteAt (.arr A .top .one) P

end SSA.TypedCompleteness.Permissive
