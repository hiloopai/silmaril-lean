module

public import Silmaril.SSA.BasePreservation.BindBeta.Thms

/-! # Pure actual arguments in the base calculus

New S7 results for Neel Krishnaswami's *ssa-v2*. See `NOTICES/KrishnaswamiSSA`. -/

@[expose] public section

namespace SSA.BasePreservation.ValueExpansion

open Ref SSA.Std

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig}

/-- The two argument tuples agree wherever this assertion admits a heap. -/
def Agree (F : Assn (model N) Γ) (σ τ : Subst Δ Γ) : Prop :=
  ∀ γ, (F.sat γ).Nonempty → (model N).substEnv σ γ = (model N).substEnv τ γ

end SSA.BasePreservation.ValueExpansion
