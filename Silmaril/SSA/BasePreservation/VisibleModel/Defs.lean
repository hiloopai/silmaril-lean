module

public import Silmaril.SSA.BasePreservation.InlineModel.Thms
public import Silmaril.SSA.BasePreservation.ProtectedNames.Visibility.Thms
public import Silmaril.SSA.RuleCorrespondence.Labels

/-! # The return contract on enabled inputs

Independent results on **Neel Krishnaswami**'s base *ssa-v2* calculus.
See `NOTICES/KrishnaswamiSSA`. -/

@[expose] public section
namespace SSA.BasePreservation.VisibleModel
open Ref SSA.Std BaseStructure.Standard Escape

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A : sig.Ty}

/-- Require the original fresh output at the producer parameters, with no
extra freshness for the caller. Ignore environments with no input heap. -/
noncomputable def enabledExit (σ : Subst Γ Δ) (Q : Assn (model N) (A :: Addr :: Γ))
    (R : Assn (model N) Δ) (φ : Fx) : LTyR (model N) Δ (.arr A) :=
  .arr A (((freshExit Q).substS σ.lift).and (CallDomain.enabled R).wk) φ

end SSA.BasePreservation.VisibleModel
