module

public import Silmaril.SSA.LexEquations.Normal.Thms

/-! # Contexts exhausted by constructor cases -/

@[expose] public section

namespace SSA.LexEquations

variable {S : Sig}

/-- A context admitting exhaustive elimination by the paper's empty, unit,
product and coproduct rules. A zero slot needs no tests on the remaining inputs. -/
inductive FiniteCtx : Ctx S → Prop
  | nil : FiniteCtx []
  | zero {Γ : Ctx S} : FiniteCtx (.zero :: Γ)
  | unit {Γ : Ctx S} : FiniteCtx Γ → FiniteCtx (.unit :: Γ)
  | prod {Γ : Ctx S} {A B : S.Ty} : FiniteCtx (B :: A :: Γ) → FiniteCtx (.prod A B :: Γ)
  | sum {Γ : Ctx S} {A B : S.Ty} :
      FiniteCtx (A :: Γ) → FiniteCtx (B :: Γ) → FiniteCtx (.sum A B :: Γ)

end SSA.LexEquations
