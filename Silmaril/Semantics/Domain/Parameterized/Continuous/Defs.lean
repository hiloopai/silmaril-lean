module

public import Silmaril.Semantics.Domain.Parameterized.Defs
public import Silmaril.Semantics.Domain.Function

/-! # Parameterized recursion on pointed ω-CPOs -/

@[expose] public section

namespace Silmaril.Semantics.Domain.Parameterized

open OmegaCompletePartialOrder

/-- Curry the jointly ω-continuous body and apply the Kleene solver.
The result is ω-continuous in the body and in the parameter. -/
noncomputable def fix {P D : Type*} [OmegaCompletePartialOrder P]
    [OmegaCompletePartialOrder D] [OrderBot D] : (P × D →𝒄 D) →𝒄 P →𝒄 D :=
  compHom.comp (pairHom (ContinuousHom.const fixHom) curryHom)

end Silmaril.Semantics.Domain.Parameterized
