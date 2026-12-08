module

import Silmaril.Logic.SqlOperator.Defs

/-! Proof helpers for the SQL operator institution room functor. -/

namespace Silmaril.Logic.SqlOperator.Proofs

open CategoryTheory Silmaril.Logic.Institution

universe u

variable {BaseSorts : Type u}

/-- Discrete functor extensionality helper, following the existing
`QueryProofs.discreteFunctor_ext` in `RelationalQuery`. -/
theorem discreteFunctor_ext {α : Type*}
    {F G : (Discrete α) ⥤ (Discrete α)}
    (h : ∀ a : Discrete α, F.obj a = G.obj a) : F = G := by
  apply Functor.ext h
  intros
  apply @Subsingleton.elim _ (Discrete.instSubsingletonDiscreteHom _ _)

end Silmaril.Logic.SqlOperator.Proofs
