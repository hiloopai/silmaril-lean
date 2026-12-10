module

public import Silmaril.Semantics.Accept.Rel.Thms
public import Silmaril.Semantics.Domain.Parameterized.Continuous.Defs

/-! # Indexed observations of partial implementations

A key can include a symbol and its typed arguments. `A i` is the type of
results at key `i`. Relational implementations use the existing complete
lattice `Accept.IndexedLang A`. Partial functions use the pointwise ω-CPO
`∀ i, Part (A i)`. Incompatible defined results need not have a common
upper bound in this latter order.
-/

@[expose] public section

namespace Silmaril.Semantics.Domain.Parameterized

open OmegaCompletePartialOrder

/-- Observe the defined results of a dependent partial function at each key. -/
noncomputable def results {I : Type*} {A : I → Type*} :
    (∀ i, Part (A i)) →𝒄 Accept.IndexedLang A :=
  ContinuousHom.ofFun (fun f i => {a | a ∈ f i}) <|
    ωScottContinuous.of_apply₂ fun i =>
      (ωScottContinuous_of_monotone (f := fun x : Part (A i) => {a | a ∈ x})
        (fun _ _ h => h)).comp (ωScottContinuous.apply i)

end Silmaril.Semantics.Domain.Parameterized
