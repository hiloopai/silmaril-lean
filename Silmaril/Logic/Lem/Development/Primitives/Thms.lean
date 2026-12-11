module

public import Silmaril.Logic.Lem.Development.Primitives.Defs
import Silmaril.Proofs.Logic.Lem.Development.Primitives

/-! # Exact range for relational reinterpretation of imports -/

@[expose] public section

namespace Silmaril.Logic.Lem.Development

open Core

variable {F G : Fragment} (C : Contract F) (R : PrimitiveRelation F G)

/-- Totality of the relation on admitted old models is necessary and
sufficient for coverage at a primitive step. -/
theorem primitives_image :
    Interpretation.reduct Hom.left '' (C.extend Hom.left (primitives R)).admitted =
      {M | M ∈ C.admitted ∧ ∃ v, R M v} :=
  Proofs.primitives_image C R

theorem primitives_unique (M : Interpretation F) (h : M ∈ C.admitted)
    (one : ∃! v, R M v) :
    ∃! N ∈ (C.extend Hom.left (primitives R)).admitted, N.reduct Hom.left = M :=
  Proofs.primitives_unique C R M h one

end Silmaril.Logic.Lem.Development
