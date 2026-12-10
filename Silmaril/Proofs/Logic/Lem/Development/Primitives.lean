module

public import Silmaril.Logic.Lem.Development.Primitives.Defs

public section

namespace Silmaril.Logic.Lem.Development.Proofs

open Core

variable {F G : Fragment} (C : Contract F) (R : PrimitiveRelation F G)

theorem primitives_image :
    Interpretation.reduct Hom.left '' (C.extend Hom.left (primitives R)).admitted =
      {M | M ∈ C.admitted ∧ ∃ v, R M v} := by
  rw [C.reduct_image]
  ext M
  constructor
  · rintro ⟨hm, N, hn, rfl⟩
    exact ⟨hm, _, hn.1⟩
  · rintro ⟨hm, v, hv⟩
    exact ⟨hm, join M v, (admitted_primitives R M v).mpr hv, rfl⟩

theorem primitives_unique (M : Interpretation F) (h : M ∈ C.admitted)
    (one : ∃! v, R M v) :
    ∃! N ∈ (C.extend Hom.left (primitives R)).admitted, N.reduct Hom.left = M := by
  rw [C.admitted_extend]
  obtain ⟨v, hv, unique⟩ := one
  refine ⟨join M v, ⟨⟨h, (admitted_primitives R M v).mpr hv⟩, rfl⟩, ?_⟩
  rintro N ⟨⟨_, ha⟩, rfl⟩
  exact (join_reduct N).symm.trans (congrArg (join _) (unique _ ha.1))

end Silmaril.Logic.Lem.Development.Proofs
