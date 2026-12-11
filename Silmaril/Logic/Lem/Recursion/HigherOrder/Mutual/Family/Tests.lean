module

import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Family.Qualified
import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Family.Swap.Thms
import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Qualified.Routes.File

/-! # Permutations and projections on two checked recursive declarations -/

namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual
open Core

namespace Qualified.Routes
variable (isa : Bool)

example : letI := (previous isa).types
    ClosedTargets (Family.sides orders.instances (origin isa).bodies) (development isa).world.runtime :=
  (orders.family_targets_iff _ _).mpr (targets isa)

example : letI := (previous isa).types
    (orders.familySolution (implementation isa).runtime).model =
      (development isa).world.runtime.reduct Hom.right := rfl

example (δ : TyEnv 2) : letI := (previous isa).types
    (orders.pointwise (orders.familySolution (implementation isa).runtime) δ).eval = answer δ :=
  letI := (previous isa).types
  Solution.independent _ ((implementation isa).runtime δ)

end Qualified.Routes

namespace Family.Swap

example (isa : Bool) : ¬ Function.Surjective (table (D := (previous isa).types) exports.instances) := by
  obtain ⟨t, _, missing⟩ := inconsistent_choices isa (start isa).runtime rfl rfl
  exact fun onto => missing (onto t)

end Family.Swap
end Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual
