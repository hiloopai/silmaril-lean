module

public import Silmaril.SSA.HeapAccessible.Generators.Thms
public import Mathlib.CategoryTheory.Presentable.StrongGenerator

import Silmaril.Proofs.SSA.HeapAccessible.Presentable

@[expose] public section

namespace Silmaril.SSA.HeapAccessible

open _root_.SSA _root_.SSA.Nom HeapSlice CategoryTheory Limits
variable (A H : Type) [Nominal A H] [DecidableEq A] [Infinite A]

theorem probes_separate : (probes A H).IsSeparating :=
  Proofs.probes_separate A H

theorem strongGenerator : (probes A H).IsStrongGenerator :=
  Proofs.strongGenerator A H

theorem locallyFinitelyPresentable : IsLocallyFinitelyPresentable.{0} (Family A H) :=
  Proofs.locallyFinitelyPresentable A H

theorem finitelyAccessibleBase : IsFinitelyAccessibleCategory.{0} (Family A H) := by
  have := locallyFinitelyPresentable A H
  infer_instance

theorem accessibleBase : IsAccessibleCategory.{0} (Family A H) :=
  ⟨Cardinal.aleph0, Cardinal.fact_isRegular_aleph0, finitelyAccessibleBase A H⟩

end Silmaril.SSA.HeapAccessible
