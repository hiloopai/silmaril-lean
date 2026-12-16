module

public import Silmaril.SSA.HeapAccessible.Algebras.Defs

import Silmaril.Proofs.SSA.HeapAccessible.Algebras

@[expose] public section

namespace Silmaril.SSA.HeapAccessible

open _root_.SSA _root_.SSA.Nom HeapSlice CategoryTheory Limits
open HeapLocal HeapLocal.Algebra
variable (A H : Type) [DecidableEq A] [Infinite A] [NomSepAlg A H] [Store A H] (b : Bool)

theorem forgetFinitary : (Algebra.forget A H b).IsFinitelyAccessible.{0} :=
  Proofs.forgetFinitary A H b

theorem freeProbe_presentable (s : Shape A H) : IsFinitelyPresentable.{0} (Free b (probe s)) :=
  Proofs.freeProbe_presentable A H b s

theorem freeProbes_separate : (freeProbes A H b).IsSeparating :=
  Proofs.freeProbes_separate A H b

theorem algebraGenerator : (freeProbes A H b).IsStrongGenerator :=
  Proofs.algebraGenerator A H b

theorem locallyFinitelyPresentableAlgebras : IsLocallyFinitelyPresentable.{0} (Alg A H b) :=
  Proofs.locallyFinitelyPresentableAlgebras A H b

theorem finitelyAccessibleAlgebras : IsFinitelyAccessibleCategory.{0} (Alg A H b) := by
  have := locallyFinitelyPresentableAlgebras A H b
  infer_instance

end Silmaril.SSA.HeapAccessible
