module

public import Silmaril.Calculi.MLIRSSA.Ordered.Thms
public import Silmaril.Calculi.SSABridge.Relational.Thms

public section

namespace Silmaril.MLIRSSA.Ordered.Proofs

open Silmaril.Calculi.SSABridge
open Silmaril.SSA.RVSDG (Dialect)

variable {V : Type} {D : Dialect.{0,0} V PUnit} (M : Model D) {g : Scope V} {b : Row V}

theorem interp_iff (c d : Block D g b) :
    (interpretation M).interp (lower c) = (interpretation M).interp (lower d) ↔ run M c = run M d := by
  erw [SSA.Interp.interp_pure, SSA.Interp.interp_pure, ← Ordered.satisfaction]
  refine ⟨fun h => ?_, congrArg _⟩
  apply CategoryTheory.ConcreteCategory.hom_ext
  intro x
  exact Set.singleton_injective (congrFun h x)

theorem returns (c : Block D g b) (env : Env M g) (s : M.State)
    (l : Nat) (v : Isotope.Value (Relational.Atom (interpretation M))) :
    Isotope.LambdaSSA.Semantics.Region.Eval (Relational.step (interpretation M))
      (Isotope.Morphism.SSAIter.envOfBound (Relational.environment (interpretation M) [frame g]
        (.unit, (env, s)))) (toRegion (lower c)) () l v () ↔
      l = 0 ∧ Relational.pack (interpretation M) (outcome b) (encode (run M c env s)) = v := by
  erw [Relational.region_iff, SSA.Interp.interp_pure, ← eval_lower]
  change (l = 0 ∧ ∃ y, y = eval M (lower c) env s ∧ _ = v) ↔ _
  simp only [exists_eq_left]

end Silmaril.MLIRSSA.Ordered.Proofs
