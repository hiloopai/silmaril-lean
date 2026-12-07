module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.ClockJoint.Defs
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.ClockJoint

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.ClockJoint

/-- Filling the previously unset CO clocks preserves every successful
indexed AST evaluation under the source-built interpretation. -/
theorem eval_preserved_of_build {n : Nat} {η : Cat.Env n} {e : V ≃ Fin n} {inv : Fin n → Fin n} {x : Extension}
    (built : build η e inv = some x) (clock : V → Int) (c : MemoryAssertions.Capture) (fuel term : Nat)
    (v : ExactRf.Semantics.Value) (value : ExactRf.Semantics.evalWith (algebra x) c fuel term = some v) :
    ExactRf.Semantics.evalWith (algebra (Mo.withClocks x clock)) c fuel term = some v :=
  evalOfBuild built clock c fuel term v value

/-- A single clock-extended source interpretation satisfies the selected
indexed roots, without a root-truth premise. Each slice keeps its own receipt. -/
theorem holds_of_source {n : Nat} {η : Cat.Env n} {e : V ≃ Fin n} {inv : Fin n → Fin n} {x : Extension}
    (built : build η e inv = some x) (source : Cat.RC11.OrdinaryChecks η) (clock : Fin n → Int) (s : Slices)
    (ok : check η e inv x clock s = true) : Holds s (Mo.withClocks x (clock ∘ e)) :=
  jointSource built source clock s ok

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.ClockJoint
