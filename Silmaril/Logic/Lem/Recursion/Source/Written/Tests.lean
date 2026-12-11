module

public import Silmaril.Logic.Lem.Recursion.Source.Written.Loop
import Silmaril.Proofs.Logic.Lem.Recursion.Source.Written.Examples
import Silmaril.Proofs.Logic.Lem.Recursion.Source.Written.Negative
import Silmaril.Proofs.Logic.Lem.Recursion.Source.Written.Loop
meta import Silmaril.Logic.Lem.Recursion.Source.Written.Examples

/-! # Nonempty installations and a typed group with no total interpretation -/

public section
namespace Silmaril.Logic.Lem.Recursion.Source.Written.Examples

theorem positive_trees : HasTrees positive := Proofs.positive_trees

theorem rejected : Loop.Rejected := Loop.Proofs.rejected

/-- Even changing the old model cannot validate the unconditional
target equations of the Boolean loop. -/
theorem no_targets {I : Core.TypeModel} (N : Core.Model (start.frag.sum Loop.sig.fragment)) :
    ¬ GroupTargets Loop.group N :=
  fun h => Loop.Proofs.impossible N (groupTargets_iff.mp h)

#guard [Surface.Target.hol, .isabelle].all fun t =>
  let run := fun text => Elaboration.linkSourcesWith (policy t) Core.TypeModel.unit (hooks t _) [("example.lem", text)]
  let client := positive ++ "\nassert p : relay [true; true]\nassert q : every [true; false]"
  ((run client).toOption.map fun d => d.development.claims.map (·.run)) == some [true, false] &&
    !(run (negative ++ "\ndeclare termination_argument loop = automatic")).isOk

end Silmaril.Logic.Lem.Recursion.Source.Written.Examples
