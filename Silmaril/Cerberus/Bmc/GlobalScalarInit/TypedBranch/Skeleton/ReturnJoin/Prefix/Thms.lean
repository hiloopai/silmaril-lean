module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.ReturnJoin.Prefix.Defs
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.ReturnJoin.Prefix

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.ReturnJoin.Prefix

/-- From a source-selected primitive and a checked converter-local extension,
obtain the pinned return and satisfaction of the twelve installed prefix
roots in that same valuation. No extracted value is checked or assumed. -/
theorem of_selected (v : Valuation) (s : Slice) (e : Enumerator.Capture) (it : Enumerator.Iteration)
    (g : Projected.Execution) (a : Arithmetic) (selected : CatSource.Semantics.Selected v)
    (checked : check v s e it g 23 a = true) :
    let w := extend v 23 a
    linked s e it g = true ∧
      (∀ q ∈ s.slots, eval w s q.installed = some (.bool true)) ∧
      eval w s s.guard = some (.bool true) ∧
      eval w s s.original = some (.loadedInt (.specified 23)) :=
  replay v s e it g a selected checked

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.ReturnJoin.Prefix
