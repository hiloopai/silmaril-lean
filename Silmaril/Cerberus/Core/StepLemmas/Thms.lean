module

public import Silmaril.Cerberus.Core.StepLemmas.Defs
import Silmaril.Cerberus.Core.Interleave.Defs

public section
namespace Silmaril.Cerberus.Core.Dynamics

variable (file : Program) (labels : Labels) (m : Mem.Concrete.State) (v : Val) (xs : List Access)

/-- Return through an access annotation. The caller inherits every access
in order, even when its own continuation starts with another annotation. -/
theorem step_annotated_return (own : Labels) (k : List Frame) :
    Step file labels ⟨.value v, .annotations xs :: .procedureReturn own :: k, m⟩ .tau
      ⟨.value v, .annotations xs :: k, m⟩ := by
  apply step_of_next (by intro o h; cases h)
  simp [request, requestAux, awaitsScheduling]

/-- Adjacent access frames combine in stack order in a separate step. -/
theorem step_merge_annotations (ys : List Access) (k : List Frame) :
    Step file labels ⟨.value v, .annotations xs :: .annotations ys :: k, m⟩ .tau
      ⟨.value v, .annotations (xs ++ ys) :: k, m⟩ := by
  apply step_of_next (by intro o h; cases h)
  simp only [request, Interleave.requestAux_value_merge]

/-- With only the final access frame left, the next label records the
actual Core outcome. The transition empties the stack and preserves memory. -/
theorem step_terminal_annotations :
    Step file labels ⟨.value v, [.annotations xs], m⟩ (.terminal (.defined v))
      ⟨.halt (.defined v), [], m⟩ := by
  apply Step.respond (by intro o h; cases h)
  simp only [request, Interleave.requestAux_value_annotations]
  exact Respond.end_

end Silmaril.Cerberus.Core.Dynamics
