module

public import Silmaril.Languages.Starlark.Frontend.Module.Defs
import all Silmaril.Languages.Starlark.Modules.Resolve.Defs

namespace Silmaril.Proofs.Languages.Starlark.Frontend.Module

open Silmaril.Languages.Starlark
open Frontend (TargetPattern)
open Frontend.Module (lowerTarget targetLayout)
open Modules.Resolve (resolveTarget)
open Lists.Iteration (LoopTarget)

private theorem resolveChildren (slot : String → Binding) (unsupported : Modules.Resolve.Error)
    (children : List TargetPattern)
    (checked : ∀ child ∈ children, resolveTarget slot unsupported (lowerTarget child) =
      .ok (targetLayout slot child)) :
    ((children.map lowerTarget).mapM (resolveTarget slot unsupported)) =
      .ok (children.map (targetLayout slot)) := by
  induction children with
  | nil => rfl
  | cons child rest ih =>
    simp only [List.map_cons, List.mapM_cons, checked child List.mem_cons_self,
      ih (fun item member => checked item (List.mem_cons_of_mem _ member))]
    rfl

public theorem resolveTarget_lowerTarget (slot : String → Binding) (unsupported : Modules.Resolve.Error)
    (pattern : TargetPattern) :
    resolveTarget slot unsupported (lowerTarget pattern) = .ok (targetLayout slot pattern) := by
  cases pattern with
  | name span name => rw [lowerTarget, targetLayout, resolveTarget.eq_1]; rfl
  | grouped span target =>
    simpa only [lowerTarget, targetLayout] using resolveTarget_lowerTarget slot unsupported target
  | tuple span children | list span children =>
    rw [lowerTarget, targetLayout]
    first | rw [resolveTarget.eq_3] | rw [resolveTarget.eq_2]
    all_goals
      rw [List.mapM_subtype (g := resolveTarget slot unsupported) (fun _ _ => rfl), List.unattach_attach]
      rw [resolveChildren slot unsupported children fun child present => by
        have := List.sizeOf_lt_of_mem present
        exact resolveTarget_lowerTarget slot unsupported child]
      rfl
termination_by sizeOf pattern
decreasing_by all_goals (simp_wf <;> omega)

end Silmaril.Proofs.Languages.Starlark.Frontend.Module
