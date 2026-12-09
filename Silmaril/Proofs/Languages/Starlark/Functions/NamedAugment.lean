module

public import Silmaril.Languages.Starlark.Functions.Operational.Defs
import Silmaril.Languages.Starlark.Lists.GoSet.Union.Thms
import Silmaril.Languages.Starlark.Lists.GoSet.Difference.Thms
import Silmaril.Languages.Starlark.Lists.GoSet.Intersection.Thms
import Silmaril.Languages.Starlark.Lists.GoSet.SymmetricDifference.Thms

public section

namespace Silmaril.Proofs.Languages.Starlark.Functions

open Silmaril.Languages.Starlark (Binding AugmentedOp)
open Silmaril.Languages.Starlark.Functions
open Silmaril.Languages.Starlark.Lists
open Silmaril.Languages.Starlark.Lists.Iteration (Flow)

theorem finishesNameAugment_iff (named : Bool) (op : AugmentedOp) (target : Binding)
    (previous : Value) (rhs : Outcome Value) (out : Outcome Flow) :
    FinishesNameAugment named op target previous rhs out ↔ finishNameAugment named op target previous rhs = out := by
  constructor
  · intro ran
    cases ran with
    | rhsFault => rfl
    | ordinary dispatch => simp only [finishNameAugment, Outcome.resume, dispatch]
    | union dispatch ran =>
      simp only [finishNameAugment, dispatch, Outcome.resume, (GoSet.unions_iff ..).mp ran]
    | difference dispatch ran =>
      simp only [finishNameAugment, dispatch, Outcome.resume, (GoSet.differences_iff ..).mp ran]
    | intersection dispatch ran =>
      simp only [finishNameAugment, dispatch, Outcome.resume, (GoSet.intersections_iff ..).mp ran]
    | symmetricDifference dispatch ran =>
      simp only [finishNameAugment, dispatch, Outcome.resume, (GoSet.symmetricDifferences_iff ..).mp ran]
  · intro eq
    subst out
    cases rhs with
    | error => exact .rhsFault
    | ok value state =>
      cases dispatch : namedSetOperation named op previous value with
      | none => simpa only [finishNameAugment, Outcome.resume, dispatch] using
          (FinishesNameAugment.ordinary (target := target) (state := state) dispatch)
      | some operation =>
        cases operation with
        | union left right => simpa only [finishNameAugment, dispatch, Outcome.resume] using
            (FinishesNameAugment.union (target := target) dispatch ((GoSet.unions_iff state left _ _).mpr rfl))
        | difference left right => simpa only [finishNameAugment, dispatch, Outcome.resume] using
            (FinishesNameAugment.difference (target := target) dispatch ((GoSet.differences_iff state left _ _).mpr rfl))
        | intersection left right => simpa only [finishNameAugment, dispatch, Outcome.resume] using
            (FinishesNameAugment.intersection (target := target) dispatch ((GoSet.intersections_iff state left _ _).mpr rfl))
        | symmetricDifference left right => simpa only [finishNameAugment, dispatch, Outcome.resume] using
            (FinishesNameAugment.symmetricDifference (target := target) dispatch
              ((GoSet.symmetricDifferences_iff state left _ _).mpr rfl))

theorem nameUnion_success_iff (target : Binding) (left right : Address) (reached final : State) :
    finishNameAugment true .bitOr target (.set left) (.ok (.set right) reached) = .ok .next final ↔
      ∃ members, GoSet.PlansUnion reached.heap left (some (.set right)) (.ok members) ∧
        final = ({ reached with heap := reached.heap.push ⟨.set members, false⟩ } : State).write
          target (.set reached.heap.size) := by
  simp only [finishNameAugment, Outcome.resume, namedSetOperation, GoSet.unionAt, GoSet.plansUnion_iff]
  cases GoSet.planUnion reached.heap left (some (.set right)) with
  | error => simp
  | ok => simp [eq_comm]

theorem nameUnion_error_keeps_reached {target : Binding} {left right : Address} {reached final : State}
    {error : Error} (failed : finishNameAugment true .bitOr target (.set left) (.ok (.set right) reached) =
      .error error final) : final = reached := by
  cases plan : GoSet.planUnion reached.heap left (some (.set right)) <;>
    simp [finishNameAugment, Outcome.resume, namedSetOperation, GoSet.unionAt, plan] at failed
  exact failed.2.symm

theorem nameDifference_success_iff (target : Binding) (left right : Address) (reached final : State) :
    finishNameAugment true .sub target (.set left) (.ok (.set right) reached) = .ok .next final ↔
      ∃ members, GoSet.PlansDifference reached.heap left (.set right) (.ok members) ∧
        final = ({ reached with heap := reached.heap.push ⟨.set members, false⟩ } : State).write
          target (.set reached.heap.size) := by
  simp only [finishNameAugment, Outcome.resume, namedSetOperation, GoSet.differenceAt, GoSet.plansDifference_iff]
  cases GoSet.planDifference reached.heap left (.set right) with
  | error => simp
  | ok => simp [eq_comm]

theorem nameDifference_error_keeps_reached {target : Binding} {left right : Address} {reached final : State}
    {error : Error} (failed : finishNameAugment true .sub target (.set left) (.ok (.set right) reached) =
      .error error final) : final = reached := by
  cases plan : GoSet.planDifference reached.heap left (.set right) <;>
    simp [finishNameAugment, Outcome.resume, namedSetOperation, GoSet.differenceAt, plan] at failed
  exact failed.2.symm

theorem nameIntersection_success_iff (target : Binding) (left right : Address) (reached final : State) :
    finishNameAugment true .bitAnd target (.set left) (.ok (.set right) reached) = .ok .next final ↔
      ∃ members, GoSet.PlansIntersection reached.heap left (.set right) (.ok members) ∧
        final = ({ reached with heap := reached.heap.push ⟨.set members, false⟩ } : State).write
          target (.set reached.heap.size) := by
  simp only [finishNameAugment, Outcome.resume, namedSetOperation, GoSet.intersectionAt, GoSet.plansIntersection_iff]
  cases GoSet.planIntersection reached.heap left (.set right) with
  | error => simp
  | ok => simp [eq_comm]

theorem nameIntersection_error_keeps_reached {target : Binding} {left right : Address} {reached final : State}
    {error : Error} (failed : finishNameAugment true .bitAnd target (.set left) (.ok (.set right) reached) =
      .error error final) : final = reached := by
  cases plan : GoSet.planIntersection reached.heap left (.set right) <;>
    simp [finishNameAugment, Outcome.resume, namedSetOperation, GoSet.intersectionAt, plan] at failed
  exact failed.2.symm

theorem nameSymmetricDifference_success_iff (target : Binding) (left right : Address) (reached final : State) :
    finishNameAugment true .bitXor target (.set left) (.ok (.set right) reached) = .ok .next final ↔
      ∃ members, GoSet.PlansSymmetricDifference reached.heap left (.set right) (.ok members) ∧
        final = ({ reached with heap := reached.heap.push ⟨.set members, false⟩ } : State).write
          target (.set reached.heap.size) := by
  simp only [finishNameAugment, Outcome.resume, namedSetOperation, GoSet.symmetricDifferenceAt,
    GoSet.plansSymmetricDifference_iff]
  cases GoSet.planSymmetricDifference reached.heap left (.set right) with
  | error => simp
  | ok => simp [eq_comm]

theorem nameSymmetricDifference_error_keeps_reached {target : Binding} {left right : Address} {reached final : State}
    {error : Error} (failed : finishNameAugment true .bitXor target (.set left) (.ok (.set right) reached) =
      .error error final) : final = reached := by
  cases plan : GoSet.planSymmetricDifference reached.heap left (.set right) <;>
    simp [finishNameAugment, Outcome.resume, namedSetOperation, GoSet.symmetricDifferenceAt, plan] at failed
  exact failed.2.symm

end Silmaril.Proofs.Languages.Starlark.Functions
