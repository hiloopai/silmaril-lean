module

public import Silmaril.Languages.Starlark.Functions.Operational.Defs
public import Silmaril.Languages.Starlark.Lists.GoSet.Union.Operational.Defs
public import Silmaril.Languages.Starlark.Lists.GoSet.Difference.Operational.Defs
public import Silmaril.Languages.Starlark.Lists.GoSet.Intersection.Operational.Defs
public import Silmaril.Languages.Starlark.Lists.GoSet.SymmetricDifference.Operational.Defs
import Silmaril.Proofs.Languages.Starlark.Functions.NamedAugment

public section

namespace Silmaril.Languages.Starlark.Functions

open Lists
open Lists.Iteration (Flow)

/-- The independent continuation rules agree on the entire reached outcome. -/
theorem finishesNameAugment_iff (named : Bool) (op : AugmentedOp) (target : Binding)
    (previous : Lists.Value) (rhs : Outcome Lists.Value) (out : Outcome Flow) :
    FinishesNameAugment named op target previous rhs out ↔ finishNameAugment named op target previous rhs = out :=
  Proofs.Languages.Starlark.Functions.finishesNameAugment_iff named op target previous rhs out

/-- A successful set `|=` appends one fresh mutable set, then does just the
lexical write. In particular, an owned slot can change its binding cell,
but neither operand's set cell is edited. -/
theorem nameUnion_success_iff (target : Binding) (left right : Address) (reached final : State) :
    finishNameAugment true .bitOr target (.set left) (.ok (.set right) reached) = .ok .next final ↔
      ∃ members, GoSet.PlansUnion reached.heap left (some (.set right)) (.ok members) ∧
        final = ({ reached with heap := reached.heap.push ⟨.set members, false⟩ } : State).write
          target (.set reached.heap.size) :=
  Proofs.Languages.Starlark.Functions.nameUnion_success_iff target left right reached final

/-- A refused set union never writes the target or rolls back RHS effects. -/
theorem nameUnion_error_keeps_reached {target : Binding} {left right : Address} {reached final : State}
    {error : Error} (failed : finishNameAugment true .bitOr target (.set left) (.ok (.set right) reached) =
      .error error final) : final = reached :=
  Proofs.Languages.Starlark.Functions.nameUnion_error_keeps_reached failed

/-- A successful set `-=` writes just the lexical target after appending
one fresh mutable difference, never editing either operand cell. -/
theorem nameDifference_success_iff (target : Binding) (left right : Address) (reached final : State) :
    finishNameAugment true .sub target (.set left) (.ok (.set right) reached) = .ok .next final ↔
      ∃ members, GoSet.PlansDifference reached.heap left (.set right) (.ok members) ∧
        final = ({ reached with heap := reached.heap.push ⟨.set members, false⟩ } : State).write
          target (.set reached.heap.size) :=
  Proofs.Languages.Starlark.Functions.nameDifference_success_iff target left right reached final

/-- A refused set difference does not store or roll back RHS effects. -/
theorem nameDifference_error_keeps_reached {target : Binding} {left right : Address} {reached final : State}
    {error : Error} (failed : finishNameAugment true .sub target (.set left) (.ok (.set right) reached) =
      .error error final) : final = reached :=
  Proofs.Languages.Starlark.Functions.nameDifference_error_keeps_reached failed

/-- A successful set `&=` appends one fresh mutable intersection and then
writes just the lexical target. Neither operand cell is edited. -/
theorem nameIntersection_success_iff (target : Binding) (left right : Address) (reached final : State) :
    finishNameAugment true .bitAnd target (.set left) (.ok (.set right) reached) = .ok .next final ↔
      ∃ members, GoSet.PlansIntersection reached.heap left (.set right) (.ok members) ∧
        final = ({ reached with heap := reached.heap.push ⟨.set members, false⟩ } : State).write
          target (.set reached.heap.size) :=
  Proofs.Languages.Starlark.Functions.nameIntersection_success_iff target left right reached final

/-- A refused set intersection performs no store and preserves RHS effects. -/
theorem nameIntersection_error_keeps_reached {target : Binding} {left right : Address} {reached final : State}
    {error : Error} (failed : finishNameAugment true .bitAnd target (.set left) (.ok (.set right) reached) =
      .error error final) : final = reached :=
  Proofs.Languages.Starlark.Functions.nameIntersection_error_keeps_reached failed

/-- A successful set `^=` appends one fresh mutable symmetric difference
and then writes just the lexical target, leaving both operand cells intact. -/
theorem nameSymmetricDifference_success_iff (target : Binding) (left right : Address) (reached final : State) :
    finishNameAugment true .bitXor target (.set left) (.ok (.set right) reached) = .ok .next final ↔
      ∃ members, GoSet.PlansSymmetricDifference reached.heap left (.set right) (.ok members) ∧
        final = ({ reached with heap := reached.heap.push ⟨.set members, false⟩ } : State).write
          target (.set reached.heap.size) :=
  Proofs.Languages.Starlark.Functions.nameSymmetricDifference_success_iff target left right reached final

/-- A refused set symmetric difference performs no store and preserves RHS effects. -/
theorem nameSymmetricDifference_error_keeps_reached {target : Binding} {left right : Address} {reached final : State}
    {error : Error} (failed : finishNameAugment true .bitXor target (.set left) (.ok (.set right) reached) =
      .error error final) : final = reached :=
  Proofs.Languages.Starlark.Functions.nameSymmetricDifference_error_keeps_reached failed

end Silmaril.Languages.Starlark.Functions
