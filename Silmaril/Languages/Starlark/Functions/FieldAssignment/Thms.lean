module

public import Silmaril.Languages.Starlark.Functions.Thms
public import Silmaril.Languages.Starlark.Functions.Comprehensions.Expression.Defs
import Silmaril.Proofs.Languages.Starlark.Functions.Builtins.HostObject.Store
import Silmaril.Proofs.Languages.Starlark.Functions.FieldAssignment

public section

namespace Silmaril.Languages.Starlark.Functions.FieldAssignment

open Lists
open Modules.Resolve (FieldAssignmentSite)
open Builtins.HostObject.Store (check write)

/-- Rejected dispatch leaves the already reached state unchanged. -/
theorem write_error_state (state after : State) (receiver : Lists.Value) (name : String)
    (value : Lists.Value) (error : Lists.Error) (ran : write receiver name value state = .error error after) :
    after = state :=
  Proofs.Languages.Starlark.Functions.Builtins.HostObject.Store.write_error_state state after receiver name value error ran

/-- Accepted dispatch installs the selected value at the live address (thus
visible through aliases). It keeps all other fields and all other cells. -/
theorem write_live (state : State) (address : Lists.Address) (kind : HostObjectKind) (frozen : Bool)
    (fields updated : List (String × Lists.Value)) (name : String) (value : Lists.Value)
    (live : state.heap[address]? = some ⟨.hostObject kind fields, frozen⟩)
    (accepted : check kind frozen fields name value = .ok updated) :
    let after := { state with heap := state.heap.setIfInBounds address ⟨.hostObject kind updated, frozen⟩ }
    write (.moduleObj address) name value state = .ok () after ∧
    after.heap.objectAttr address name = .ok value ∧
    (∀ other, name ≠ other →
      updated.find? (fun entry => entry.1 == other) = fields.find? (fun entry => entry.1 == other)) ∧
    (∀ other : Lists.Address, other ≠ address → after.heap[other]? = state.heap[other]?) :=
  Proofs.Languages.Starlark.Functions.Builtins.HostObject.Store.write_live
    state address kind frozen fields updated name value live accepted

/-- A frozen live object rejects before name classification, with no write. -/
theorem check_frozen (kind : HostObjectKind) (fields : List (String × Lists.Value))
    (name : String) (value : Lists.Value) : check kind true fields name value = .error (.fieldStoreFrozen kind) := rfl

/-- Both success and failure retire the private operand bindings. -/
theorem stagedScope (program : Program) (available : List DeclarationId) (site : FieldAssignmentSite)
    (receiver rhs : Comprehensions.Expression) (stages : Comprehensions.ExpressionStages) (caller : State) :
    let code := Comprehensions.setFieldCode site receiver rhs stages
    let after := Lists.Iteration.finishState (denoteBody program available code caller)
    after.slots = caller.slots ∧ after.bindings = caller.bindings :=
  Proofs.Languages.Starlark.Functions.FieldAssignment.stagedScope program available site receiver rhs stages caller

end Silmaril.Languages.Starlark.Functions.FieldAssignment
