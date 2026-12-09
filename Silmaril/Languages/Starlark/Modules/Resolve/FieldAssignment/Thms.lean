module

public import Silmaril.Languages.Starlark.Modules.Resolve.Defs
import Silmaril.Proofs.Languages.Starlark.Modules.Resolve.FieldAssignment

public section

namespace Silmaril.Languages.Starlark.Modules.Resolve

open Functions
open Functions.Lowering.Resolve (Context Profile)

/-- Neither the selector nor either operand introduces a lexical binding. -/
theorem fieldAssignment_bindsNothing (source : FieldAssignment CompExpr) :
    globalNames [.setField source] = [] ∧ (Statement.setField source).localNames = .ok [] :=
  ⟨rfl, rfl⟩

/-- The RHS produces the first lexical error and the receiver is not consulted. -/
theorem elaborateFieldAssignment_rhsError (context : Context) (source : FieldAssignment CompExpr)
    (initial : Program) (error : Error) (first : elaborateAssignmentRhs context source.rhs initial = .error error) :
    elaborateFieldAssignment context source initial = .error error := by
  simp [elaborateFieldAssignment, bind, StateT.bind, Except.bind, first]

/-- Receiver lexical errors are distinct from store refusal and are unchanged. -/
theorem elaborateFieldAssignment_receiverError (context : Context) (source : FieldAssignment CompExpr)
    (initial middle : Program) (rhs : Comprehensions.Expression) (reads : List Binding) (error : Error)
    (first : elaborateAssignmentRhs context source.rhs initial = .ok ((rhs, reads), middle))
    (second : elaborateAssignmentRhs context source.receiver middle = .error error) :
    elaborateFieldAssignment context source initial = .error error := by
  simp [elaborateFieldAssignment, bind, StateT.bind, Except.bind, first, second]

/-- The resolved statement preserves both operands and all locations; operand
reads and new declarations are threaded in plain-store order. -/
theorem elaborateFieldAssignment_ordered (context : Context) (source : FieldAssignment CompExpr)
    (initial middle final : Program) (rhs receiver : Comprehensions.Expression) (rhsReads receiverReads : List Binding)
    (first : elaborateAssignmentRhs context source.rhs initial = .ok ((rhs, rhsReads), middle))
    (second : elaborateAssignmentRhs context source.receiver middle = .ok ((receiver, receiverReads), final)) :
    elaborateFieldAssignment context source initial =
      .ok (⟨⟨source.site, rhs, receiver⟩, rhsReads ++ receiverReads⟩, final) :=
  Proofs.Languages.Starlark.Modules.Resolve.FieldAssignment.ordered
    context source initial middle final rhs receiver rhsReads receiverReads first second

/-- With emission disabled, a module with a top-level field store cannot
run any commands. Earlier lexical refusals are not displaced. -/
theorem fieldAssignment_moduleRejects (before suffix : List Command) (source : FieldAssignment CompExpr)
    (host : Catalog) (caller : Lists.State) (linked : Program) (profile : Profile)
    (disabled : profile.fieldStore = false) :
    let commands := before ++ .setField source :: suffix
    ∃ error, resolve commands linked profile = .error error ∧ runModule commands host caller linked profile = .error error :=
  Proofs.Languages.Starlark.Modules.Resolve.FieldAssignment.moduleRejects before suffix source host caller linked profile disabled

end Silmaril.Languages.Starlark.Modules.Resolve
