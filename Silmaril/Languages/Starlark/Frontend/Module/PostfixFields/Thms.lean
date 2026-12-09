module

public import Silmaril.Languages.Starlark.Frontend.Module.Thms
import Silmaril.Proofs.Languages.Starlark.Frontend.PostfixFields

public section

namespace Silmaril.Languages.Starlark.Frontend.Module

open Functions Functions.Lowering
open Lists (Attribute State Outcome)

/-- The opt-in preserves every accepted located command, including its postfix spans. -/
theorem parseFileUtf8WithFields_retains {identifiers : IdentifierProfile} {bytes : ByteArray}
    {commands : List LocatedFileCommand} (h : parseFileUtf8With identifiers bytes = .ok commands) :
    parseFileUtf8WithFields identifiers bytes = .ok commands :=
  Proofs.Languages.Starlark.Frontend.PostfixFields.parseFile_retains h

theorem parseUtf8WithFields_retains {identifiers : IdentifierProfile} {bytes : ByteArray}
    {parsed : ParsedModule} (h : parseUtf8With identifiers bytes = .ok parsed) :
    parseUtf8WithFields identifiers bytes = .ok parsed :=
  Proofs.Languages.Starlark.Frontend.PostfixFields.parse_retains h

/-- The same resolver and evaluator produce identical results and residual state on shared syntax. -/
theorem runUtf8WithFields_retains {identifiers : IdentifierProfile} {bytes : ByteArray}
    {parsed : ParsedModule} (h : parseUtf8With identifiers bytes = .ok parsed) (resolve : Resolve.Profile := {}) :
    runUtf8WithFields identifiers bytes resolve = runUtf8With identifiers bytes resolve :=
  Proofs.Languages.Starlark.Frontend.PostfixFields.run_retains h resolve

/-- The normal initialization judgment gives the full result of opt-in text intake. -/
theorem initializes_iff_runUtf8WithFields {identifiers : IdentifierProfile} {bytes : ByteArray} {parsed : ParsedModule}
    (h : parseUtf8WithFields identifiers bytes = .ok parsed) (out : Modules.Resolve.Result)
    (resolve : Resolve.Profile := {}) :
    Modules.Resolve.InitializesWith resolve parsed.toCommands (fun _ => none) {} #[] out ↔
      runUtf8WithFields identifiers bytes resolve = out.mapError IntakeError.validation :=
  Proofs.Languages.Starlark.Frontend.PostfixFields.initializes_iff h out resolve

/-- An unbound selector on a non-module value fails without a heap read. -/
theorem unboundField_exact (name : String) (receiver : Lists.Value) (state : State)
    (ordinary : receiver.moduleAddress? = none) :
    (Attribute.unbound name).select [receiver] state = .error (.missingAttribute receiver name) state :=
  Proofs.Languages.Starlark.Frontend.PostfixFields.unbound_exact name receiver state ordinary

/-- Evaluate the receiver once. The reached failure and state come from either
that receiver or lookup; no call operand or expansion is reached. -/
theorem unboundFieldCall_iff (program : Program) (available : List DeclarationId) (state : State)
    (name : String) (receiver : Lowering.Expr) (positional : List Lowering.Expr)
    (keywords : List (String × Lowering.Expr)) (star starStar : Option Lowering.Expr) (out : Outcome Lists.Value)
    (missing : ∀ value next, denoteExpr program available receiver state = .ok value next →
      (Attribute.unbound name).select [value] next = .error (.missingAttribute value name) next) :
    ExecExpr program available state
      (.call (.scalarOp (.select (.unbound name)) [receiver]) positional keywords star starStar) out ↔
      Outcome.resume (denoteExpr program available receiver state)
        (fun value next => .error (.missingAttribute value name) next) = out :=
  Proofs.Languages.Starlark.Frontend.PostfixFields.field_call_frontier
    program available state name receiver positional keywords star starStar out missing

end Silmaril.Languages.Starlark.Frontend.Module
