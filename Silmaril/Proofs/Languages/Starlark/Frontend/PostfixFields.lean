module

public import Silmaril.Languages.Starlark.Frontend.Module.Thms
import Silmaril.Languages.Starlark.Lists.Thms
import all Silmaril.Languages.Starlark.Frontend.Defs
import all Silmaril.Languages.Starlark.Frontend.Module.Defs

public section

namespace Silmaril.Proofs.Languages.Starlark.Frontend.PostfixFields

open Silmaril.Languages.Starlark
open Frontend Functions Functions.Lowering
open Lists (Attribute State Outcome ScalarOp)

theorem parseFile_retains {identifiers : IdentifierProfile} {bytes : ByteArray}
    {commands : List LocatedFileCommand} (h : parseFileUtf8With identifiers bytes = .ok commands) :
    parseFileUtf8WithFields identifiers bytes = .ok commands := by
  cases scanned : lexUtf8With identifiers bytes with
  | error failure => simp [parseFileUtf8With, scanned, bind, Except.bind] at h
  | ok tokens =>
    change (lexUtf8With identifiers bytes >>= parseFileTokens identifiers) = .ok commands at h
    rw [scanned] at h
    change parseFileTokens identifiers tokens = .ok commands at h
    simp [parseFileUtf8WithFields, scanned, bind, Except.bind, parseFileFieldTokens, h]

theorem parse_retains {identifiers : IdentifierProfile} {bytes : ByteArray} {parsed : Module.ParsedModule}
    (h : Module.parseUtf8With identifiers bytes = .ok parsed) : Module.parseUtf8WithFields identifiers bytes = .ok parsed := by
  cases read : parseFileUtf8With identifiers bytes with
  | error failure => simp [Module.parseUtf8With, read, bind, Except.bind] at h
  | ok commands =>
    simpa [Module.parseUtf8WithFields, parseFile_retains read, bind, Except.bind] using
      (show Module.lowerCommands commands = .ok parsed by
        simpa [Module.parseUtf8With, read, bind, Except.bind] using h)

theorem run_retains {identifiers : IdentifierProfile} {bytes : ByteArray} {parsed : Module.ParsedModule}
    (h : Module.parseUtf8With identifiers bytes = .ok parsed) (resolve : Resolve.Profile) :
    Module.runUtf8WithFields identifiers bytes resolve = Module.runUtf8With identifiers bytes resolve := by
  rw [Module.runUtf8WithFields, Module.runUtf8With, parse_retains h, h]

theorem initializes_iff {identifiers : IdentifierProfile} {bytes : ByteArray} {parsed : Module.ParsedModule}
    (h : Module.parseUtf8WithFields identifiers bytes = .ok parsed) (out : Modules.Resolve.Result)
    (resolve : Resolve.Profile) :
    Modules.Resolve.InitializesWith resolve parsed.toCommands (fun _ => none) {} #[] out ↔
      Module.runUtf8WithFields identifiers bytes resolve = out.mapError Module.IntakeError.validation := by
  rw [Module.initializes_iff_run parsed out resolve, Module.runUtf8WithFields, h]
  change _ ↔ (parsed.run resolve).mapError Module.IntakeError.validation = out.mapError Module.IntakeError.validation
  cases parsed.run resolve <;> cases out <;> simp [Except.mapError]

theorem unbound_exact (name : String) (receiver : Lists.Value) (state : State)
    (ordinary : receiver.moduleAddress? = none) :
    (Attribute.unbound name).select [receiver] state = .error (.missingAttribute receiver name) state :=
  (Attribute.selects_iff_select _ _ _ _).mp (.missing ordinary (by cases receiver <;> rfl))

theorem field_call_frontier (program : Program) (available : List DeclarationId) (state : State)
    (name : String) (receiver : Expr) (positional : List Expr) (keywords : List (String × Expr))
    (star starStar : Option Expr) (out : Outcome Lists.Value)
    (missing : ∀ value next, denoteExpr program available receiver state = .ok value next →
      (Attribute.unbound name).select [value] next = .error (.missingAttribute value name) next) :
    ExecExpr program available state (.call (.scalarOp (.select (.unbound name)) [receiver]) positional keywords star starStar) out ↔
      Outcome.resume (denoteExpr program available receiver state)
        (fun value next => .error (.missingAttribute value name) next) = out := by
  let field := Expr.scalarOp (.select (.unbound name)) [receiver]
  have evalField : denoteExpr program available field state =
      Outcome.resume (denoteExpr program available receiver state)
        (fun value next => .error (.missingAttribute value name) next) := by
    apply (execExpr_iff_denoteExpr ..).mp
    apply (execExpr_scalarOp_iff_denoteExpr ..).mpr
    cases h : denoteExpr program available receiver state with
    | error => simp [List.mapM, List.mapM.loop, h, bind, EStateM.bind, Outcome.resume]
    | ok value next =>
      simp [List.mapM, List.mapM.loop, h, bind, EStateM.bind, pure, EStateM.pure,
        Outcome.resume, ScalarOp.apply, missing value next h]
  rw [execExpr_iff_denoteExpr]
  change denoteExpr program available (.call field positional keywords star starStar) state = out ↔ _
  rw [← evalField]
  have fault : ∃ error next, denoteExpr program available field state = .error error next := by
    rw [evalField]
    cases denoteExpr program available receiver state <;> exact ⟨_, _, rfl⟩
  obtain ⟨error, next, lookup⟩ := fault
  rw [lookup]
  change denoteExprWith program available _ (.call field positional keywords star starStar) state = _ ↔ _
  rw [denoteExprWith]
  change (denoteExpr program available field >>= _) state = _ ↔ _
  simp [bind, EStateM.bind, lookup]

end Silmaril.Proofs.Languages.Starlark.Frontend.PostfixFields
