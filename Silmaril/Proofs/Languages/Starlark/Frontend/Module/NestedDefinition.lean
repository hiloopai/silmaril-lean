module

public import Silmaril.Languages.Starlark.Frontend.Module.Defs
public import Silmaril.Languages.Starlark.Functions.Thms

public section

namespace Silmaril.Proofs.Languages.Starlark.Frontend.Module

open Silmaril.Languages.Starlark.Frontend
open Silmaril.Languages.Starlark.Frontend.Module

theorem normalizesNestedDefinition_iff (span : Span) (fn : LocatedFunction FunctionStmt)
    (out : Except Diagnostic LoweredBody) :
    NormalizesNestedDefinition fn out ↔ lowerBodyStmt span (.define fn) = out := by
  rw [lowerBodyStmt_define_eq]
  constructor
  · intro runs
    cases runs with
    | headerError header => simp [header, bind, Except.bind]
    | suiteError header body => simp [header, body, bind, Except.bind]
    | emit header body => simp [header, body, bind, Except.bind, pure, Except.pure]
  · intro eq
    cases header : lowerFunctionHeader fn with
    | error error =>
      simp [header, bind, Except.bind] at eq
      exact eq ▸ NormalizesNestedDefinition.headerError header
    | ok data =>
      obtain ⟨signature, calls⟩ := data
      cases body : (fn.body.mapM fun stmt => lowerBodyStmt stmt.span stmt.stmt) with
      | error error =>
        simp [header, body, bind, Except.bind] at eq
        exact eq ▸ NormalizesNestedDefinition.suiteError header body
      | ok suite =>
        simp [header, body, bind, Except.bind, pure, Except.pure] at eq
        exact eq ▸ NormalizesNestedDefinition.emit header body

open Silmaril.Languages.Starlark (Binding)
open Silmaril.Languages.Starlark.Functions
open Silmaril.Languages.Starlark.Lists (Outcome State)
open Silmaril.Languages.Starlark.Lists.Iteration (Flow)

theorem denoteNestedDefinition_iff (program : Program) (available : List DeclarationId)
    (state : State) (target : Binding) (id : DeclarationId) (out : Outcome Flow) :
    denoteBody program available (.define target id) state = out ↔
      ∃ defaults, ExecExprs program available state (defaultOperands program id) defaults ∧
        out = Outcome.resume defaults (define program target id) := by
  rw [← exec_iff_denoteBody]
  constructor
  · intro ran
    cases ran with
    | define operands => exact ⟨_, operands, rfl⟩
  · rintro ⟨_, operands, rfl⟩
    exact Exec.define operands

end Silmaril.Proofs.Languages.Starlark.Frontend.Module
