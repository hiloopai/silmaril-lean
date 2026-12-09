module

public import Silmaril.Languages.Starlark.Frontend.Module.Defs
public import Silmaril.Languages.Starlark.Functions.Lowering.Denotation.Thms

public section

namespace Silmaril.Proofs.Languages.Starlark.Frontend.Module

open Silmaril.Languages.Starlark
open Silmaril.Languages.Starlark.Frontend
open Silmaril.Languages.Starlark.Frontend.Module
open Functions.Lowering

theorem dictionaryDisplay_agrees (span : Span) (entries : List (CallOperand × CallOperand))
    (lowered : List (LoweredOperand × LoweredOperand))
    (lowering : (entries.mapM fun (key, value) => do
      return (← lowerOperand key, ← lowerOperand value)) = .ok lowered)
    (context : Resolve.Context) (codes : List (Functions.Lowering.Expr × Functions.Lowering.Expr))
    (before after : List Binding)
    (resolved : ((lowered.mapM fun (pair : LoweredOperand × LoweredOperand) => do
      return (← Resolve.resolveExpr context pair.1.expression,
        ← Resolve.resolveExpr context pair.2.expression)) before) = .ok (codes, after))
    (program : Functions.Program) (available : List Functions.DeclarationId)
    (admitted : Admitted (.dict codes)) (state : Lists.State) (out : Lists.Outcome Lists.Value) :
    let source := Resolve.SourceExpr.dict (lowered.map fun (key, value) => (key.expression, value.expression))
    let eval := denoteExpr program available
    lowerOperand (.dict span entries) = .ok
        ⟨source, lowered.flatMap fun (key, value) => key.applications ++ value.applications⟩ ∧
      Resolve.resolveExpr context source before = .ok (.dict codes, after) ∧
      (Evaluates program available state (.dict codes) out ↔
        (Lists.Outcome.resume (Lists.allocateDict [] state) fun receiver next =>
          Lists.Outcome.resume (denoteEntries receiver (codes.map fun (key, value) => (eval key, eval value)) next)
            fun _ => pure receiver) = out) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [lowerOperand_dict, lowering]
    rfl
  · rw [Resolve.resolveExpr]
    let resolveEntry := fun (pair : Resolve.SourceExpr × Resolve.SourceExpr) => do
      return (← Resolve.resolveExpr context pair.1, ← Resolve.resolveExpr context pair.2)
    rw [List.mapM_subtype (g := resolveEntry) (by rintro ⟨_, _⟩ _; rfl), List.unattach_attach, List.mapM_map]
    simp only [resolveEntry, Function.comp_def, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure]
    simp only [bind, pure] at resolved
    rw [resolved]
  · rw [evaluates_iff_denoteExpr _ _ admitted, denoteExpr, denoteDict_order]

end Silmaril.Proofs.Languages.Starlark.Frontend.Module
