module

public import Silmaril.Languages.Starlark.Frontend.Module.Thms
public import Silmaril.Languages.Starlark.Functions.Lowering.Denotation.Thms

public section

namespace Silmaril.Proofs.Languages.Starlark.Frontend.ListDefaults

open Silmaril.Languages.Starlark Frontend Frontend.Module

theorem parameter_exact {parameter : LocatedParameter} {span : Span} {elements : List CallOperand}
    {lowered : List LoweredOperand} (present : parameter.defaultValue = some (.list span elements))
    (ran : elements.mapM lowerOperand = .ok lowered) :
    lowerParameter parameter = .ok (⟨parameter.name, some (.plain (.list (lowered.map LoweredOperand.expression)))⟩,
      lowered.flatMap LoweredOperand.applications) := by
  have loweredList : lowerOperand (.list span elements) = .ok
      ⟨.list (lowered.map LoweredOperand.expression), lowered.flatMap LoweredOperand.applications⟩ := by
    simp [lowerOperand_list, ran, bind, Except.bind, pure, Except.pure]
  exact lowerParameter_plain _ _ _ _ present (lowerPlacement_of_lowerOperand _ _ loweredList)

open Functions Lists Iteration in
theorem exec_exact (program : Program) (available : List DeclarationId) (target : Binding)
    (id : DeclarationId) (state : State) (out : Outcome Flow) (elements : List Lowering.Expr)
    (defaults : defaultOperands program id = [.list elements]) :
    Exec program available state (.define target id) out ↔
      Outcome.resume ((elements.mapM (Lowering.denoteExpr program available)) state)
        (fun values reached => Outcome.resume (Lists.allocate values reached)
          (fun value => define program target id [value])) = out := by
  rw [Lowering.exec_define_iff_denoteDefaults, defaults]
  have listExpr : Lowering.denoteExpr program available (.list elements) = fun s =>
      Outcome.resume ((elements.mapM (Lowering.denoteExpr program available)) s) Lists.allocate := by
    funext s
    rw [Lowering.denoteExpr, Lowering.denoteExprWith]
    rw [List.mapM_subtype (g := Lowering.denoteExpr program available) (fun _ _ => rfl), List.unattach_attach]
  simp only [List.mapM_cons, List.mapM_nil, listExpr]
  cases evaluated : (elements.mapM (Lowering.denoteExpr program available)) state with
  | error error reached => simp [bind, EStateM.bind, Outcome.resume, evaluated]
  | ok values reached =>
    cases allocated : Lists.allocate values reached <;>
      simp [bind, EStateM.bind, pure, EStateM.pure, Outcome.resume, evaluated, allocated]

end Silmaril.Proofs.Languages.Starlark.Frontend.ListDefaults
