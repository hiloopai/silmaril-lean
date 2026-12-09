module

public import Silmaril.Languages.Starlark.Functions.Expressions.Denotation.Defs
public import Silmaril.Languages.Starlark.Functions.Expressions.Operational.Defs
import Silmaril.Proofs.Languages.Starlark.Functions.Expressions.Agreement
import Silmaril.Proofs.Languages.Starlark.Functions.Expressions.Application

public section

namespace Silmaril.Languages.Starlark.Functions.Lowering

open Lists (State Outcome)

/-- Allocate the dictionary first, then evaluate and insert the ordered entries. -/
theorem denoteDict_order (program : Program) (available : List DeclarationId)
    (bodyMeaning : ClosureMeaning available) (state : State) (entries : List (Expr × Expr)) :
    let eval := denoteExprWith program available bodyMeaning
    denoteExprWith program available bodyMeaning (.dict entries) state =
      Outcome.resume (Lists.allocateDict [] state) fun receiver next =>
        Outcome.resume (denoteEntries receiver (entries.map fun (key, value) => (eval key, eval value)) next)
          fun _ => pure receiver :=
  Proofs.Languages.Starlark.Functions.Expressions.denote_dict program available bodyMeaning state entries

/-- Positional spread rules agree on the yielded values or error and exact state. -/
theorem expandsStar_iff_expandStar (state : State) (star : Option Lists.Value)
    (out : Outcome (List Lists.Value)) : ExpandsStar state star out ↔ expandStar star state = out :=
  Proofs.Languages.Starlark.Functions.Expressions.expandsStar_iff_expandStar state star out

/-- A zero-argument call enters only a checked closure. Both outcomes retain
reached effects and restore precisely the caller's slots and bindings. -/
theorem denoteNullary_closure (program : Program) (available : List DeclarationId)
    (body : ClosureMeaning available) (fn : Lists.Value) (caller entered : State)
    (plan : Prepared available)
    (ready : prepareExpanded program available ⟨[], []⟩ fn caller = .ok (.closure plan) entered) :
    denoteNullary program available body fn caller =
      match body plan entered with
      | .ok flow next => .ok (callValue flow) (restoreCaller caller next)
      | .error err next => .error err (restoreCaller caller next) := by
  simp only [denoteNullary, denoteDispatchUsing, ready]
  cases body plan entered <;> rfl

theorem invokesPrimitive_iff (program : Program) (s : State) (id : Lists.Builtin) (args : Actual)
    (out : Outcome Lists.Value) : InvokesPrimitive program s id args out ↔
      Builtins.CallableRender.invoke program id args s = out :=
  ⟨Proofs.Languages.Starlark.Functions.Expressions.primitive_eq,
    fun eq => eq ▸ Proofs.Languages.Starlark.Functions.Expressions.primitive_denote program s id args⟩

/-- Operational dispatch and executable dispatch give the same outcome. -/
theorem builtin_eq {program : Program} {available : List DeclarationId}
    {calls : ClosureRuns available} {bodyMeaning : ClosureMeaning available}
    (closureEq : ∀ plan state out, calls plan state out → bodyMeaning plan state = out)
    {s : State} {id : Lists.Builtin} {args : Actual} {out : Outcome Lists.Value}
    (ran : InvokesWith program available calls s id args out) :
    denoteBuiltinWith program available bodyMeaning id args s = out :=
  Proofs.Languages.Starlark.Functions.Expressions.builtin_eq closureEq ran

theorem builtin_denote {program : Program} {available : List DeclarationId}
    {calls : ClosureRuns available} {bodyMeaning : ClosureMeaning available}
    (closureComplete : ∀ plan state, calls plan state (bodyMeaning plan state))
    (s : State) (id : Lists.Builtin) (args : Actual) :
    InvokesWith program available calls s id args (denoteBuiltinWith program available bodyMeaning id args s) :=
  Proofs.Languages.Starlark.Functions.Expressions.builtin_denote closureComplete s id args

theorem expands_eq {state : State} {args : EvaluatedArguments} {out : Outcome Actual}
    (ran : Expands args state out) : args.expand state = out :=
  Proofs.Languages.Starlark.Functions.Expressions.expands_eq ran

/-- Soundness given exact agreement for each prepared closure invoked by the expression. -/
theorem denoteExprWith_eq_of_evaluates {program : Program} {available : List DeclarationId}
    {calls : ClosureRuns available} {bodyMeaning : ClosureMeaning available}
    {atomAllowed : Lists.Expr → Prop} {state : State} {expression : Expr} {out : Outcome Lists.Value}
    (closureEq : ∀ plan next result, calls plan next result → bodyMeaning plan next = result)
    (ran : EvaluatesWith program available calls atomAllowed state expression out) :
    denoteExprWith program available bodyMeaning expression state = out :=
  Proofs.Languages.Starlark.Functions.Expressions.denote_eq_of_evaluates closureEq ran

/-- Completeness when the atoms are admitted and each supplied closure denotation has a derivation. -/
theorem evaluatesWith_denote (program : Program) (available : List DeclarationId)
    (calls : ClosureRuns available) (bodyMeaning : ClosureMeaning available)
    (closureComplete : ∀ plan state, calls plan state (bodyMeaning plan state))
    {atomAllowed : Lists.Expr → Prop} {expression : Expr} (admitted : AdmittedWith atomAllowed expression)
    (state : State) :
    EvaluatesWith program available calls atomAllowed state expression
      (denoteExprWith program available bodyMeaning expression state) :=
  Proofs.Languages.Starlark.Functions.Expressions.evaluates_denote
    program available calls bodyMeaning closureComplete admitted state

/-- Ordered expression evaluation agrees on values or the first error and its state. -/
theorem denoteExprsWith_eq_of_evaluatesMany {program : Program} {available : List DeclarationId}
    {calls : ClosureRuns available} {bodyMeaning : ClosureMeaning available}
    {atomAllowed : Lists.Expr → Prop} {state : State} {expressions : List Expr}
    {out : Outcome (List Lists.Value)}
    (closureEq : ∀ plan next result, calls plan next result → bodyMeaning plan next = result)
    (ran : EvaluatesManyWith program available calls atomAllowed state expressions out) :
    expressions.mapM (denoteExprWith program available bodyMeaning) state = out :=
  Proofs.Languages.Starlark.Functions.Expressions.denote_eq_of_evaluatesMany closureEq ran

/-- Ordered expression evaluation has a derivation when its atoms and closure calls do. -/
theorem evaluatesManyWith_denote (program : Program) (available : List DeclarationId)
    (calls : ClosureRuns available) (bodyMeaning : ClosureMeaning available)
    (closureComplete : ∀ plan state, calls plan state (bodyMeaning plan state))
    {atomAllowed : Lists.Expr → Prop} (expressions : List Expr)
    (admitted : ∀ expression ∈ expressions, AdmittedWith atomAllowed expression) (state : State) :
    EvaluatesManyWith program available calls atomAllowed state expressions
      (expressions.mapM (denoteExprWith program available bodyMeaning) state) :=
  Proofs.Languages.Starlark.Functions.Expressions.evaluatesMany_denote
    program available calls bodyMeaning closureComplete expressions admitted state

/-- Embedding call-free operands as atoms preserves their old denotation. -/
theorem denote_atom_operands (program : Program) (available : List DeclarationId)
    (bodyMeaning : ClosureMeaning available) (operands : List Lists.Expr) (state : State) :
    (operands.map Expr.atom).mapM (denoteExprWith program available bodyMeaning) state =
      Lists.denote (operandList operands) state :=
  Proofs.Languages.Starlark.Functions.Expressions.denote_atom_operands program available bodyMeaning operands state

/-- Native body returns admit every call-free collection atom. -/
theorem admits_all_atoms (expression : Expr) : AdmittedWith (fun _ => True) expression :=
  Proofs.Languages.Starlark.Functions.Expressions.admits_all_atoms expression

end Silmaril.Languages.Starlark.Functions.Lowering
