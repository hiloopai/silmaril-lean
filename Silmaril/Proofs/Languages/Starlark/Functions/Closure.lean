module

public import Silmaril.Languages.Starlark.Functions.Closure.Defs
public import Silmaril.Languages.Starlark.Functions.Thms
public import Silmaril.Languages.Starlark.Functions.Expressions.Thms
public import Silmaril.Languages.Starlark.Functions.Comprehensions.Expression.Defs

public section

namespace Silmaril.Proofs.Languages.Starlark.Functions

open Silmaril.Languages.Starlark
open Functions Lists Iteration Comprehensions

theorem createsClosure_iff (program : Program) (id : DeclarationId) (defaults : List Lists.Value)
    (state : State) (out : Outcome Lists.Value) :
    CreatesClosure program id defaults state out ↔ createClosure program id defaults state = out := by
  constructor
  · intro h
    cases h <;> simp [createClosure, *]
  · rintro rfl
    cases found : program[id]? with
    | none => simpa [createClosure, found] using (CreatesClosure.missing (defaults := defaults) (state := state) found)
    | some declaration =>
      cases captured : declaration.free.mapM (captureName state) with
      | error error => simpa [createClosure, found, captured] using (CreatesClosure.badCapture (defaults := defaults) found captured)
      | ok captures => simpa [createClosure, found, captured] using (CreatesClosure.fresh (defaults := defaults) found captured)

private theorem operands_iff (program : Program) (available : List DeclarationId) (state : State)
    (expressions : List Lowering.Expr) (out : Outcome (List Lists.Value)) :
    ExecExprs program available state expressions out ↔
      expressions.mapM (Lowering.denoteExprWith program available
        (fun plan next => denoteBody program (withoutDeclaration available plan.id) plan.body next)) state = out := by
  constructor
  · intro exec
    cases exec with
    | evaluatesMany called ran =>
      exact Lowering.denoteExprsWith_eq_of_evaluatesMany
        (fun plan next result fact => (exec_iff_denoteBody _ _ _ _ _).mp (called plan next result fact)) ran
  · rintro rfl
    let meaning : Lowering.ClosureMeaning available := fun plan next =>
      denoteBody program (withoutDeclaration available plan.id) plan.body next
    let calls : Lowering.ClosureRuns available := fun plan next out => meaning plan next = out
    exact .evaluatesMany (calls := calls) (fun _ _ _ h => (exec_iff_denoteBody _ _ _ _ _).mpr h)
      (Lowering.evaluatesManyWith_denote program available calls meaning (fun _ _ => rfl) expressions
        (fun expr _ => Lowering.admits_all_atoms expr) state)

theorem closureExpression_iff (program : Program) (available : List DeclarationId)
    (target : Binding) (id : DeclarationId) (state : State) (out : Outcome Flow) :
    denoteBody program available ((.closure id : Expression).body target) state = out ↔
      ∃ defaults, ExecExprs program available state (defaultOperands program id) defaults ∧
        out = completeCall state (some target) (Outcome.resume defaults fun values reached =>
          Outcome.resume (createClosure program id values reached) fun value next =>
            denoteBody program available (returnSaved expressionSlot) (next.write expressionSlot value)) := by
  let eval := fun expr => Lowering.denoteExprWith program available
    (fun plan next => denoteBody program (withoutDeclaration available plan.id) plan.body next) expr
  have equation : denoteBody program available ((.closure id : Expression).body target) state =
      completeCall state (some target) (Outcome.resume ((defaultOperands program id).mapM eval state)
        fun values reached =>
        Outcome.resume (createClosure program id values reached) fun value next =>
          denoteBody program available (returnSaved expressionSlot) (next.write expressionSlot value)) := by
    rw [Expression.body, Expression.compile.eq_def directStages (.closure id), denoteBody]
    change completeCall state (some target) (denoteBody program available
      (.seq (.define expressionSlot id) (returnSaved expressionSlot)) state) = _
    rw [denoteBody.eq_def _ _ (.seq _ _)]
    change completeCall state (some target) (Outcome.resume
      (denoteBody program available (.define expressionSlot id) state) fun
        | .next => denoteBody program available (returnSaved expressionSlot)
        | signal => pure signal) = _
    rw [denoteBody.eq_def _ _ (.define _ _)]
    change completeCall state (some target) (Outcome.resume
      (Outcome.resume ((defaultOperands program id).mapM eval state) (define program expressionSlot id)) fun
        | .next => denoteBody program available (returnSaved expressionSlot)
        | signal => pure signal) = _
    cases reached : (defaultOperands program id).mapM eval state with
    | error error after => rfl
    | ok values after =>
      simp only [Outcome.resume, define]
      cases createClosure program id values after <;> rfl
  rw [equation]
  constructor
  · intro h
    exact ⟨_, (operands_iff _ _ _ _ _).mpr rfl, h.symm⟩
  · rintro ⟨defaults, ran, rfl⟩
    have h := (operands_iff _ _ _ _ _).mp ran
    rw [show (defaultOperands program id).mapM eval state = defaults from h]

end Silmaril.Proofs.Languages.Starlark.Functions
