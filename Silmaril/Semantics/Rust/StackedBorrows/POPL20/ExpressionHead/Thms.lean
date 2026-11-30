module

public import Silmaril.Semantics.Rust.StackedBorrows.POPL20.ExpressionHead.Defs
import Silmaril.Proofs.Semantics.Rust.StackedBorrows.POPL20.ExpressionHead

public section

namespace Silmaril.Semantics.Rust.StackedBorrows.POPL20

theorem Expr.toResult_eq_some_iff {e : Expr} {result : Result} :
    e.toResult = some result ↔ e = result.toExpr :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.toResult_eq_some_iff

theorem Expr.toValue_eq_some_iff {e : Expr} {value : Value} :
    e.toValue = some value ↔ e = .value value :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.toValue_eq_some_iff

/-- The list of value forms is exactly the evaluated-argument premise of `CallBS`. -/
theorem Expr.args_are_values_iff {args : List Expr} :
    (∀ e ∈ args, ∃ value, e.toValue = some value) ↔
      ∃ values : List Value, args = values.map Expr.value :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.args_are_values_iff

theorem Result.wf_toExpr_iff {result : Result} {scope : List String} {nextTag : Nat} :
    result.toExpr.Wf scope nextTag ↔ result.Wf nextTag :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.result_wf_iff

theorem Expr.wf_mono {e : Expr} {scope : List String} {nextTag nextTag' : Nat}
    (le : nextTag ≤ nextTag') (wf : e.Wf scope nextTag) : e.Wf scope nextTag' :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.wf_mono le wf

theorem Binder.subst_wf {binder : Binder} {replacement : Result} {body : Expr} {scope : List String}
    {nextTag : Nat} (replacementWf : replacement.Wf nextTag)
    (bodyWf : body.Wf (binder.bind scope) nextTag) : (binder.subst replacement body).Wf scope nextTag :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.binder_subst_wf replacementWf bodyWf

theorem Expr.substArgs_wf {binders : List Binder} {values : List Value} {body result : Expr}
    {nextTag : Nat} (subst : Expr.substArgs binders values body = some result)
    (valuesWf : ∀ v ∈ values, ValueTagsIncluded v nextTag)
    (bodyWf : body.Wf (binders.foldr Binder.bind []) nextTag) : result.Wf [] nextTag :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.substArgs_wf subst valuesWf bodyWf

/-- State preservation for the two branches of the frozen Coq
[`head_step_wf`](https://gitlab.mpi-sws.org/FP/stacked-borrows/blob/1e98a4b8b70684247390b3cfee5c68b1a889ab30/theories/lang/steps_wf.v#L952). -/
theorem HeadStep.preserves_state_wf {fns : FunctionEnv} {before after : State} {redex result : Expr}
    {event : ExprEvent} (step : HeadStep fns before redex event after result) (wf : before.Wf) :
    after.Wf :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.head_preserves_state_wf step wf

theorem HeadStep.nextTag_le {fns : FunctionEnv} {before after : State} {redex result : Expr}
    {event : ExprEvent} (step : HeadStep fns before redex event after result) :
    before.nextTag ≤ after.nextTag :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.nextTag_le step

/-- A head step preserves state well-formedness, expression closure under the given
scope, and pointer-tag bounds in both the result and the static function table. -/
theorem HeadStep.preserves_wf {fns : FunctionEnv} {before after : State} {redex result : Expr}
    {event : ExprEvent} {scope : List String} (step : HeadStep fns before redex event after result)
    (stateWf : before.Wf) (exprWf : redex.Wf scope before.nextTag)
    (functionsWf : fns.Wf before.nextTag) :
    after.Wf ∧ result.Wf scope after.nextTag ∧ fns.Wf after.nextTag :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.head_preserves_wf step stateWf exprWf functionsWf

theorem HeadStep.toResult_eq_none {fns : FunctionEnv} {before after : State} {redex result : Expr}
    {event : ExprEvent} (step : HeadStep fns before redex event after result) :
    redex.toResult = none :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.head_toResult_eq_none step

/-- Invert a synchronized memory event to the exact redex and result embedding. -/
theorem HeadStep.memory_iff {fns : FunctionEnv} {before after : State} {redex result : Expr}
    {event : HeadEvent} :
    HeadStep fns before redex (.memory event) after result ↔
      ∃ r s : HeadExpr Expr, MemoryHeadStep before r event after s ∧
        redex = r.toExpr ∧ result = s.toExpr :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.head_memory_iff

/-- A successful scalar read in a well-formed state supplies the `CopyIS` value-tag bound. -/
theorem HeadStep.copy_iff {fns : FunctionEnv} {before after : State} {base tag ty value}
    {result : Expr} (wf : before.Wf) :
    HeadStep fns before (.copy (.place base tag ty))
        (.memory (.copy base tag ty value)) after result ↔
      result = .value value ∧
        ∃ memory, copyRange before.memory base ty.size tag before.calls = some (value, memory) ∧
          after = { before with memory } :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.head_copy_iff wf

/-- The evaluated right operand supplies the `WriteIS` value-tag bound.
The range operation supplies the length, heap domain and borrow access premises. -/
theorem HeadStep.write_iff {fns : FunctionEnv} {before after : State} {base tag ty value}
    {result : Expr} {scope : List String}
    (wf : (Expr.write (.place base tag ty) (.value value)).Wf scope before.nextTag) :
    HeadStep fns before (.write (.place base tag ty) (.value value))
        (.memory (.write base tag ty value)) after result ↔
      result = .value [.poison] ∧
        ∃ memory, writeRange before.memory base ty.size tag before.calls value = some memory ∧
          after = { before with memory } :=
  Proofs.Semantics.Rust.StackedBorrows.POPL20.head_write_iff wf

end Silmaril.Semantics.Rust.StackedBorrows.POPL20
