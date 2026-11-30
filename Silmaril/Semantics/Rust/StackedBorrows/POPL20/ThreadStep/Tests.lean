module

import Silmaril.Semantics.Rust.StackedBorrows.POPL20.ThreadStep.Thms
import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Lifecycle.Thms

namespace Silmaril.Semantics.Rust.StackedBorrows.POPL20

private def ty : PointeeType := .fixedSize 1
private def base : Location := (State.initial.allocate ty).1
private def allocated : State := (State.initial.allocate ty).2.2
private def nextBase : Location := (allocated.allocate ty).1
private def after : State := (allocated.allocate ty).2.2
private def fns : FunctionEnv := ∅

private def callee : Value := [.fnPtr "f"]
private def oldPlace : Result := .place base (.tagged 0) ty
private def newPlace : Result := .place nextBase (.tagged 1) ty
private def argFrame : ContextItem := .callR (.value callee) [oldPlace] [.value [.int 7]]
private def binder : Binder := .named "x"
private def body : Expr := .ref (.var "x")

private def start : ThreadConfig :=
  (.call (.value callee) [oldPlace.toExpr, .letE binder (.alloc ty) body, .value [.int 7]], allocated)
private def middle : ThreadConfig :=
  (.call (.value callee) [oldPlace.toExpr, .letE binder newPlace.toExpr body, .value [.int 7]], after)
private def finish : ThreadConfig :=
  (.call (.value callee) [oldPlace.toExpr, .ref newPlace.toExpr, .value [.int 7]], after)

-- The first argument is already a place result. The allocation in the
-- second argument's let RHS creates a fresh tag while retaining that prefix.
private theorem allocation :
    PrimStep fns start.1 start.2 [.memory (.lifecycle (.alloc nextBase (.tagged 1) ty))]
      middle.1 middle.2 [] :=
  .context [.letRhs binder body, argFrame]
    (.memory (.alloc (.alloc ty _ (initializeAllocation_cells _ _ _ _))))

private theorem letStep : ThreadStep fns middle finish :=
  .step (.context [argFrame] (.pure (.letE binder newPlace body)))

example : finish.Wf fns [] := by
  have stateWf : allocated.Wf :=
    (LifecycleStep.alloc ty _ (initializeAllocation_cells _ _ _ _)).preserves_wf State.initial_wf
  have startWf : start.Wf fns [] := by
    refine ⟨stateWf, ?_, ?_⟩
    · simp [start, callee, oldPlace, binder, body, Expr.Wf, Expr.Valid, Expr.listValid,
        Result.toExpr, allocated, State.allocate, State.initial, Tag.Included, Binder.bind]
    · simp [FunctionEnv.Wf, fns]
  exact ThreadStep.TC.preserves_wf (Relation.TransGen.tail (.single (.step allocation)) letStep)
    startWf

end Silmaril.Semantics.Rust.StackedBorrows.POPL20
