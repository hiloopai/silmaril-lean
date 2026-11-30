module

import Silmaril.Semantics.Rust.StackedBorrows.POPL20.ExpressionHead.Thms
import Silmaril.Semantics.Rust.StackedBorrows.POPL20.Lifecycle.Thms

namespace Silmaril.Semantics.Rust.StackedBorrows.POPL20

private def ty : PointeeType := .fixedSize 1
private def base : Location := (State.initial.allocate ty).1
private def allocated : State := (State.initial.allocate ty).2.2
private def pointer : Value := [.ptr base (.tagged 0)]

private def fn : FunctionDef where
  binders := [.named "p", .anon, .named "p"]
  body := .letE (.named "p") (.deref (.var "p") ty) (.ref (.var "p"))
  closed := by simp [Expr.Closed, Expr.Valid, Binder.bind]

private def fns : FunctionEnv := (∅ : FunctionEnv).insert "f" fn

private def body : Expr := .letE (.named "p") (.deref (.value pointer) ty) (.ref (.var "p"))

-- The first named argument fills the let RHS; the inner binder still binds its body.
example : HeadStep fns allocated (.call (.value [.fnPtr "f"])
    [.value pointer, .value [.poison], .value [.int 0]])
    (.pure (.newCall "f")) allocated (.endCall (.initCall body)) :=
  .pure (.call (fn := fn) (values := [pointer, [.poison], [.int 0]]) Std.ExtHashMap.getElem?_insert_self rfl)

-- A let can substitute a place result.
example : HeadStep fns allocated (.letE (.named "p") (.place base (.tagged 0) ty) (.ref (.var "p")))
    (.pure .silent) allocated (.ref (.place base (.tagged 0) ty)) :=
  .pure (.letE (.named "p") (.place base (.tagged 0) ty) (.ref (.var "p")))

-- Exit requires a value even though the operand is allowed to be a general expression.
example {after : State} {result : Expr} :
    ¬HeadStep fns allocated (.endCall (.place base (.tagged 0) ty))
      (.memory (.lifecycle (.endCall 0 pointer))) after result := by
  intro head
  obtain ⟨_, _, step, redex, _⟩ := HeadStep.memory_iff.mp head
  cases step
  cases redex

-- A successful range write becomes an expression step using the RHS tag bound,
-- and the combined theorem preserves state, expression and function-table invariants.
example {memory : Memory}
    (run : writeRange allocated.memory base ty.size (.tagged 0) allocated.calls pointer = some memory) :
    let after := { allocated with memory }
    after.Wf ∧ (Expr.value [.poison]).Wf [] after.nextTag ∧ fns.Wf after.nextTag := by
  have allocatedWf : allocated.Wf :=
    (LifecycleStep.alloc ty _ (initializeAllocation_cells _ _ _ _)).preserves_wf State.initial_wf
  have bounded : (Expr.write (.place base (.tagged 0) ty) (.value pointer)).Wf [] allocated.nextTag := by
    simp [Expr.Wf, Expr.Valid, pointer, Tag.Included, allocated, State.allocate, State.initial]
  have functionsWf : fns.Wf allocated.nextTag := by
    intro name body lookup
    simp [fns, Std.ExtHashMap.getElem?_insert] at lookup
    obtain ⟨rfl, rfl⟩ := lookup
    simp [fn, Expr.Wf, Expr.Valid, Binder.bind]
  exact ((HeadStep.write_iff (fns := fns) bounded).mpr ⟨rfl, memory, run, rfl⟩)
    |>.preserves_wf allocatedWf bounded functionsWf

end Silmaril.Semantics.Rust.StackedBorrows.POPL20
