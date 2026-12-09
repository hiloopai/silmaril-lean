module

public import Silmaril.Languages.Starlark.Functions.Comprehensions.Expression.Thms
import all Silmaril.Languages.Starlark.Functions.Defs

public section

namespace Silmaril.Proofs.Languages.Starlark.Functions.GeneratorCapture

open Silmaril.Languages.Starlark
open Silmaril.Languages.Starlark.Functions
open Silmaril.Languages.Starlark.Functions.Comprehensions
open Silmaril.Languages.Starlark.Lists (Address State Slot Cell)
open Silmaril.Languages.Starlark.Lists.Iteration (BindsTarget)

theorem visit_code (target inner : Binding) (iterable : Lowering.Expr) (tail : Tail Expression Expression) :
    (reusedGeneratorVisit inner iterable tail).body target =
      compileScopedWith target [] [] (.name inner) (.assignExpr resultSlot (.atom (.list .empty))) (.assignExpr operandSlot iterable)
        (tail.compileClauses (appendYield (tail.headValue.body operandSlot)) fun operand _ => operand.body operandSlot) := by
  rw [reusedGeneratorVisit, Expression.body, Expression.compile.eq_def]
  dsimp only
  rw [Expression.compile.eq_def directStages (.plain iterable)]
  rfl

theorem site_code (target outer inner : Binding) (first second : Lowering.Expr) (tail : Tail Expression Expression) :
    (reusedGenerator outer inner first second tail).body target =
      compileScopedWith target [] [outer, inner] (.name outer) (.assignExpr resultSlot (.atom (.list .empty))) (.assignExpr operandSlot first)
        (appendYield ((reusedGeneratorVisit inner second tail).body operandSlot)) := by
  rw [reusedGenerator, Expression.body, Expression.compile.eq_def]
  dsimp only
  rw [Expression.compile.eq_def directStages (.plain first)]
  rfl

theorem allocate_outer_inner (state : State) (outer inner : Binding) (distinct : outer ≠ inner) :
    let entered := (state.allocateSlot outer).allocateSlot inner
    entered.slots outer = some (.owned state.heap.size) ∧
      entered.slots inner = some (.owned (state.heap.size + 1)) ∧
      entered.heap[state.heap.size + 1]? = some ⟨.binding none, false⟩ := by
  refine ⟨by simp [Lists.State.allocateSlot, distinct], by simp [Lists.State.allocateSlot], ?_⟩
  simpa only [Lists.State.allocateSlot, Array.size_push] using
    (Array.getElem?_push_size (xs := state.heap.push ⟨.binding none, false⟩) (x := (⟨.binding none, false⟩ : Cell)))

theorem owned_write (state : State) (name : Binding) (address : Address) (value : Lists.Value)
    (old : Option Lists.Value) (frozen : Bool)
    (owned : state.slots name = some (.owned address))
    (cell : state.heap[address]? = some ⟨.binding old, frozen⟩) :
    let next : State := { state with heap := state.heap.setIfInBounds address ⟨.binding (some value), frozen⟩ }
    BindsTarget state value (.name name) (.ok () next) ∧
      captureName next ⟨name, name⟩ = .ok ⟨name, address, name.scope == .local⟩ ∧
      next.bindingValue name = .ok value := by
  have bound := (Array.getElem?_eq_some_iff.mp cell).choose
  refine ⟨?_, ?_, ?_⟩
  · simpa [Lists.State.write, owned, cell] using (BindsTarget.name state value name)
  · simp [captureName, owned]
  · simp [Lists.State.bindingValue, owned, Slot.address, Array.getElem?_setIfInBounds_self_of_lt bound]

end Silmaril.Proofs.Languages.Starlark.Functions.GeneratorCapture
