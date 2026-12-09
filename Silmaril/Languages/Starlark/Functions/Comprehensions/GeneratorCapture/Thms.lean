module

public import Silmaril.Languages.Starlark.Functions.Comprehensions.Expression.Thms
import Silmaril.Proofs.Languages.Starlark.Functions.GeneratorCapture

public section

namespace Silmaril.Languages.Starlark.Functions.Comprehensions

open Lists (Address State Outcome)
open Lists.Iteration (BindsTarget Flow)

/-- Each inner visit has a fresh accumulator and regular cursor, but no
new lexical slot. Its generator reaches the already-owned cell. -/
theorem reusedGeneratorVisit_body (target inner : Binding) (iterable : Lowering.Expr)
    (tail : Tail Expression Expression) :
    (reusedGeneratorVisit inner iterable tail).body target =
      compileScopedWith target [] [] (.name inner) (.assignExpr resultSlot (.atom (.list .empty))) (.assignExpr operandSlot iterable)
        (tail.compileClauses (appendYield (tail.headValue.body operandSlot)) fun operand _ => operand.body operandSlot) :=
  Silmaril.Proofs.Languages.Starlark.Functions.GeneratorCapture.visit_code target inner iterable tail

/-- Allocate the two generator cells in the outer scope, after the first
iterable and before the outer cursor. Restore both at the enclosing exit. -/
theorem reusedGenerator_body (target outer inner : Binding) (first second : Lowering.Expr)
    (tail : Tail Expression Expression) :
    (reusedGenerator outer inner first second tail).body target =
      compileScopedWith target [] [outer, inner] (.name outer) (.assignExpr resultSlot (.atom (.list .empty))) (.assignExpr operandSlot first)
        (appendYield ((reusedGeneratorVisit inner second tail).body operandSlot)) :=
  Silmaril.Proofs.Languages.Starlark.Functions.GeneratorCapture.site_code target outer inner first second tail

/-- Operational execution agrees with the denotation of the enclosing
scoped loop on the entire outcome, including faults in a later visit. The
first iterable precedes both lexical allocations, and every outer item
enters the same inner visit with the already-owned slots. -/
theorem exec_reusedGenerator_iff_scoped (program : Program) (available : List DeclarationId)
    (target outer inner : Binding) (first second : Lowering.Expr) (tail : Tail Expression Expression)
    (state : State) (out : Outcome Flow) :
    let eval := denoteBody program available
    let initial := Body.assignExpr resultSlot (.atom (.list .empty))
    let entered := (state.allocateSlot resultSlot).allocateSlot operandSlot
    let rest := appendYield ((reusedGeneratorVisit inner second tail).body operandSlot)
    let loop := Body.seq (.forIn (.name outer) (.read (.bound operandSlot)) rest) returnResult
    Exec program available state ((reusedGenerator outer inner first second tail).body target) out ↔
      completeCall state (some target) (Outcome.resume (eval initial entered) fun
        | .next => fun ready => Outcome.resume (eval (.assignExpr operandSlot first) ready) fun
          | .next => fun iterated => Outcome.resume (completeCall iterated (some resultSlot)
              (eval loop ((iterated.allocateSlot outer).allocateSlot inner))) fun
            | .next => eval returnResult
            | signal => pure signal
          | signal => pure signal
        | signal => pure signal) = out := by
  dsimp only
  rw [reusedGenerator_body]
  exact execScoped_iff_denoteOrder _ _ _ [] [outer, inner] _ _ _ _ _ _

/-- The inner visit has the exact scoped operational outcome with no local
allocation. It executes the operand before acquiring its cursor and
restores the frame on both exits without discarding the reached heap. -/
theorem exec_reusedGeneratorVisit_iff_denoteOrder (program : Program) (available : List DeclarationId)
    (target inner : Binding) (iterable : Lowering.Expr) (tail : Tail Expression Expression)
    (state : State) (out : Outcome Flow) :
    let eval := denoteBody program available
    let initial := Body.assignExpr resultSlot (.atom (.list .empty))
    let entered := (state.allocateSlot resultSlot).allocateSlot operandSlot
    let rest := tail.compileClauses (appendYield (tail.headValue.body operandSlot)) fun operand _ => operand.body operandSlot
    let loop := Body.seq (.forIn (.name inner) (.read (.bound operandSlot)) rest) returnResult
    Exec program available state ((reusedGeneratorVisit inner iterable tail).body target) out ↔
      completeCall state (some target) (Outcome.resume (eval initial entered) fun
        | .next => fun ready => Outcome.resume (eval (.assignExpr operandSlot iterable) ready) fun
          | .next => fun iterated => Outcome.resume (completeCall iterated (some resultSlot) (eval loop iterated)) fun
            | .next => eval returnResult
            | signal => pure signal
          | signal => pure signal
        | signal => pure signal) = out := by
  dsimp only
  rw [reusedGeneratorVisit_body]
  exact execScoped_iff_denoteOrder _ _ _ [] [] _ _ _ _ _ _

/-- At outer entry the inner slot is fresh and unbound. A subsequent
activation repeating this allocation on an extended heap cannot alias it. -/
theorem reusedGenerator_enter (state : State) (outer inner : Binding) (distinct : outer ≠ inner) :
    let entered := (state.allocateSlot outer).allocateSlot inner
    entered.slots outer = some (.owned state.heap.size) ∧
      entered.slots inner = some (.owned (state.heap.size + 1)) ∧
      entered.heap[state.heap.size + 1]? = some ⟨.binding none, false⟩ :=
  Silmaril.Proofs.Languages.Starlark.Functions.GeneratorCapture.allocate_outer_inner state outer inner distinct

/-- An accepted cursor item replaces the value but not the cell identity.
The update occurs before filters; a skipped head cannot undo it. -/
theorem reusedGenerator_write (state : State) (name : Binding) (address : Address) (value : Lists.Value)
    (old : Option Lists.Value) (frozen : Bool)
    (owned : state.slots name = some (.owned address))
    (cell : state.heap[address]? = some ⟨.binding old, frozen⟩) :
    let next : State := { state with heap := state.heap.setIfInBounds address ⟨.binding (some value), frozen⟩ }
    BindsTarget state value (.name name) (.ok () next) ∧
      captureName next ⟨name, name⟩ = .ok ⟨name, address, name.scope == .local⟩ ∧
      next.bindingValue name = .ok value :=
  Silmaril.Proofs.Languages.Starlark.Functions.GeneratorCapture.owned_write state name address value old frozen owned cell

end Silmaril.Languages.Starlark.Functions.Comprehensions
