module

public import Silmaril.Languages.Python.Symbolic.RangeInit.Thms
public import Silmaril.Languages.Python.Symbolic.LivePull.Thms
public import Silmaril.Languages.Python.Symbolic.Exhaustion.Thms
import Silmaril.Proofs.Languages.Python.Symbolic.RangeInit.Composition

public section
namespace Silmaril.Languages.Python.Symbolic.RangeInit
open Core.Closure Core.Closure.Executor Machine.RangeInit

theorem heap_delta (heap : Heap) (range : RangeArguments) :
    address heap range = heap.next + 1 ∧ (allocated heap range).next = heap.next + 2 ∧
    (allocated heap range).globalWrites = heap.globalWrites ∧
    (allocated heap range).keywordOwners = heap.keywordOwners ∧
    (allocated heap range).contents heap.next = some (.rangeState .value (cursor range)) ∧
    (allocated heap range).contents (heap.next + 1) = some (.rangeState .iterator (cursor range)) ∧
    ∀ old, old < heap.next → (allocated heap range).contents old = heap.contents old :=
  Proofs.heap_delta heap range

theorem recognized (heap : Heap) (range : RangeArguments) :
    Iterator.rangeCursor? (allocated heap range) .iterator ⟨address heap range⟩ = some (cursor range) :=
  Proofs.recognized heap range

theorem first_exhaustion (heap : Heap) (range : RangeArguments) (frame : Generator.Frame)
    (target : Nat) (body : List Generator.Step) (rest : List Generator.Clause)
    (finished : (cursor range).advance = none) :
    Machine.Exhaustion.Step
      ⟨allocated heap range, resume frame target (address heap range) body rest⟩ .exhausted
      ⟨allocated heap range, Machine.Exhaustion.resume (resume frame target (address heap range) body rest)⟩ :=
  Proofs.first_exhaustion heap range frame target body rest finished

theorem first_pull (heap reached : Heap) (range : RangeArguments) (frame residual : Generator.Frame)
    (target : Nat) (body : List Generator.Step) (rest : List Generator.Clause)
    (value : Int) (next : Iterator.RangeCursor)
    (advanced : (cursor range).advance = some (value, next))
    (written : (allocated heap range).write ⟨address heap range⟩ (.rangeState .iterator next) = some reached)
    (defined : (Machine.LivePull.continuation (resume frame target (address heap range) body rest)
      ⟨target, address heap range, body, none⟩).write target (.int value) = .ok residual) :
    Machine.LivePull.Step
      ⟨allocated heap range, resume frame target (address heap range) body rest⟩ (.value (.int value))
      ⟨reached, residual⟩ :=
  Proofs.first_pull heap reached range frame residual target body rest value next advanced written defined

end Silmaril.Languages.Python.Symbolic.RangeInit
