module

public import Silmaril.Languages.Python.Symbolic.RangeInit.Defs
public import Silmaril.Languages.Python.Symbolic.LivePull.Thms
public import Silmaril.Languages.Python.Symbolic.Exhaustion.Thms

public section
namespace Silmaril.Languages.Python.Symbolic.RangeInit.Proofs
open Core.Closure Core.Closure.Executor Machine.RangeInit

theorem heap_delta (heap : Heap) (range : RangeArguments) :
    address heap range = heap.next + 1 ∧ (allocated heap range).next = heap.next + 2 ∧
    (allocated heap range).globalWrites = heap.globalWrites ∧
    (allocated heap range).keywordOwners = heap.keywordOwners ∧
    (allocated heap range).contents heap.next = some (.rangeState .value (cursor range)) ∧
    (allocated heap range).contents (heap.next + 1) = some (.rangeState .iterator (cursor range)) ∧
    ∀ old, old < heap.next → (allocated heap range).contents old = heap.contents old := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · simp [allocated, valueHeap, Heap.allocate, Heap.reserve]
  · simp [allocated, valueHeap, Heap.allocate, Heap.reserve]
  · intro old bounded
    have ne : old ≠ heap.next := by omega
    have ne' : old ≠ heap.next + 1 := by omega
    have bound' : old < heap.next + 1 := by omega
    simp [allocated, valueHeap, Heap.allocate, Heap.reserve, ne, ne', bounded, bound']

theorem recognized (heap : Heap) (range : RangeArguments) :
    Iterator.rangeCursor? (allocated heap range) .iterator ⟨address heap range⟩ = some (cursor range) := by
  have delta := heap_delta heap range
  simp [Iterator.rangeCursor?, Heap.lookup, delta.1, delta.2.1, delta.2.2.2.2.2.1]
  rfl

theorem first_exhaustion (heap : Heap) (range : RangeArguments) (frame : Generator.Frame)
    (target : Nat) (body : List Generator.Step) (rest : List Generator.Clause)
    (finished : (cursor range).advance = none) :
    Machine.Exhaustion.Step
      ⟨allocated heap range, resume frame target (address heap range) body rest⟩ .exhausted
      ⟨allocated heap range, Machine.Exhaustion.resume (resume frame target (address heap range) body rest)⟩ :=
  .exhausted rfl rfl (recognized heap range) finished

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
  .pull rfl rfl (recognized heap range) advanced written defined

end Silmaril.Languages.Python.Symbolic.RangeInit.Proofs
