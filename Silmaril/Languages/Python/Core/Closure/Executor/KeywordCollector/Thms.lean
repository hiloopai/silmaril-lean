module

public import Silmaril.Languages.Python.Core.Closure.Executor.KeywordCollector.Defs
import Silmaril.Languages.Python.Core.Closure.Thms

public section
namespace Silmaril.Languages.Python.Core.Closure.Executor.KeywordCollector

open Core.Module.Dictionary (Argument Entry)

theorem allocate_entries (heap : Heap) (entries : List Entry) :
    let (object, reached) := allocateWith .ordinary heap entries
    reached.dictionaryEntries? object = some entries := by
  let payload := Value.dictionaryData entries
  have found : (heap.allocate payload).2.lookup ⟨heap.next⟩ = some (some payload) :=
    Heap.lookup_allocate_new heap payload
  change (heap.allocate payload).2.dictionaryEntries? ⟨heap.next⟩ = _
  simp [Heap.dictionaryEntries?, found, payload]

theorem allocate_frontier (heap : Heap) (entries : List Entry) :
    let (object, reached) := allocateWith .ordinary heap entries
    object.address = heap.next ∧ reached.next = heap.next + 1 := ⟨rfl, rfl⟩

theorem allocate_distinct (heap : Heap) (first second : List Entry) :
    let (object, reached) := allocateWith .ordinary heap first
    object ≠ (allocateWith .ordinary reached second).1 := by
  simp [allocateWith, Preparation.ordinary, Heap.allocate, Heap.reserve]

theorem prepare_read_error {H : Type} (ops : Preparation H) (read : H → String → Except Failure Value)
    (heap : H) (inputs : List (String × Argument)) (error : Failure)
    (failed : readInputs (read heap) inputs = .error error) :
    prepareWith ops read inputs heap = .error error heap := by
  simp [prepareWith, failed]

theorem packTailWith_empty {H : Type} (ops : Preparation H) (heap : H) :
    packTailWith ops heap true [] = ([.tuple []], heap) := rfl

theorem packTailWith_ordinary (heap : Heap) (tail : List Core.Module.Value) :
    packTailWith .ordinary heap true tail =
      let (tuple, packed) := heap.materializeFreshTuple (tail.map .scalar)
      ([tuple], packed) := by
  cases tail <;> rfl

theorem prepareFixed_binding_error {H : Type} (ops : Preparation H) (heap : H)
    (signature : Call.FixedKeywordCollector.Signature) (actuals : Call.FixedKeywordCollector.Actuals)
    (failure : Failure) (rejected : Call.FixedKeywordCollector.bind signature actuals = .error failure) :
    prepareFixedWith ops heap signature actuals = .error failure heap := by
  simp [prepareFixedWith, rejected]

/-- A bound value outside the return profile leaves both collectors unallocated. -/
theorem prepareFixed_nonScalar_keywordOnly {H : Type} (ops : Preparation H) (heap : H)
    (signature : Call.FixedKeywordCollector.Signature) (actuals : Call.FixedKeywordCollector.Actuals)
    (bound : Call.FixedKeywordCollector.Bound)
    (boundValues : Call.FixedKeywordCollector.bind signature actuals = .ok bound)
    (unsupported : bound.keywordOnly.all (·.scalar?.isSome) = false) :
    prepareFixedWith ops heap signature actuals = .error .unsupportedTupleElement heap := by
  simp [prepareFixedWith, boundValues, List.all_append, unsupported]

end Silmaril.Languages.Python.Core.Closure.Executor.KeywordCollector
