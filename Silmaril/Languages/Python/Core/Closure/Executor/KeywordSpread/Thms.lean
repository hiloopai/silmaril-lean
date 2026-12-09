module

public import Silmaril.Languages.Python.Core.Closure.Executor.KeywordSpread.Defs
public import Silmaril.Languages.Python.Core.Closure.Call.KeywordSpread.Thms

@[expose] public section
namespace Silmaril.Languages.Python.Core.Closure.Executor.KeywordSpread

open Call.KeywordSpread (Group Keywords)

theorem recordOwner_payload (heap : Heap) (code : CodeRef) (owner : Option String) :
    (recordOwner heap code owner).next = heap.next ∧
      (recordOwner heap code owner).contents = heap.contents := ⟨rfl, rfl⟩

/-- Exact dictionary expansion uses the reached payload without copying or
allocating a mapping cell. -/
theorem readGroup_dictionary (read : String → Except Failure Value) (qualified : Option String)
    (existing : Keywords) (operand : Core.Module.Dictionary.Argument) (heap : Heap)
    (object : Core.Module.Dictionary.Object) (entries : List Core.Module.Dictionary.Entry)
    (selected : KeywordCollector.readArgument read operand = .ok (.dictionary object))
    (contents : heap.dictionaryEntries? object = some entries) :
    readGroup read qualified existing (.spread (.operand operand)) heap =
      withHeap heap (mergeAt qualified existing (entries.map fun (key, value) => (key, Value.ofTupleElement value))) := by
  simp only [readGroup, bind, EStateM.bind, readMapping, selected, contents, withHeap]

/-- A failed group does not evaluate the suffix (and keeps already reached
source allocations even when the accumulated keyword vector is rejected). -/
theorem groups_stop (read : String → Except Failure Value) (qualified : Option String)
    (existing : Keywords) (group : Group) (rest : List Group) (heap reached : Heap) (error : Failure)
    (failed : readGroup read qualified existing group heap = .error error reached) :
    ((group :: rest).foldlM (readGroup read qualified) existing) heap = .error error reached := by
  rw [List.foldlM]
  simp only [bind, EStateM.bind, failed]

end Silmaril.Languages.Python.Core.Closure.Executor.KeywordSpread
