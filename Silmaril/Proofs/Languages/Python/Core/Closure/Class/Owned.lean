module

public import Silmaril.Languages.Python.Core.Closure.Class.Defs
import Silmaril.Languages.Python.Core.Closure.Thms

public section
namespace Silmaril.Proofs.Languages.Python.Core.Closure.Class.Owned

open Silmaril.Languages.Python.Core.Closure
open Silmaril.Languages.Python.Core.Closure.Class

private theorem resolved_stable {heap : Heap} {receiver live : LinkedClass}
    (h : Class.Heap.liveClassDefinition heap receiver = some live) :
    live.withoutOwnedWrites = receiver.withoutOwnedWrites := by
  unfold Class.Heap.liveClassDefinition Silmaril.Languages.Python.Core.Closure.Heap.liveClassDefinition at h
  split at h <;> try contradiction
  split at h <;> rename_i eq
  · cases h
    exact eq
  · contradiction

private theorem owned_resolved {heap : Heap} {receiver live : LinkedClass}
    (h : checkedOwnedClass heap receiver = .ok live) : Class.Heap.liveClassDefinition heap receiver = some live := by
  cases found : Class.Heap.liveClassDefinition heap receiver with
  | none => simp [checkedOwnedClass, found] at h
  | some reached =>
    simp only [checkedOwnedClass, found] at h
    split at h
    · cases h
      rfl
    · contradiction

theorem storeOwnedAttribute_spec {heap after : Heap} {receiver : LinkedClass} {field : String}
    {source : Value} {update : HeapUpdate}
    (prepared : storeOwnedAttribute heap receiver field source = .ok update)
    (written : heap.write update.cell update.value = some after) :
    update.cell = receiver.identity ∧ update.append = none ∧ after.next = heap.next ∧
      (∃ live, Class.Heap.liveClassDefinition after receiver = some live ∧ update.value = .linkedClass live) ∧
      ∀ other, other ≠ receiver.identity → after.lookup other = heap.lookup other := by
  have shape : ∃ live, update.cell = receiver.identity ∧ update.append = none ∧
      update.value = .linkedClass live ∧ live.withoutOwnedWrites = receiver.withoutOwnedWrites := by
    simp only [storeOwnedAttribute] at prepared
    split at prepared <;> try contradiction
    cases resolved : checkedOwnedClass heap receiver with
    | error => simp [resolved] at prepared
    | ok live =>
      have stable := resolved_stable (owned_resolved resolved)
      have idEq := congrArg LinkedClass.identity stable
      change live.identity = receiver.identity at idEq
      cases copyEq : live.copiedNamespace <;> cases sourceEq : source.tupleElement? <;>
        simp only [resolved, copyEq, sourceEq] at prepared <;> try contradiction
      split at prepared <;> try contradiction
      cases prepared
      exact ⟨_, idEq, rfl, rfl, by
        rw [← stable]
        simp [LinkedClass.withoutOwnedWrites, LinkedClass.flatWrites?, copyEq]
        rfl⟩
  obtain ⟨live, cell, appended, value, stable⟩ := shape
  obtain ⟨next, observed, other⟩ := Heap.write_spec written
  refine ⟨cell, appended, next, ⟨live, ?_, value⟩, ?_⟩
  · simp [Class.Heap.liveClassDefinition, Silmaril.Languages.Python.Core.Closure.Heap.liveClassDefinition, ← cell, observed, value, stable]
  · simpa [cell] using other

end Silmaril.Proofs.Languages.Python.Core.Closure.Class.Owned
