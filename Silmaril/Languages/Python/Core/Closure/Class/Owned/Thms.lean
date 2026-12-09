module

public import Silmaril.Languages.Python.Core.Closure.Class.Defs
import Silmaril.Proofs.Languages.Python.Core.Closure.Class.Owned

public section
namespace Silmaril.Languages.Python.Core.Closure.Class

/-- The store reuses the existing identity, does not allocate, keeps older
aliases live, and cannot alter the distinct prepared dictionary cell. -/
theorem storeOwnedAttribute_spec {heap after : Closure.Heap} {receiver : LinkedClass} {field : String}
    {source : Value} {update : HeapUpdate}
    (prepared : storeOwnedAttribute heap receiver field source = .ok update)
    (written : heap.write update.cell update.value = some after) :
    update.cell = receiver.identity ∧ update.append = none ∧ after.next = heap.next ∧
      (∃ live, Heap.liveClassDefinition after receiver = some live ∧ update.value = .linkedClass live) ∧
      ∀ other, other ≠ receiver.identity → after.lookup other = heap.lookup other :=
  Proofs.Languages.Python.Core.Closure.Class.Owned.storeOwnedAttribute_spec prepared written

end Silmaril.Languages.Python.Core.Closure.Class
