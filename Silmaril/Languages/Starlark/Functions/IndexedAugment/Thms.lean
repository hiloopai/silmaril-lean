module

public import Silmaril.Languages.Starlark.Functions.Operational.Defs
import Silmaril.Proofs.Languages.Starlark.Functions.IndexedAugment

public section

namespace Silmaril.Languages.Starlark.Functions

open Lists
open Lists.Iteration (Flow)

theorem appliesIndexedSet_iff (state : State) (operation : IndexedSetOperation) (out : Outcome Lists.Value) :
    AppliesIndexedSet state operation out ↔ operation.apply state = out :=
  Proofs.Languages.Starlark.Functions.appliesIndexedSet_iff state operation out

/-- The independent continuation rules agree on the complete outcome, including
allocation before the attempted write and the state on either kind of fault. -/
theorem finishesIndexAugment_iff (target index : Lists.Value) (op : AugmentedOp) (previous : Lists.Value)
    (rhs : Outcome Lists.Value) (out : Outcome Flow) :
    FinishesIndexAugment target index op previous rhs out ↔ finishIndexAugment target index op previous rhs = out :=
  Proofs.Languages.Starlark.Functions.finishesIndexAugment_iff target index op previous rhs out

/-- After reading the saved values, the new staged instruction uses the
same independent continuation and does not read the destination slot. -/
theorem finishSavedIndex_agrees (program : Program) (available : List DeclarationId) (state : State)
    (op : AugmentedOp) (receiver subscript previous rhs : Binding)
    (target index old value : Lists.Value) (out : Outcome Flow)
    (saved : savedIndexOperands state receiver subscript previous rhs = .ok (target, index, old, value)) :
    Exec program available state (.augmentSavedIndex op receiver subscript previous rhs) out ↔
      FinishesIndexAugment target index op old (.ok value state) out :=
  Proofs.Languages.Starlark.Functions.finishSavedIndex_agrees program available state op receiver subscript previous rhs
    target index old value out saved

/-- All selected exact-set operations share these write-back phases. A plan
refusal allocates nothing; success appends one mutable set before the store. -/
theorem finishIndexSet_after_plan (receiver : Address) (index previous value : Lists.Value) (op : AugmentedOp)
    (reached : State) (operation : IndexedSetOperation)
    (selected : indexedSetOperation (.list receiver) op previous value = some operation) :
    finishIndexAugment (.list receiver) index op previous (.ok value reached) =
      match operation.plan reached.heap with
      | .error error => .error error reached
      | .ok members =>
        let allocated : State := { reached with heap := reached.heap.push ⟨.set members, false⟩ }
        Outcome.resume (writeIndex (.list receiver) index (.set reached.heap.size) allocated) fun _ => pure .next :=
  Proofs.Languages.Starlark.Functions.finishIndexSet_after_plan receiver index previous value op reached operation selected

/-- The direct dictionary continuation has the same plan/allocate/store phases.
The store uses the saved key against the reached dictionary, not old rows. -/
theorem finishDictSet_after_plan (receiver : Address) (key previous value : Lists.Value) (op : AugmentedOp)
    (reached : State) (operation : IndexedSetOperation)
    (selected : indexedSetOperation (.dict receiver) op previous value = some operation) :
    finishIndexAugment (.dict receiver) key op previous (.ok value reached) =
      match operation.plan reached.heap with
      | .error error => .error error reached
      | .ok members =>
        let allocated : State := { reached with heap := reached.heap.push ⟨.set members, false⟩ }
        Outcome.resume (writeDict receiver key (.set reached.heap.size) allocated) fun _ => pure .next :=
  Proofs.Languages.Starlark.Functions.finishDictSet_after_plan receiver key previous value op reached operation selected

/-- The original direct indexed union law is a special case. -/
theorem finishIndexUnion_after_plan (receiver left right : Address) (index : Lists.Value) (reached : State) :
    finishIndexAugment (.list receiver) index .bitOr (.set left) (.ok (.set right) reached) =
      match GoSet.planUnion reached.heap left (some (.set right)) with
      | .error error => .error error reached
      | .ok members =>
        let allocated : State := { reached with heap := reached.heap.push ⟨.set members, false⟩ }
        Outcome.resume (writeIndex (.list receiver) index (.set reached.heap.size) allocated) fun _ => pure .next :=
  Proofs.Languages.Starlark.Functions.finishIndexUnion_after_plan receiver left right index reached

end Silmaril.Languages.Starlark.Functions
