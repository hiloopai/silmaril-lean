module

public import Silmaril.Languages.Starlark.Lists.GoSet.Runtime.Defs
public import Silmaril.Languages.Starlark.Lists.GoDictionary.Abstraction.Defs
import Silmaril.Proofs.Languages.Starlark.Lists.GoSet.Membership

public section

namespace Silmaril.Languages.Starlark.Lists.GoSet

open GoDictionary.Abstraction

/-- Bounded snapshot reads agree with the ordered table's scalar-key lookup. -/
theorem scalar_snapshot_related (heap : Heap) (storage : Storage) (entries : List Entry)
    (query : ScalarKey) (related : Related heap scalarProfile storage.table entries)
    (bounded : entries.length ≤ Runtime.inputLimit) :
    ∃ codes, Snapshot.memberCodes Runtime.inputLimit storage.elements = .ok codes ∧
      decide (query ∈ codes) = (findEntry [.scalar query] entries).isSome :=
  Proofs.Languages.Starlark.Lists.GoSet.scalar_snapshot_related heap storage entries query related bounded

theorem membership_related (heap : Heap) (address : Address) (storage : Storage) (entries : List Entry)
    (value : Starlark.Value) (frozen : Bool) (related : Related heap scalarProfile storage.table entries)
    (bounded : entries.length ≤ Runtime.inputLimit)
    (cell : heap[address]? = some ⟨.set storage.elements, frozen⟩) :
    ∃ flag, Snapshot.contains heap address (.scalar value) = .ok flag ∧
      (lookupEntry heap scalarProfile storage.table (.scalar value)).map Option.isSome = .ok flag :=
  Proofs.Languages.Starlark.Lists.GoSet.membership_related heap address storage entries value frozen related bounded cell

/-- Successful constructor collection establishes the scalar table relation
and bounds the number of live representatives by the input budget. -/
theorem collected_related (heap : Heap) (fuel : Nat) (values : List Value) (storage : Storage)
    (ran : Runtime.collect heap fuel values empty = .ok storage) :
    ∃ entries, Related heap scalarProfile storage.table entries ∧ entries.length ≤ fuel :=
  Proofs.Languages.Starlark.Lists.GoSet.collected_related heap fuel values storage ran

end Silmaril.Languages.Starlark.Lists.GoSet
