module

public import Silmaril.Languages.Starlark.Lists.GoSet.Runtime.Defs
public import Silmaril.Languages.Starlark.Lists.GoSet.Operational.Defs
public import Silmaril.Languages.Starlark.Lists.GoSet.Snapshot.Operational.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Lists.GoSet.Runtime

inductive SourceKind where
  | list | tuple

/-- The two admitted heap projections; the tuple key cache is not observed. -/
inductive HasItems : SourceKind → Contents → List Value → Prop where
  | list {values} : HasItems .list (.list values) values
  | tuple {values code} : HasItems .tuple (.tuple values code) values

def SourceKind.operand (kind : SourceKind) (address : Address) : Value :=
  match kind with
  | .list => .list address
  | .tuple => .tuple address

inductive Projects (heap : Heap) : Option Value → Except Error (List Value) → Prop where
  | omitted : Projects heap none (.ok [])
  | excluded {value} : (∀ (kind : SourceKind) address, value ≠ kind.operand address) →
      Projects heap (some value) (.error (.setOperand value))
  | missing {kind : SourceKind} {address} : heap[address]? = none →
      Projects heap (some (kind.operand address)) (.error (.danglingAddress address))
  | wrong {kind : SourceKind} {address} {cell : Cell} : heap[address]? = some cell →
      (∀ values, ¬HasItems kind cell.contents values) →
      Projects heap (some (kind.operand address)) (.error (.wrongCellKind address))
  | items {kind : SourceKind} {address} {cell : Cell} {values} : heap[address]? = some cell → HasItems kind cell.contents values →
      Projects heap (some (kind.operand address)) (.ok values)

/-- Fuel is charged on reaching a nonempty spine, before checking the next
key; no storage from a failed prefix is published. -/
inductive Collects (heap : Heap) : Nat → List Value → Storage → Except Error Storage → Prop where
  | done {fuel storage} : Collects heap fuel [] storage (.ok storage)
  | work {key tail storage} : Collects heap 0 (key :: tail) storage (.error .setWorkLimit)
  | keyFault {key error fuel tail storage} : ChecksKey key (.error error) →
      Collects heap (fuel + 1) (key :: tail) storage (.error error)
  | insertFault {key storage error fuel tail} : ChecksKey key (.ok ()) → Inserts heap storage key none (.error error) →
      Collects heap (fuel + 1) (key :: tail) storage (.error (storageError key error))
  | next {key storage after fuel tail out} : ChecksKey key (.ok ()) → Inserts heap storage key none (.ok after) →
      Collects heap fuel tail after out → Collects heap (fuel + 1) (key :: tail) storage out

inductive CollectsConstructor (heap : Heap) : Nat → List Value → Storage → Except Error Storage → Prop where
  | done {fuel storage} : CollectsConstructor heap fuel [] storage (.ok storage)
  | work {key tail storage} : CollectsConstructor heap 0 (key :: tail) storage (.error .setWorkLimit)
  | fault {fuel key tail storage error} : insertConstructor heap storage key = .error error →
      CollectsConstructor heap (fuel + 1) (key :: tail) storage (.error error)
  | next {fuel key tail storage after out} : insertConstructor heap storage key = .ok after →
      CollectsConstructor heap fuel tail after out → CollectsConstructor heap (fuel + 1) (key :: tail) storage out

inductive Builds (state : State) (values : List Value) : Except Error Storage → Prop where
  | scalar {out} : state.boundSearchIdentity = false → Collects state.heap inputLimit values empty out → Builds state values out
  | methods {out} : state.boundSearchIdentity = true → CollectsConstructor state.heap inputLimit values empty out → Builds state values out

inductive Allocates (state : State) (operand : Option Value) : Outcome Value → Prop where
  | projectionFault {error} : Projects state.heap operand (.error error) → Allocates state operand (.error error state)
  | memberFault {values error} : Projects state.heap operand (.ok values) →
      Builds state values (.error error) → Allocates state operand (.error error state)
  | fresh {values storage} : Projects state.heap operand (.ok values) → Builds state values (.ok storage) →
      Allocates state operand (.ok (.set state.heap.size)
        { state with heap := state.heap.push ⟨.set storage.elements, false⟩ })

/-- Operand evaluation belongs to the caller. A failed preparation has no
projection; a successful one supplies its exact reached state. -/
inductive FromPrepared : Outcome (Option Value) → Outcome Value → Prop where
  | failed {error state} : FromPrepared (.error error state) (.error error state)
  | ready {operand state out} : Allocates state operand out → FromPrepared (.ok operand state) out

inductive Guards (state : State) (address : Address) : Outcome Unit → Prop where
  | fault {error} : Observes state.heap address (.error error) → Guards state address (.error error state)
  | frozen {values} : Observes state.heap address (.ok (values, true)) → Guards state address (.error (.frozen address) state)
  | active {values} : Observes state.heap address (.ok (values, false)) → address ∈ state.iterators →
      Guards state address (.error (.activeIteration address) state)
  | ready {values} : Observes state.heap address (.ok (values, false)) → address ∉ state.iterators →
      Guards state address (.ok () state)

/-- A plan runs only for a typed, mutable receiver and describes an ordered
replacement, a no-op, or a fault. Only replacement writes the reached heap. -/
inductive EditsMembers (state : State) (address : Address)
    (plans : List Value → Except Error (Option (List Value)) → Prop) : Outcome Value → Prop where
  | guarded {error} : Guards state address (.error error state) → EditsMembers state address plans (.error error state)
  | fault {members error} : Observes state.heap address (.ok (members, false)) → address ∉ state.iterators →
      plans members (.error error) → EditsMembers state address plans (.error error state)
  | unchanged {members} : Observes state.heap address (.ok (members, false)) → address ∉ state.iterators →
      plans members (.ok none) → EditsMembers state address plans (.ok (.scalar .none) state)
  | replace {members next} : Observes state.heap address (.ok (members, false)) → address ∉ state.iterators →
      plans members (.ok (some next)) → EditsMembers state address plans
        (.ok (.scalar .none) { state with heap := state.heap.setIfInBounds address ⟨.set next, false⟩ })

end Silmaril.Languages.Starlark.Lists.GoSet.Runtime
