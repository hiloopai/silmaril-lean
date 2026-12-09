module

public import Silmaril.Languages.Starlark.Lists.GoSet.Defs
public import Silmaril.Languages.Starlark.Lists.GoSet.Snapshot.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Lists.GoSet.Runtime

def storageError (key : Value) : GoDictionary.Error → Error
  | .runtime error => error
  | _ => .setKeyProfile key

/-- Plan from the reached heap, without editing it. The next key is not
read once input fuel is exhausted. A duplicate still consumes one step. -/
def collect (heap : Heap) : Nat → List Value → Storage → Except Error Storage
  | _, [], storage => .ok storage
  | 0, _ :: _, _ => .error .setWorkLimit
  | fuel + 1, key :: tail, storage => do
    checkKey key
    let next ← (GoSet.insert heap storage key).mapError (storageError key)
    collect heap fuel tail next

/-- Go hashes a bound method by the short name's FNV-1a word xor 5521.
All supported search names are shorter than the Go maphash cutoff. -/
def searchMethodHash (kind : StringSearch) : UInt32 := Fnv32.word kind.name.toUTF8 ^^^ 5521

/-- Only the constructor admits live search identities. Other set mutation
operations retain the scalar collector. -/
def insertConstructor (heap : Heap) (storage : Storage) (key : Value) : Except Error Storage :=
  match key with
  | .builtin (.boundSearch address kind receiver) => do
    if !heap.checkBoundSearch address kind receiver then throw (.setKeyProfile key) else
      (GoDictionary.Deletion.setRawHash heap storage.table key (.scalar .none) (searchMethodHash kind))
        |>.map Storage.mk |>.mapError (storageError key)
  | _ => do
    checkKey key
    (GoSet.insert heap storage key).mapError (storageError key)

def collectConstructor (heap : Heap) : Nat → List Value → Storage → Except Error Storage
  | _, [], storage => .ok storage
  | 0, _ :: _, _ => .error .setWorkLimit
  | fuel + 1, key :: tail, storage => do
    let next ← insertConstructor heap storage key
    collectConstructor heap fuel tail next

/-- Only omitted, list and tuple operands are admitted here. This is a
reached projection, not argument evaluation, builtin dispatch or iteration. -/
def project (heap : Heap) : Option Value → Except Error (List Value)
  | none => .ok []
  | some (.list address) =>
    match heap[address]? with
    | none => .error (.danglingAddress address)
    | some ⟨.list values, _⟩ => .ok values
    | some _ => .error (.wrongCellKind address)
  | some (.tuple address) => heap.tupleFields address
  | some value => .error (.setOperand value)

def constructorCollector (state : State) (values : List Value) : Except Error Storage :=
  if state.boundSearchIdentity then collectConstructor state.heap inputLimit values empty
  else collect state.heap inputLimit values empty

/-- Allocate from an already prepared optional operand. The
published cell stores the ordered projection, not a reconstructed hash
table. No partially built cell is observable on a fault. -/
def allocate (operand : Option Value) : Meaning Value := fun state =>
  match (project state.heap operand).bind (constructorCollector state) with
  | .error error => .error error state
  | .ok storage =>
    .ok (.set state.heap.size) { state with heap := state.heap.push ⟨.set storage.elements, false⟩ }

/-- The live ordered members of a caller-supplied set address. This is not
a language iterator. -/
def membersAt (address : Address) : Meaning (List Value) := fun state =>
  fromExcept ((readCell state.heap address).map Prod.fst) state

/-- Read the addressed snapshot for a prospective edit. A live frozen
receiver wins over an active iterator. This performs no write. -/
def guardedMembers (heap : Heap) (iterators : List Address) (address : Address) : Except Error (List Value) :=
  match readCell heap address with
  | .error error => .error error
  | .ok (_, true) => .error (.frozen address)
  | .ok (members, false) =>
    if address ∈ iterators then .error (.activeIteration address)
    else .ok members

def guardMutable (address : Address) : Meaning Unit := fun state =>
  match guardedMembers state.heap state.iterators address with
  | .ok _ => .ok () state
  | .error error => .error error state

/-- Apply a guarded ordered snapshot edit. A refusal or no-op never writes;
a replacement publishes only at the originally bound receiver address. -/
def editMembers (address : Address) (plan : List Value → Except Error (Option (List Value))) : Meaning Value :=
  fun state =>
    match (guardedMembers state.heap state.iterators address).bind plan with
    | .error error => .error error state
    | .ok none => .ok (.scalar .none) state
    | .ok (some members) =>
      .ok (.scalar .none) { state with heap := state.heap.setIfInBounds address ⟨.set members, false⟩ }

end Silmaril.Languages.Starlark.Lists.GoSet.Runtime
