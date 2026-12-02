module

public import Mathlib.Data.Finset.Card
public import Silmaril.Formats.Dasl.Json.Defs

/-! Page joins for the physical index. The semantic projection uses ordinary
DASL lists and dictionaries. Page geometry is absent from those values. -/

@[expose] public section

namespace Silmaril.Formats.Dasl.Json.Index

/-- A sequence page or the join of consecutive pages. The size is an index,
so routing can read the sizes of two children without evaluating either. -/
structure Sequence (α : Type) (size : Nat) where
  get : Fin size → α

namespace Sequence

variable {α β : Type} {n m : Nat}

def ofArray (items : Array α) : Sequence α items.size := ⟨fun i => items[i]⟩

def append (left : Sequence α n) (right : Sequence α m) : Sequence α (n + m) :=
  ⟨Fin.addCases left.get right.get⟩

def map (f : α → β) (items : Sequence α n) : Sequence β n := ⟨f ∘ items.get⟩

def get? (items : Sequence α n) (index : Nat) : Option α :=
  if h : index < n then some (items.get ⟨index, h⟩) else none

def value (items : Sequence Value n) : Value := .list n items.get

end Sequence

/-- Use the list characterization of string order for kernel reduction on
literal keys. The runtime string comparison has the same order. -/
def keyLT (left right : String) : Decidable (left < right) :=
  decidable_of_iff (left.toList < right.toList) String.toList_lt_toList_iff

def keyLE (left right : String) : Decidable (left ≤ right) :=
  decidable_of_iff (¬ right.toList < left.toList) ((not_congr String.toList_lt_toList_iff).trans Std.not_lt)

def keyEQ (left right : String) : Decidable (left = right) :=
  decidable_of_iff (left.toList = right.toList) String.toList_inj

/-- The finite domain and the routed search implementation are supplied
separately. `Map.Valid` relates them before projection to DASL. -/
structure Map (α : Type) where
  keys : Finset String
  find? : String → Option α

namespace Map

variable {α β : Type}

def Valid (index : Map α) : Prop :=
  ∀ key, (index.find? key).isSome = true ↔ key ∈ index.keys

/-- Every observed entry satisfies a predicate on its key and payload. -/
def All (index : Map α) (p : String → α → Prop) : Prop :=
  ∀ key item, index.find? key = some item → p key item

/-- Inclusive key bounds, in Lean's string order. This order is physical. -/
def Between (index : Map α) (least greatest : String) : Prop :=
  ∀ key ∈ index.keys, least ≤ key ∧ key ≤ greatest

def empty : Map α := ⟨∅, fun _ => none⟩

def single (key : String) (item : α) : Map α :=
  ⟨{key}, fun query => @ite _ (query = key) (keyEQ query key) (some item) none⟩

/-- Route to the left for keys below `pivot`; the right retains the pivot. -/
def join (left right : Map α) (pivot : String) : Map α :=
  ⟨left.keys ∪ right.keys, fun key => @ite _ (key < pivot) (keyLT key pivot) (left.find? key) (right.find? key)⟩

def map (f : α → β) (index : Map α) : Map β :=
  ⟨index.keys, fun key => (index.find? key).map f⟩

/-- Build the ordinary DASL dictionary. The proof permits unwrapping only at
keys in its finite domain. -/
def value (index : Map Value) (valid : index.Valid) : Value :=
  .dict index.keys fun key => (index.find? key).get ((valid key).mpr key.property)

end Map

/-- A sorted index of source positions. The validity, cardinality and agreement
fields together ensure every source member appears exactly once. -/
structure Object {n : Nat} (members : Sequence (String × Value) n) where
  positions : Map (Fin n)
  valid : positions.Valid
  cardinality : positions.keys.card = n
  agrees : positions.All (fun key i => (members.get i).1 = key)

namespace Object

variable {n : Nat} {members : Sequence (String × Value) n}

def position (object : Object members) (key : ↥object.positions.keys) : Fin n :=
  (object.positions.find? key).get ((object.valid key).mpr key.property)

def find? (object : Object members) (key : String) : Option Value :=
  (object.positions.find? key).map fun i => (members.get i).2

def value (object : Object members) : Value :=
  .dict object.positions.keys fun key => (members.get (object.position key)).2

end Object

end Silmaril.Formats.Dasl.Json.Index
