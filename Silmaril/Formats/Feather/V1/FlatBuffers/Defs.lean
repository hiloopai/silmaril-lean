module

public import Silmaril.Formats.Feather.V1.Defs

@[expose] public section

/-! # Feather V1: declarative FlatBuffers witnesses

The V1 metadata parser in `V1/Defs.lean` uses small FlatBuffers reading steps:
`target`, `readFBTable`, `slot`, `scalar`, `signedScalar`, `absent`,
`reference`, `stringAt`, `optionalString` and `vector`. This module states what
each successful step means as a predicate over the metadata bytes. The
predicates are written in terms of byte reads, not the parser's control flow.
`FlatBuffers/Thms.lean` proves each step returns `.ok` exactly when its
predicate holds.

The predicates fix the bounded profile that the V1 parser accepts. Beyond the
FlatBuffers format itself, it requires:

* a forward `uoffset` of at least 4 and below 2^31, landing inside the buffer;
* 4-byte aligned tables at offset 4 or more, with even, nonzero vtable offsets;
* vtables that do not overlap their table's inline object;
* fields that start at least 4 bytes into the object, are aligned to their own
  width, and end within the object's inline size;
* strings that are 4-byte aligned, NUL-terminated within the buffer, and valid
  UTF-8.

These are restrictions of this profile, not properties of every FlatBuffer.
Composition into the CTable, Column and PrimitiveArray relation is a separate
step. -/

namespace Silmaril.Formats.Feather.V1.FlatBuffers

open Silmaril

/-- The two's-complement value of a `width`-byte little-endian word. -/
def signedValue (width word : Nat) : Int :=
  if word < 2 ^ (8 * width - 1) then (word : Int) else (word : Int) - 2 ^ (8 * width)

/-- The 4-byte word at `position` is a forward `uoffset` to `target`. -/
structure UOffset (bytes : KBytes) (position target : Nat) : Prop where
  word : bytes.readLE position 4 = some (target - position)
  forward : position + 4 ≤ target
  small : target - position < 2 ^ 31
  inside : target < bytes.len

/-- `table` is a FlatBuffers table at `table.start`. The signed `soffset` there
selects its vtable. The vtable has `table.slots` entries and records the inline
object size `table.stop - table.start`. -/
structure TableAt (bytes : KBytes) (table : FBTable) : Prop where
  startAligned : 4 ≤ table.start ∧ table.start % 4 = 0
  soffset : ∃ word, bytes.readLE table.start 4 = some word ∧ word ≠ 0 ∧
    (table.vtable : Int) = table.start - signedValue 4 word
  vtableAligned : 4 ≤ table.vtable ∧ table.vtable % 2 = 0
  vtableSize : bytes.readLE table.vtable 2 = some (4 + 2 * table.slots)
  vtableInside : table.vtable + (4 + 2 * table.slots) ≤ bytes.len
  objectSize : bytes.readLE (table.vtable + 2) 2 = some (table.stop - table.start)
  objectBounds : table.start + 4 ≤ table.stop ∧ table.stop ≤ bytes.len
  disjoint : table.vtable + (4 + 2 * table.slots) ≤ table.start ∨ table.stop ≤ table.vtable

/-- Vtable entry `index` of `table`. An index past the vtable reads as 0. -/
def SlotEntry (bytes : KBytes) (table : FBTable) (index entry : Nat) : Prop :=
  (table.slots ≤ index ∧ entry = 0) ∨
    (index < table.slots ∧ bytes.readLE (table.vtable + 4 + index * 2) 2 = some entry)

/-- Field `index` of `table`, for a field `width` bytes wide: `none` when the
entry is 0, otherwise its absolute position inside the inline object. -/
inductive SlotAt (bytes : KBytes) (table : FBTable) (index width : Nat) : Option Nat → Prop
  | absent : SlotEntry bytes table index 0 → SlotAt bytes table index width none
  | present {entry : Nat} : SlotEntry bytes table index entry → 4 ≤ entry →
      (table.start + entry) % width = 0 → table.start + entry + width ≤ table.stop →
      SlotAt bytes table index width (some (table.start + entry))

/-- An unsigned scalar field. An absent field has the default value 0. -/
inductive ScalarField (bytes : KBytes) (table : FBTable) (index width : Nat) : Nat → Prop
  | default : SlotAt bytes table index width none → ScalarField bytes table index width 0
  | stored {position : Nat} : SlotAt bytes table index width (some position) →
      ScalarField bytes table index width (bytes.read position width)

/-- A signed scalar field whose two's-complement value is the non-negative
`value`. A negative stored value has no witness. -/
def NonnegativeField (bytes : KBytes) (table : FBTable) (index width value : Nat) : Prop :=
  ScalarField bytes table index width value ∧ signedValue width value = value

/-- A union-typed field this profile disallows: its slot is absent. -/
def FieldAbsent (bytes : KBytes) (table : FBTable) (index : Nat) : Prop :=
  SlotAt bytes table index 4 none

/-- An offset field: absent, or a `uoffset` at its slot to `target`. -/
inductive RefField (bytes : KBytes) (table : FBTable) (index : Nat) : Option Nat → Prop
  | absent : SlotAt bytes table index 4 none → RefField bytes table index none
  | present {position target : Nat} : SlotAt bytes table index 4 (some position) →
      UOffset bytes position target → RefField bytes table index (some target)

/-- A FlatBuffers string at `position`: a length word, then that many bytes of
valid UTF-8, then a NUL byte inside the buffer. -/
structure StringAt (bytes : KBytes) (position : Nat) (value : String) : Prop where
  aligned : position % 4 = 0
  length : ∃ count, bytes.readLE position 4 = some count ∧
    position + 4 + count < bytes.len ∧ bytes.read (position + 4 + count) 1 = 0 ∧
    String.fromUTF8? (bytes.slice (position + 4) count).toByteArray = some value

/-- An optional string field. An absent field reads as `""`. -/
inductive StringField (bytes : KBytes) (table : FBTable) (index : Nat) : String → Prop
  | absent : RefField bytes table index none → StringField bytes table index ""
  | present {position : Nat} {value : String} : RefField bytes table index (some position) →
      StringAt bytes position value → StringField bytes table index value

/-- A vector field whose elements are `stride` bytes wide: `count` elements
from `first`. An absent field is the empty vector `(0, 0)`. -/
inductive VectorField (bytes : KBytes) (table : FBTable) (index stride : Nat) :
    Nat → Nat → Prop
  | absent : RefField bytes table index none → VectorField bytes table index stride 0 0
  | present {position count : Nat} : RefField bytes table index (some position) →
      position % 4 = 0 → bytes.readLE position 4 = some count →
      position + 4 + count * stride ≤ bytes.len →
      VectorField bytes table index stride (position + 4) count

end Silmaril.Formats.Feather.V1.FlatBuffers
