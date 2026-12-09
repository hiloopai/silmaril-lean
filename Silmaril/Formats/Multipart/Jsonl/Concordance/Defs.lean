module

public import Silmaril.Formats.Multipart.Jsonl.Defs

/-! The local witnesses composed by generated JSONL pages and source concordances. -/

@[expose] public section
namespace Silmaril.Formats.Multipart.Jsonl

/-- The maximum number of bytes in a literal checked against a captured slice. -/
def sourceChunkSize : Nat := 32

/-- A byte slice captured by the elaborator, with its absolute origin. -/
structure SourceSlice where
  start : Nat
  bytes : List UInt8

/-- A checked half-open interval with identical source and page bytes. -/
structure Covers (start stop : Nat) (source page : List UInt8) : Prop where
  length_eq : start + source.length = stop
  bytes_eq : source = page

/-- Consecutive group ordinals and item ranges. Append requires matching endpoints
in both coordinates. The list contains exactly the entries of the composed blocks. -/
inductive GroupSequence : Nat → Nat → Nat → Nat → List GroupRef → Prop where
  | empty (ordinal item : Nat) : GroupSequence ordinal ordinal item item []
  | single (ref : GroupRef) (nonempty : 0 < ref.group.itemCount) :
      GroupSequence ref.group.ordinal (ref.group.ordinal + 1)
        ref.group.firstItem.value (ref.group.firstItem.value + ref.group.itemCount) [ref]
  | append {first mid stop itemFirst itemMid itemStop : Nat} {left right : List GroupRef}
      (before : GroupSequence first mid itemFirst itemMid left)
      (after : GroupSequence mid stop itemMid itemStop right) :
      GroupSequence first stop itemFirst itemStop (left ++ right)

/-- A decoded sequence ending at an LF boundary, with absolute successor coordinates.
The equality also holds with an arbitrary suffix, including a failing suffix parse. -/
def Prefix (item start next stop : Nat) (wire : List UInt8) (records : List Record) : Prop :=
  ∀ tail, parse ⟨item⟩ ⟨start⟩ (wire ++ tail) =
    (parse ⟨next⟩ ⟨stop⟩ tail).map (records ++ ·)

end Silmaril.Formats.Multipart.Jsonl
