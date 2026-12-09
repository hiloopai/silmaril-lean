module

public import Silmaril.Languages.Starlark.Lists.Core.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Lists.StringIndex

/-- Go converts the supplied integer to signed 32 bits *before* testing
bounds in the byte array. Negative offsets denote positions from the end. -/
def Signed (i : Int) : Prop := -2147483648 ≤ i ∧ i ≤ 2147483647

def Selects (i : Int) {length : Nat} (offset : Fin length) : Prop :=
  (0 ≤ i ∧ i = (offset.val : Int)) ∨
    (i < 0 ∧ (length : Int) + i = (offset.val : Int))

inductive Bounds (length : Nat) : Value → Except Error (Fin length) → Prop where
  | nonInteger {value} : (∀ i, value ≠ .scalar (.int i)) → Bounds length value (.error .indexType)
  | overflow {i : Int} : ¬ Signed i → Bounds length (.scalar (.int i)) (.error (.stringIndexOverflow i))
  | outside {i : Int} : Signed i → i < -(length : Int) ∨ (length : Int) ≤ i →
      Bounds length (.scalar (.int i)) (.error (.indexRange i length))
  | selected {i : Int} {offset : Fin length} : Signed i → Selects i offset →
      Bounds length (.scalar (.int i)) (.ok offset)

/-- Read exactly one original byte, retaining its canonical string carrier.
Neither success nor failure changes the heap, frame or iterator ownership. -/
inductive Reads (bytes : Array UInt8) (index : Value) (state : State) : Outcome Value → Prop where
  | invalid {error} : Bounds bytes.size index (.error error) → Reads bytes index state (.error error state)
  | byte {offset : Fin bytes.size} : Bounds bytes.size index (.ok offset) →
      Reads bytes index state (.ok (Value.ofStringBytes #[bytes[offset.val]'(offset.isLt)]) state)

end Silmaril.Languages.Starlark.Lists.StringIndex
