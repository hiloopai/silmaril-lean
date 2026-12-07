module

public import Silmaril.Languages.Starlark.Lists.BinaryRepeat.Defs

public section

namespace Silmaril.Languages.Starlark.Lists.BinaryRepeat

/-- Exactly one bytes operand and one integer operand, in source order. -/
inductive Operands (payload : Array UInt8) (count : Int) : List Value → Prop where
  | bytesLeft : Operands payload count [.bytes payload, .scalar (.int count)]
  | bytesRight : Operands payload count [.scalar (.int count), .bytes payload]

/-- Raw result or first boundary failure in the state reached by the operands.
An empty payload bypasses conversion, and conversion precedes the size check. -/
inductive Copies (state : State) (payload : Array UInt8) (count : Int) : Outcome Value → Prop where
  | empty : payload.size = 0 → Copies state payload count (.ok (.bytes #[]) state)
  | overflow : payload.size ≠ 0 → (count < -2147483648 ∨ 2147483647 < count) →
      Copies state payload count (.error (.repeatCountOutOfRange count) state)
  | limit : payload.size ≠ 0 → -2147483648 ≤ count → count ≤ 2147483647 →
      sequenceSizeLimit < payload.size * count.toNat →
      Copies state payload count (.error (.sequenceSizeLimit (payload.size * count.toNat)) state)
  | copied : payload.size ≠ 0 → -2147483648 ≤ count → count ≤ 2147483647 →
      payload.size * count.toNat ≤ sequenceSizeLimit →
      Copies state payload count
        (.ok (.bytes ((List.replicate count.toNat payload.toList).flatten.toArray)) state)

end Silmaril.Languages.Starlark.Lists.BinaryRepeat
