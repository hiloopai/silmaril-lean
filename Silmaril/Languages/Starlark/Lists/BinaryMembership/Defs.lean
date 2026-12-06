module

public import Silmaril.Languages.Starlark.Lists.Core.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Lists.BinaryMembership

/-- An empty binary needle occurs even in an empty target. Nonempty needles
use the stock contiguous list search over the original, undecoded bytes. -/
def search (target needle : Array UInt8) : Bool :=
  if needle.size = 0 then true
  else if target.size < needle.size then false
  else decide (needle.toList <:+: target.toList)

/-- Validate the needle carrier and any integer width before searching. -/
def contains (target : Array UInt8) : Value → Except Error Bool
  | .bytes needle => .ok (search target needle)
  | .scalar (.int i) =>
    if 0 ≤ i ∧ i < 256 then .ok (target.contains (UInt8.ofNat i.toNat))
    else .error (.bytesMembershipRange i)
  | needle => .error (.bytesMembershipNeedle needle)

/-- A binary match is a contiguous factor, not a subsequence or text match. -/
def Factor (target needle : Array UInt8) : Prop :=
  ∃ pre post, target.toList = pre ++ needle.toList ++ post

/-- Compare the mathematical ordinal of a byte, with no wrapping. -/
def HasOrdinal (target : Array UInt8) (i : Int) : Prop :=
  ∃ byte ∈ target.toList, (byte.toNat : Int) = i

inductive Contains (target : Array UInt8) : Value → Except Error Bool → Prop where
  | binary {needle flag} : (flag = true ↔ Factor target needle) →
      Contains target (.bytes needle) (.ok flag)
  | ordinal {i flag} : 0 ≤ i → i < 256 → (flag = true ↔ HasOrdinal target i) →
      Contains target (.scalar (.int i)) (.ok flag)
  | width {i} : i < 0 ∨ 256 ≤ i →
      Contains target (.scalar (.int i)) (.error (.bytesMembershipRange i))
  | needleType {needle} : (∀ bytes, needle ≠ .bytes bytes) →
      (∀ i, needle ≠ .scalar (.int i)) → Contains target needle (.error (.bytesMembershipNeedle needle))

end Silmaril.Languages.Starlark.Lists.BinaryMembership
