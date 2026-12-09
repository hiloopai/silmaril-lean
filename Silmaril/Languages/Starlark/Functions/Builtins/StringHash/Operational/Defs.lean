module

public import Silmaril.Languages.Starlark.Functions.Builtins.StringHash.Defs

public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists Lists.Iteration

namespace StringHash

/-- Unbounded polynomial in the decoded scalar stream. Reduce the whole
polynomial only at the boundary, unlike the executable's bounded fold. -/
inductive Polynomial : RuneCursor → Int → Int → Prop where
  | done {cursor seed} : RuneSteps cursor none → Polynomial cursor seed seed
  | next {cursor rune rest seed result} : RuneSteps cursor (some (rune, rest)) →
      Polynomial rest (31 * seed + rune.toNat) result → Polynomial cursor seed result

/-- Explicit signed 32-bit representative of the polynomial residue. -/
@[expose] def Represents (polynomial result : Int) : Prop :=
  -2147483648 ≤ result ∧ result < 2147483648 ∧ result % modulus = polynomial % modulus

end StringHash

inductive Hashes (state : State) : Lists.Value → Outcome Lists.Value → Prop where
  | binary (payload : Array UInt8) :
      Hashes state (.bytes payload) (.ok (.scalar (.int (Int.ofNat (Fnv32.residue payload.toList)))) state)
  | text {value bytes polynomial result} : value.stringBytes? = some bytes →
      StringHash.Polynomial ⟨⟨bytes⟩, 0⟩ 0 polynomial → StringHash.Represents polynomial result →
      Hashes state value (.ok (.scalar (.int result)) state)
  | type {value} : value.bytes? = none → value.stringBytes? = none →
      Hashes state value (.error (.builtinType .hash value) state)

end Silmaril.Languages.Starlark.Functions.Builtins
