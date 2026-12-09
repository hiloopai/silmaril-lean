module

public import Silmaril.Languages.Starlark.Functions.Builtins.StringHash.Operational.Defs
import Silmaril.Proofs.Languages.Starlark.Functions.Builtins.StringHash
import Silmaril.Languages.Starlark.Lists.Fnv32.Thms

public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists Lists.Iteration

/-- The streamed bounded word is the residue of the independent polynomial. -/
theorem StringHash.scan_remainder {cursor : RuneCursor} {seed polynomial : Int} (read : Polynomial cursor seed polynomial)
    (word : Int) (same : word % modulus = seed % modulus) : scan cursor word = polynomial % modulus :=
  Proofs.Languages.Starlark.Functions.Builtins.scan_remainder read word same

theorem StringHash.polynomial_exists (cursor : RuneCursor) (seed : Int) : ∃ polynomial, Polynomial cursor seed polynomial :=
  Proofs.Languages.Starlark.Functions.Builtins.polynomial_exists cursor seed

theorem StringHash.represents_iff (polynomial result : Int) : Represents polynomial result ↔ signed (polynomial % modulus) = result :=
  Proofs.Languages.Starlark.Functions.Builtins.represents_iff polynomial result

theorem hashes_iff (state : State) (value : Lists.Value) (out : Outcome Lists.Value) :
    Hashes state value out ↔ hashAt value state = out :=
  Proofs.Languages.Starlark.Functions.Builtins.hashes_iff state value out

/-- The public result widens the residue without signed reinterpretation. -/
theorem binaryHash_unsigned (payload : Array UInt8) :
    binaryHash payload = Int.ofNat (Fnv32.residue payload.toList) := by
  unfold binaryHash
  rw [Fnv32.word_toNat]

/-- No heap cell, frame slot or iterator guard changes at dispatch. -/
theorem hashAt_state (value : Lists.Value) (state : State) :
    match hashAt value state with | .ok _ next | .error _ next => next = state := by
  unfold hashAt; cases hashResult value <;> rfl

end Silmaril.Languages.Starlark.Functions.Builtins
