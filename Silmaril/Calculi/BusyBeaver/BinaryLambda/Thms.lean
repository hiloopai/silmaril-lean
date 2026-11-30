module

public import Silmaril.Calculi.BusyBeaver.BinaryLambda.Defs
import Silmaril.Proofs.Calculi.BusyBeaver.BinaryLambda.Codec

public section

namespace Silmaril.Calculi.BusyBeaver.BinaryLambda

/-- Parsing an encoded term leaves any appended suffix intact. -/
@[simp] theorem parsePrefix_encode_append (term : Term) (rest : List Bool) :
    parsePrefix (encode term ++ rest) = some (term, rest) :=
  Proofs.parsePrefix_encode_append term rest

@[simp] theorem parsePrefix_encode (term : Term) :
    parsePrefix (encode term) = some (term, []) := by
  simpa only [List.append_nil] using parsePrefix_encode_append term []

/-- Every successful prefix parse accounts for exactly the original input. -/
theorem parsePrefix_eq_some_iff {bits rest : List Bool} {term : Term} :
    parsePrefix bits = some (term, rest) ↔ bits = encode term ++ rest :=
  Proofs.parsePrefix_eq_some_iff

/-- Prefix parsing fails exactly when no complete code starts the input. -/
theorem parsePrefix_eq_none_iff {bits : List Bool} :
    parsePrefix bits = none ↔ ∀ term rest, bits ≠ encode term ++ rest := by
  simp only [Option.eq_none_iff_forall_ne_some, Prod.forall, ne_eq, parsePrefix_eq_some_iff]

/-- Exact decoding succeeds precisely on the serialization of the returned term. -/
theorem decode_eq_some_iff {bits : List Bool} {term : Term} :
    decode bits = some term ↔ bits = encode term :=
  Proofs.decode_eq_some_iff

@[simp] theorem decode_encode (term : Term) : decode (encode term) = some term :=
  decode_eq_some_iff.mpr rfl

/-- Exact decoding fails precisely when the whole input is no term's code. -/
theorem decode_eq_none_iff {bits : List Bool} :
    decode bits = none ↔ ∀ term, bits ≠ encode term := by
  simp only [Option.eq_none_iff_forall_ne_some, ne_eq, decode_eq_some_iff]

end Silmaril.Calculi.BusyBeaver.BinaryLambda
