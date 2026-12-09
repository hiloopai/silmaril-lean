module

public import Silmaril.Formats.Sqlite.Jsonb.Json.Defs
import Silmaril.Proofs.Formats.Sqlite.Jsonb.Json

/-! # Faithful JSON tree correspondence theorems for SQLite JSONB

Establishes lossless round-trips between `Silmaril.Formats.Json.Tree.Rfc` and
`Silmaril.Formats.Sqlite.Jsonb.Node` (and through canonical JSONB binary
encoding/decoding), preserving object member order, duplicate keys, exact
`Json.Decimal` numbers, and UTF-16 `Json.Units` (including lone surrogates).
-/

@[expose] public section

namespace Silmaril.Formats.Sqlite.Jsonb.Json

open Silmaril.Formats
open Silmaril.Formats.Sqlite.Jsonb
open Silmaril.Formats.Json (Decimal Units Tree)

/-- Every `natDigits n` is non-empty. -/
theorem natDigits_nonempty (n : Nat) : natDigits n ≠ [] :=
  Silmaril.Proofs.Formats.Sqlite.Jsonb.Json.natDigits_nonempty n

/-- Every byte in `natDigits n` is an ASCII decimal digit. -/
theorem natDigits_all_digit (n : Nat) : (natDigits n).all isAsciiDigit = true :=
  Silmaril.Proofs.Formats.Sqlite.Jsonb.Json.natDigits_all_digit n

/-- Exact base-10 digit encode/decode round-trip for all `Nat`. -/
theorem parseNatDigits?_natDigits (n : Nat) : parseNatDigits? (natDigits n) = some n :=
  Silmaril.Proofs.Formats.Sqlite.Jsonb.Json.parseNatDigits?_natDigits n

/-- Every `unitsToTextJBytes` payload is valid `JSONB_TEXTJ` (including lone surrogates). -/
theorem validTextJPayload_unitsToTextJBytes (units : Units) :
    validTextJPayload (unitsToTextJBytes units).toList = true :=
  Silmaril.Proofs.Formats.Sqlite.Jsonb.Json.validTextJPayload_unitsToTextJBytes units

/-- Exact UTF-16 `Json.Units` round-trip through `JSONB_TEXTJ` (including lone surrogates). -/
theorem textToUnits?_unitsToTextJBytes (units : Units) :
    textToUnits? .textJ (unitsToTextJBytes units) = some units :=
  Silmaril.Proofs.Formats.Sqlite.Jsonb.Json.textToUnits?_unitsToTextJBytes units

/-- Every `intDecimalBytes d` payload is valid `JSONB_INT`. -/
theorem validIntPayload_intDecimalBytes (d : Decimal) :
    validIntPayload (intDecimalBytes d).toList = true :=
  Silmaril.Proofs.Formats.Sqlite.Jsonb.Json.validIntPayload_intDecimalBytes d

/-- Every `floatDecimalBytes d` payload is valid `JSONB_FLOAT`. -/
theorem validFloatPayload_floatDecimalBytes (d : Decimal) :
    validFloatPayload true (floatDecimalBytes d).toList = true :=
  Silmaril.Proofs.Formats.Sqlite.Jsonb.Json.validFloatPayload_floatDecimalBytes d

/-- Exact `Json.Decimal` round-trip through `JSONB_INT` when `d.exponent = 0`. -/
theorem parseIntDecimal?_intDecimalBytes {d : Decimal} (hexp : d.exponent = 0) :
    parseIntDecimal? (intDecimalBytes d) = some d :=
  Silmaril.Proofs.Formats.Sqlite.Jsonb.Json.parseIntDecimal?_intDecimalBytes hexp

/-- Exact `Json.Decimal` round-trip through `JSONB_FLOAT`. -/
theorem parseFloatDecimal?_floatDecimalBytes {d : Decimal} :
    parseFloatDecimal? (floatDecimalBytes d) = some d :=
  Silmaril.Proofs.Formats.Sqlite.Jsonb.Json.parseFloatDecimal?_floatDecimalBytes

/-- Unconditional lossless round-trip `Tree.Rfc → Node → Tree.Rfc`.
Preserves object member order, duplicate keys, `-0`, arbitrary-precision
decimals, and lone surrogates. -/
theorem toJsonTree?_ofJsonTree (t : Tree.Rfc) :
    toJsonTree? (ofJsonTree t) = some t :=
  Silmaril.Proofs.Formats.Sqlite.Jsonb.Json.toJsonTree?_ofJsonTree t

/-- `ofJsonTree` is injective on `Tree.Rfc`. -/
theorem ofJsonTree_injective {t₁ t₂ : Tree.Rfc} (h : ofJsonTree t₁ = ofJsonTree t₂) :
    t₁ = t₂ :=
  Silmaril.Proofs.Formats.Sqlite.Jsonb.Json.ofJsonTree_injective h

/-- Any `Tree.Rfc` whose JSONB embedding fits within `depthLimit` and `2^32` bytes
is a well-formed `Jsonb.Node`. -/
theorem ofJsonTree_wellFormed {t : Tree.Rfc} {depthLimit : Nat}
    (hd : (ofJsonTree t).depth ≤ depthLimit)
    (hsz : (ofJsonTree t).encodeList.length < 2 ^ 32) :
    (ofJsonTree t).WellFormed depthLimit :=
  Silmaril.Proofs.Formats.Sqlite.Jsonb.Json.ofJsonTree_wellFormed hd hsz

/-- End-to-end binary round-trip: `Tree.Rfc → Node → Bytes → Node → Tree.Rfc`. -/
theorem decode_encode_ofJsonTree {t : Tree.Rfc}
    (hd : (ofJsonTree t).depth ≤ maxDepth)
    (hsz : (ofJsonTree t).encodeList.length < 2 ^ 32) :
    decode (encode (ofJsonTree t)) = .ok (ofJsonTree t) ∧
    (decode? (encode (ofJsonTree t))).bind toJsonTree? = some t :=
  Silmaril.Proofs.Formats.Sqlite.Jsonb.Json.decode_encode_ofJsonTree hd hsz

end Silmaril.Formats.Sqlite.Jsonb.Json
