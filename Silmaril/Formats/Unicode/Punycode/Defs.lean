module

public import Silmaril.Formats.Unicode.UTF8.Defs
public import Silmaril.Encoding.Punycode

/-!
# Punycode on code points

RFC 3492 Punycode is a whole-string transformation (not a per-character map): it moves the basic
code points to the front and encodes the insertion positions of the others as generalized
variable-length integers, so one output character depends on the whole input.
`Silmaril.Encoding.Punycode` implements it on `List Nat` with the RFC's parameters and proves
`decode (encode cs) = some cs` (all RFC §7.1 samples are checked there). This module only
adapts it to the code-point types of `Silmaril.Formats.Unicode`:

* `encode`, `decode?`: Punycode on `CodePoint` lists. Bootstring accepts any natural number;
  `decode?` additionally rejects results above `10FFFF`. Surrogate code points are accepted
  (RFC 3492 does not exclude them); IDNA-level restrictions are out of scope.
* `encodeChars`, `decodeChars?`: Punycode of scalar-value strings; `decodeChars?` is the
  scalar-only projection of `decode?`.

References (`references.bib`): `rfc3492`. Lemmas: `Silmaril.Formats.Unicode.Punycode.Thms`.
-/

@[expose] public section

namespace Silmaril.Formats.Unicode.Punycode

/-- Punycode of a code-point string (RFC 3492 §6.3). -/
def encode (cps : List CodePoint) : List Char := Silmaril.Punycode.encode (cps.map (·.val))

/-- Punycode decoding (RFC 3492 §6.2) to code points; `none` on malformed input or a result
above `10FFFF`. -/
def decode? (s : List Char) : Option (List CodePoint) :=
  (Silmaril.Punycode.decode s).bind (·.mapM CodePoint.ofNat?)

/-- Punycode of a scalar-value string. -/
def encodeChars (cs : List Char) : List Char := encode (cs.map CodePoint.ofChar)

/-- Punycode decoding to scalar values; `none` also when a surrogate code point results. -/
def decodeChars? (s : List Char) : Option (List Char) := (decode? s).bind toScalars?

end Silmaril.Formats.Unicode.Punycode

end
