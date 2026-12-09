module

public import Silmaril.Formats.Unicode.Punycode.Defs
import Silmaril.Proofs.Formats.Unicode.Punycode

/-!
# Punycode on code points: lemmas

`decode?_encode`, `decodeChars?_encodeChars`: decoding inverts encoding (from
`Silmaril.Punycode.decode_encode`); `encode_injective`; `toNat_lt_of_mem_encode`: the output is
ASCII.
-/

@[expose] public section

namespace Silmaril.Formats.Unicode.Punycode

theorem decode?_encode (cps : List CodePoint) : decode? (encode cps) = some cps :=
  Silmaril.Proofs.Formats.Unicode.Punycode.decode?_encode cps

theorem decodeChars?_encodeChars (cs : List Char) : decodeChars? (encodeChars cs) = some cs :=
  Silmaril.Proofs.Formats.Unicode.Punycode.decodeChars?_encodeChars cs

theorem encode_injective : Function.Injective encode :=
  Silmaril.Proofs.Formats.Unicode.Punycode.encode_injective

theorem toNat_lt_of_mem_encode {cps : List CodePoint} {c : Char} (h : c ∈ encode cps) :
    c.toNat < 0x80 :=
  Silmaril.Proofs.Formats.Unicode.Punycode.toNat_lt_of_mem_encode h

end Silmaril.Formats.Unicode.Punycode

end
