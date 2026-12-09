module

public import Silmaril.Formats.Unicode.UTF32.Defs
import Silmaril.Proofs.Formats.Unicode.UTF32

/-!
# UTF-32: lemmas

* `encodeChar_eq_encodeNat`: the code unit is the scalar value; `decodeUnit?_eq_some_iff`,
  `decode?_eq_some_iff`: decoding inverts encoding and rejects every other code unit
  (surrogates, values above `10FFFF`);
* `units_eq_some_iff`: reading four-byte groups inverts `serialize` in either byte order;
  `decodeBytes_eq_some_iff`;
* `decodeScheme_encodeSchemeBOM`, `decodeScheme_encodeBytes_big`: the UTF-32 scheme reads marked
  text in either byte order, and unmarked big-endian text unless it starts with `U+FEFF`.
-/

@[expose] public section

namespace Silmaril.Formats.Unicode.UTF32

open Silmaril.Formats.Utf16 (Endian)

theorem encodeChar_eq_encodeNat (c : Char) : encodeChar c = encodeNat c.toNat :=
  Silmaril.Proofs.Formats.Unicode.UTF32.encodeChar_eq_encodeNat c

theorem decodeUnit?_eq_some_iff {u : UInt32} {c : Char} : decodeUnit? u = some c ↔ u = c.val :=
  Silmaril.Proofs.Formats.Unicode.UTF32.decodeUnit?_eq_some_iff

theorem decode?_eq_some_iff {us : List UInt32} {cs : List Char} :
    decode? us = some cs ↔ us = encodeChars cs :=
  Silmaril.Proofs.Formats.Unicode.UTF32.decode?_eq_some_iff

theorem unitBytes_readUnit (e : Endian) (a b c d : UInt8) :
    unitBytes e (readUnit e a b c d) = [a, b, c, d] :=
  Silmaril.Proofs.Formats.Unicode.UTF32.unitBytes_readUnit e a b c d

theorem units_serialize (e : Endian) (us : List UInt32) : units e (serialize e us) = some us :=
  Silmaril.Proofs.Formats.Unicode.UTF32.units_serialize e us

theorem units_eq_some_iff {e : Endian} {bs : List UInt8} {us : List UInt32} :
    units e bs = some us ↔ bs = serialize e us :=
  Silmaril.Proofs.Formats.Unicode.UTF32.units_eq_some_iff

theorem decodeBytes_eq_some_iff {e : Endian} {bs : List UInt8} {cs : List Char} :
    decodeBytes e bs = some cs ↔ bs = encodeBytes e cs :=
  Silmaril.Proofs.Formats.Unicode.UTF32.decodeBytes_eq_some_iff

theorem decodeScheme_encodeSchemeBOM (e : Endian) (cs : List Char) :
    decodeScheme (encodeSchemeBOM e cs) = some cs :=
  Silmaril.Proofs.Formats.Unicode.UTF32.decodeScheme_encodeSchemeBOM e cs

/-- Without a byte-order mark, big-endian UTF-32 reads back under the UTF-32 scheme exactly when
the text does not start with `U+FEFF`. -/
theorem decodeScheme_encodeBytes_big {cs : List Char} (h : cs.head? ≠ some '\uFEFF') :
    decodeScheme (encodeBytes .big cs) = some cs :=
  Silmaril.Proofs.Formats.Unicode.UTF32.decodeScheme_encodeBytes_big h

end Silmaril.Formats.Unicode.UTF32

end
