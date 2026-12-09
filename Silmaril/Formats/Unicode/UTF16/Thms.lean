module

public import Silmaril.Formats.Unicode.UTF16.Defs
public import Silmaril.Formats.Utf16.Defs
import Silmaril.Proofs.Formats.Unicode.UTF16

/-!
# UTF-16 and WTF-16 as variable-width codes on code points: lemmas

* **WTF-16 fidelity and canonicality.** `encode_toCodePoints`: reading any code-unit list as
  code points and writing it back gives the same units (lone surrogates survive);
  `pairFree_toCodePoints`: the code points read are pair-free; `toCodePoints_encode_iff`:
  `toCodePoints` inverts `encode` exactly on pair-free code-point lists. Together
  (`toCodePoints_eq_iff`): `toCodePoints` is a bijection from all code-unit lists onto the
  pair-free code-point lists.
* **Strict UTF-16 factors through `Nat`.** `encodeChar_eq_utf16EncodeChar`: `encodeNat ∘
  Char.toNat` is `Silmaril.Formats.Utf16.encodeChar`; `encode_map_ofChar`. `decode?_eq_some_iff`,
  `decodeOne_eq_some_iff`: the whole-string and single-codeword strict decoders invert it;
  `decode?_isSome_iff`: `decode?` succeeds exactly on `Silmaril.Formats.Utf16.WellFormedUnits`.
* **Bytes and the byte-order mark.** `decodeBytes_eq_some_iff`, `decodeBytes_isSome_iff`
  (exactly `Silmaril.Formats.Utf16.language e`); `decodeScheme_encodeSchemeBOM`: a marked text
  reads back in either byte order; `decodeScheme_encodeBytes_big`: unmarked big-endian text
  reads back when it does not start with `U+FEFF` or `U+FFFE` (the tests show both failures).
-/

@[expose] public section

namespace Silmaril.Formats.Unicode.UTF16

open Silmaril.Formats.Utf16 (Endian serialize units)

theorem encodeNat_lt {v : Nat} (h : v < 0x10000) : encodeNat v = [UInt16.ofNat v] :=
  Silmaril.Proofs.Formats.Unicode.UTF16.encodeNat_lt h

theorem encodeNat_ge {v : Nat} (h : ¬ v < 0x10000) :
    encodeNat v = [UInt16.ofNat (0xD800 + (v - 0x10000) / 0x400),
      UInt16.ofNat (0xDC00 + (v - 0x10000) % 0x400)] :=
  Silmaril.Proofs.Formats.Unicode.UTF16.encodeNat_ge h

theorem encodeCP_unitCP (u : UInt16) : encodeCP (unitCP u) = [u] :=
  Silmaril.Proofs.Formats.Unicode.UTF16.encodeCP_unitCP u

theorem encodeNat_supplementary {hi lo : UInt16} (hh : IsHighSurrogate hi.toNat)
    (hl : IsLowSurrogate lo.toNat) : encodeNat (supplementary hi.toNat lo.toNat) = [hi, lo] :=
  Silmaril.Proofs.Formats.Unicode.UTF16.encodeNat_supplementary hh hl

/-- WTF-16 fidelity: reading any code-unit list as code points loses nothing. -/
theorem encode_toCodePoints (us : List UInt16) : encode (toCodePoints us) = us :=
  Silmaril.Proofs.Formats.Unicode.UTF16.encode_toCodePoints us

theorem toCodePoints_injective : Function.Injective toCodePoints :=
  Silmaril.Proofs.Formats.Unicode.UTF16.toCodePoints_injective

/-- The code points of any code-unit list never contain an adjacent high/low surrogate pair. -/
theorem pairFree_toCodePoints (us : List UInt16) : PairFree (toCodePoints us) :=
  Silmaril.Proofs.Formats.Unicode.UTF16.pairFree_toCodePoints us

/-- On pair-free code points, `toCodePoints` inverts `encode`. -/
theorem toCodePoints_encode {cps : List CodePoint} (hp : PairFree cps) :
    toCodePoints (encode cps) = cps :=
  Silmaril.Proofs.Formats.Unicode.UTF16.toCodePoints_encode hp

theorem toCodePoints_encode_iff {cps : List CodePoint} :
    toCodePoints (encode cps) = cps ↔ PairFree cps :=
  Silmaril.Proofs.Formats.Unicode.UTF16.toCodePoints_encode_iff

theorem toCodePoints_eq_iff {us : List UInt16} {cps : List CodePoint} :
    toCodePoints us = cps ↔ PairFree cps ∧ us = encode cps :=
  Silmaril.Proofs.Formats.Unicode.UTF16.toCodePoints_eq_iff

theorem encodeChar_eq_utf16EncodeChar (c : Char) :
    encodeChar c = Silmaril.Formats.Utf16.encodeChar c :=
  Silmaril.Proofs.Formats.Unicode.UTF16.encodeChar_eq_utf16EncodeChar c

theorem encodeChar_eq_encodeCP (c : Char) : encodeChar c = encodeCP (CodePoint.ofChar c) :=
  Silmaril.Proofs.Formats.Unicode.UTF16.encodeChar_eq_encodeCP c

theorem encode_map_ofChar (cs : List Char) :
    encode (cs.map CodePoint.ofChar) = encodeChars cs :=
  Silmaril.Proofs.Formats.Unicode.UTF16.encode_map_ofChar cs

theorem encodeChars_eq_encodeUnits (cs : List Char) :
    encodeChars cs = Silmaril.Formats.Utf16.encodeUnits cs :=
  Silmaril.Proofs.Formats.Unicode.UTF16.encodeChars_eq_encodeUnits cs

theorem decode?_eq_some_iff {us : List UInt16} {cs : List Char} :
    decode? us = some cs ↔ us = encodeChars cs :=
  Silmaril.Proofs.Formats.Unicode.UTF16.decode?_eq_some_iff

theorem decode?_isSome_iff {us : List UInt16} :
    (decode? us).isSome ↔ Silmaril.Formats.Utf16.WellFormedUnits us :=
  Silmaril.Proofs.Formats.Unicode.UTF16.decode?_isSome_iff

theorem decodeOne_eq_some_iff {us r : List UInt16} {c : Char} :
    decodeOne us = some (c, r) ↔ us = encodeChar c ++ r :=
  Silmaril.Proofs.Formats.Unicode.UTF16.decodeOne_eq_some_iff

theorem decodeBytes_eq_some_iff {e : Endian} {bs : List UInt8} {cs : List Char} :
    decodeBytes e bs = some cs ↔ bs = encodeBytes e cs :=
  Silmaril.Proofs.Formats.Unicode.UTF16.decodeBytes_eq_some_iff

theorem decodeBytes_isSome_iff {e : Endian} {bs : List UInt8} :
    (decodeBytes e bs).isSome ↔ bs ∈ Silmaril.Formats.Utf16.language e :=
  Silmaril.Proofs.Formats.Unicode.UTF16.decodeBytes_isSome_iff

theorem decodeScheme_encodeSchemeBOM (e : Endian) (cs : List Char) :
    decodeScheme (encodeSchemeBOM e cs) = some cs :=
  Silmaril.Proofs.Formats.Unicode.UTF16.decodeScheme_encodeSchemeBOM e cs

/-- Without a byte-order mark, big-endian text reads back under the UTF-16 scheme exactly when
it does not start with `U+FEFF` (read as a mark) or `U+FFFE` (read as a little-endian mark). -/
theorem decodeScheme_encodeBytes_big {cs : List Char}
    (h : cs.head? ≠ some '\uFEFF' ∧ cs.head? ≠ some '\uFFFE') :
    decodeScheme (encodeBytes .big cs) = some cs :=
  Silmaril.Proofs.Formats.Unicode.UTF16.decodeScheme_encodeBytes_big h

end Silmaril.Formats.Unicode.UTF16

end
