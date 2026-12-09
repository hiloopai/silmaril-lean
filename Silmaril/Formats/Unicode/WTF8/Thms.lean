module

public import Silmaril.Formats.Unicode.WTF8.Defs
import Silmaril.Proofs.Formats.Unicode.WTF8

/-!
# WTF-8: lemmas

* `decode?_eq_some_iff`, `isWellFormed_iff`: `decode?` succeeds exactly on the generalized
  UTF-8 of pair-free code-point strings, and the executable check decides `IsWellFormed`;
* **the bijection with WTF-16**: `toWTF16?_ofWTF16` (every code-unit list survives the trip
  through WTF-8, lone surrogates included), `toWTF16?_eq_some_iff` and `ofWTF16_isWellFormed`
  (every WTF-8 string is the image of exactly one code-unit list);
* **UTF-8 inside WTF-8**: `encode_map_ofChar`, `decode?_encodeChars`; **scalar projections**:
  `toScalars?_eq_decodeStrict` (the exact projection is strict UTF-8 decoding, so a WTF-8
  string projects exactly when it is UTF-8), `toScalarsLossy_encodeChars`;
* **concatenation**: `toWTF16?_concat` (WTF-8 concatenation is WTF-16 concatenation),
  `concat_isWellFormed`, and `concat_eq_append` (it is byte concatenation unless the junction is
  a high surrogate followed by a low one; the tests show that case).
-/

@[expose] public section

namespace Silmaril.Formats.Unicode.WTF8

theorem decode?_eq_some_iff {bs : List UInt8} {cps : List CodePoint} :
    decode? bs = some cps ↔ PairFree cps ∧ bs = encode cps :=
  Silmaril.Proofs.Formats.Unicode.WTF8.decode?_eq_some_iff

theorem isWellFormed_iff {bs : List UInt8} : isWellFormed bs = true ↔ IsWellFormed bs :=
  Silmaril.Proofs.Formats.Unicode.WTF8.isWellFormed_iff

theorem decode?_encode {cps : List CodePoint} (h : PairFree cps) :
    decode? (encode cps) = some cps :=
  Silmaril.Proofs.Formats.Unicode.WTF8.decode?_encode h

theorem decode?_ofWTF16 (us : List UInt16) :
    decode? (ofWTF16 us) = some (UTF16.toCodePoints us) :=
  Silmaril.Proofs.Formats.Unicode.WTF8.decode?_ofWTF16 us

theorem ofWTF16_isWellFormed (us : List UInt16) : IsWellFormed (ofWTF16 us) :=
  Silmaril.Proofs.Formats.Unicode.WTF8.ofWTF16_isWellFormed us

theorem toWTF16?_ofWTF16 (us : List UInt16) : toWTF16? (ofWTF16 us) = some us :=
  Silmaril.Proofs.Formats.Unicode.WTF8.toWTF16?_ofWTF16 us

theorem ofWTF16_of_toWTF16? {bs : List UInt8} {us : List UInt16} (h : toWTF16? bs = some us) :
    ofWTF16 us = bs :=
  Silmaril.Proofs.Formats.Unicode.WTF8.ofWTF16_of_toWTF16? h

theorem toWTF16?_eq_some_iff {bs : List UInt8} {us : List UInt16} :
    toWTF16? bs = some us ↔ bs = ofWTF16 us :=
  Silmaril.Proofs.Formats.Unicode.WTF8.toWTF16?_eq_some_iff

theorem ofWTF16_injective : Function.Injective ofWTF16 :=
  Silmaril.Proofs.Formats.Unicode.WTF8.ofWTF16_injective

theorem encode_map_ofChar (cs : List Char) :
    encode (cs.map CodePoint.ofChar) = UTF8.encodeChars cs :=
  Silmaril.Proofs.Formats.Unicode.WTF8.encode_map_ofChar cs

theorem decode?_encodeChars (cs : List Char) :
    decode? (UTF8.encodeChars cs) = some (cs.map CodePoint.ofChar) :=
  Silmaril.Proofs.Formats.Unicode.WTF8.decode?_encodeChars cs

theorem toScalars?_eq_decodeStrict (bs : List UInt8) :
    WTF8.toScalars? bs = UTF8.decodeStrict bs :=
  Silmaril.Proofs.Formats.Unicode.WTF8.toScalars?_eq_decodeStrict bs

theorem toScalarsLossy_encodeChars (cs : List Char) :
    WTF8.toScalarsLossy (UTF8.encodeChars cs) = some cs :=
  Silmaril.Proofs.Formats.Unicode.WTF8.toScalarsLossy_encodeChars cs

theorem concat_eq_some {a b : List UInt8} {x y : List UInt16} (ha : toWTF16? a = some x)
    (hb : toWTF16? b = some y) : concat a b = some (ofWTF16 (x ++ y)) :=
  Silmaril.Proofs.Formats.Unicode.WTF8.concat_eq_some ha hb

theorem concat_isWellFormed {a b c : List UInt8} (h : concat a b = some c) : IsWellFormed c :=
  Silmaril.Proofs.Formats.Unicode.WTF8.concat_isWellFormed h

/-- Concatenation of WTF-8 strings is concatenation of their WTF-16 strings. -/
theorem toWTF16?_concat {a b : List UInt8} {x y : List UInt16} (ha : toWTF16? a = some x)
    (hb : toWTF16? b = some y) : (concat a b).bind toWTF16? = some (x ++ y) :=
  Silmaril.Proofs.Formats.Unicode.WTF8.toWTF16?_concat ha hb

/-- When the junction is not a high surrogate followed by a low one, WTF-8 concatenation is byte
concatenation. -/
theorem concat_eq_append {a b : List UInt8} {p q : List CodePoint} (ha : decode? a = some p)
    (hb : decode? b = some q)
    (hj : ∀ x ∈ p.getLast?, ∀ y ∈ q.head?, ¬ (IsHighSurrogate x.val ∧ IsLowSurrogate y.val)) :
    concat a b = some (a ++ b) :=
  Silmaril.Proofs.Formats.Unicode.WTF8.concat_eq_append ha hb hj

end Silmaril.Formats.Unicode.WTF8

end
