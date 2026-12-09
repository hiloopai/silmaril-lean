module

public import Silmaril.Formats.Unicode.TextDecoder.Defs
public import Silmaril.Formats.TextDecoder.Partial.Defs
public import Silmaril.Formats.TextDecoder.Instances.Thms
public import Silmaril.Formats.TextDecoder.Pipeline.Thms
import Silmaril.Proofs.Formats.Unicode.TextDecoder
public import Silmaril.Formats.Unicode.Punycode.Thms

/-!
# `Formats.Unicode` as `Formats.TextDecoder` objects: equations

* The foundation's decoders are the `Formats.Unicode` ones: `utf8Dec = utf8StrictDec`,
  `utf8Codeword` agrees, `utf16Dec be = utf16BytesDec` (with `true` ↦ `.big`),
  `uint32Char = UTF32.decodeUnit?`, and `natChar` factors through code points
  (`CodePoint.ofNat?`, then `CodePoint.toChar?`).
* Codeword decoders accept exactly one strict codeword.
* The strict WTF-8 projection is strict UTF-8; the lossy one extends it.
* **Renamings through `natChar`** (strict: rejections go to rejections):
  `utf8CodewordToNat`, `utf16CodewordToNat` (decode the generalized codeword to its number, or
  `rejectedCode`), `natToUtf8Codeword`, `natToUtf16Codeword`, `natToUInt32` (encode a number;
  surrogates become encoded surrogates, which the strict decoders reject). With the foundation's
  `uint32ToNat`, UTF-8, UTF-16 and UTF-32 codewords and `natChar` map to each other in both
  directions, so they decode exactly the same characters.
* **Byte order:** `utf16UnitsToBytes e`, `utf32UnitToBytes e` serialize a codeword in byte order
  `e`.
* **Whole text from codewords:** `partialCharsToText` of a codeword decoder on the codewords of
  `cs` is `String.ofList cs` (`partialCharsToText_of_dec`).
* **WTF-8 and WTF-16** (code-point target): `wtf16ToWtf8` is a strict renaming (`ofWTF16`).
  The reverse `wtf8ToWtf16Lax` is only lax: `wtf16Dec` is total and `wtf8Dec` is not, so no
  strict renaming exists (`isEmpty_wtf8Dec_hom_wtf16Dec`). Its domain is the well-formed WTF-8
  strings, where it inverts `ofWTF16`.
-/

public section

namespace Silmaril.Formats.Unicode.Decoders

open Silmaril.Formats.TextDecoder
open CategoryTheory
open Silmaril.Formats.Utf16 (Endian)

theorem utf8Dec_eq_utf8StrictDec : utf8Dec = utf8StrictDec :=
  Silmaril.Proofs.Formats.Unicode.TextDecoder.utf8Dec_eq_utf8StrictDec

theorem utf8Dec_eq_some_iff {b : List UInt8} {s : String} :
    utf8Dec b = some s ↔ b = UTF8.encodeChars s.toList :=
  Silmaril.Proofs.Formats.Unicode.TextDecoder.utf8Dec_eq_some_iff

theorem utf8Codeword_eq_some_iff {b : List UInt8} {c : Char} :
    utf8Codeword b = some c ↔ b = UTF8.encodeChar c :=
  Silmaril.Proofs.Formats.Unicode.TextDecoder.utf8Codeword_eq_some_iff

/-- The foundation's `utf8Codeword` (through `String.fromUTF8?`) is `Decoders.utf8Codeword`. -/
theorem utf8Codeword_eq : Silmaril.Formats.TextDecoder.utf8Codeword = utf8Codeword :=
  Silmaril.Proofs.Formats.Unicode.TextDecoder.utf8Codeword_eq

theorem utf16Codeword_eq_some_iff {us : List UInt16} {c : Char} :
    utf16Codeword us = some c ↔ us = UTF16.encodeChar c :=
  Silmaril.Proofs.Formats.Unicode.TextDecoder.utf16Codeword_eq_some_iff

theorem utf16_eq_encodeBytes (be : Bool) (s : String) :
    Silmaril.Unicode.utf16 be s = UTF16.encodeBytes (if be then .big else .little) s.toList :=
  Silmaril.Proofs.Formats.Unicode.TextDecoder.utf16_eq_encodeBytes be s

/-- The foundation's `utf16Dec` is strict UTF-16BE/LE with no byte-order-mark handling. -/
theorem utf16Dec_eq (be : Bool) : utf16Dec be = utf16BytesDec (if be then .big else .little) :=
  Silmaril.Proofs.Formats.Unicode.TextDecoder.utf16Dec_eq be

theorem uint32Char_eq : uint32Char = UTF32.decodeUnit? :=
  Silmaril.Proofs.Formats.Unicode.TextDecoder.uint32Char_eq

/-- `natChar` is `Nat → CodePoint` (partial, the codespace) then the scalar projection. -/
theorem natChar_eq (n : Nat) : natChar n = (CodePoint.ofNat? n).bind CodePoint.toChar? :=
  Silmaril.Proofs.Formats.Unicode.TextDecoder.natChar_eq n

theorem wtf8StrictDec_eq : wtf8StrictDec = utf8StrictDec :=
  Silmaril.Proofs.Formats.Unicode.TextDecoder.wtf8StrictDec_eq

/-- Lossy WTF-8 extends strict UTF-8 in the decoder order: on UTF-8 input they agree. -/
theorem utf8Dec_le_wtf8LossyDec : PDec.of utf8Dec ≤ PDec.of wtf8LossyDec :=
  Silmaril.Proofs.Formats.Unicode.TextDecoder.utf8Dec_le_wtf8LossyDec

theorem exactlyOne_eq_some_iff {σ α : Type} {step : List σ → Option (α × List σ)}
    {enc : α → List σ} (h : ∀ b r a, step b = some (a, r) ↔ b = enc a ++ r)
    {b : List σ} {a : α} : exactlyOne step b = some a ↔ b = enc a :=
  Silmaril.Proofs.Formats.Unicode.TextDecoder.exactlyOne_eq_some_iff h

/-! ## Renamings through `natChar` -/

theorem natChar_val (cp : CodePoint) : natChar cp.val = cp.toChar? :=
  Silmaril.Proofs.Formats.Unicode.TextDecoder.natChar_val cp

theorem natChar_rejectedCode : natChar rejectedCode = none :=
  Silmaril.Proofs.Formats.Unicode.TextDecoder.natChar_rejectedCode

/-- Strict UTF-8 codeword = generalized codeword, then its number, then `natChar`. -/
theorem utf8Codeword_eq_natChar (b : List UInt8) :
    utf8Codeword b = natChar (codeOrReject (utf8CPCodeword b)) :=
  Silmaril.Proofs.Formats.Unicode.TextDecoder.utf8Codeword_eq_natChar b

/-- Strict UTF-16 codeword = WTF-16 code point, then its number, then `natChar`. -/
theorem utf16Codeword_eq_natChar (us : List UInt16) :
    utf16Codeword us = natChar (codeOrReject (utf16CPCodeword us)) :=
  Silmaril.Proofs.Formats.Unicode.TextDecoder.utf16Codeword_eq_natChar us

theorem utf8OfNat_codeword (n : Nat) : utf8Codeword (utf8OfNat n) = natChar n :=
  Silmaril.Proofs.Formats.Unicode.TextDecoder.utf8OfNat_codeword n

theorem utf16OfNat_codeword (n : Nat) : utf16Codeword (utf16OfNat n) = natChar n :=
  Silmaril.Proofs.Formats.Unicode.TextDecoder.utf16OfNat_codeword n

theorem utf32OfNat_unit (n : Nat) : uint32Char (utf32OfNat n) = natChar n :=
  Silmaril.Proofs.Formats.Unicode.TextDecoder.utf32OfNat_unit n

theorem utf32UnitDec_eq : utf32UnitDec = uint32CharDec :=
  Silmaril.Proofs.Formats.Unicode.TextDecoder.utf32UnitDec_eq

/-- UTF-8 codewords are code points. -/
@[expose] def utf8CodewordToNat : utf8CodewordDec ⟶ natCharDec :=
  ⟨fun b => codeOrReject (utf8CPCodeword b), fun b => (utf8Codeword_eq_natChar b).symm⟩

/-- Code points are UTF-8 codewords. -/
@[expose] def natToUtf8Codeword : natCharDec ⟶ utf8CodewordDec :=
  ⟨utf8OfNat, utf8OfNat_codeword⟩

/-- UTF-16 codewords are code points. -/
@[expose] def utf16CodewordToNat : utf16CodewordDec ⟶ natCharDec :=
  ⟨fun us => codeOrReject (utf16CPCodeword us), fun us => (utf16Codeword_eq_natChar us).symm⟩

/-- Code points are UTF-16 codewords. -/
@[expose] def natToUtf16Codeword : natCharDec ⟶ utf16CodewordDec :=
    ⟨utf16OfNat, utf16OfNat_codeword⟩

/-- Code points are UTF-32 code units (the reverse of the foundation's `uint32ToNat`). -/
@[expose] def natToUInt32 : natCharDec ⟶ uint32CharDec := ⟨utf32OfNat, utf32OfNat_unit⟩

/-! ## Canonical domains and isomorphisms on them -/

theorem domMap_ren_mem {X Y : PCharDecoder} (f : X ⟶ Y) (a : Dom X) :
    (Y.dec (f.ren a.1)).isSome :=
  Silmaril.Proofs.Formats.Unicode.TextDecoder.domMap_ren_mem f a

theorem domMap_comm {X Y : PCharDecoder} (f : X ⟶ Y) (a : Dom X) :
    (Y.dec (f.ren a.1)).get (domMap_ren_mem f a) = (X.dec a.1).get a.2 :=
  Silmaril.Proofs.Formats.Unicode.TextDecoder.domMap_comm f a

/-- A strict renaming restricts to the canonical domains. -/
@[expose] def domMap {X Y : PCharDecoder} (f : X ⟶ Y) : domDec X ⟶ domDec Y :=
  ⟨fun a => ⟨f.ren a.1, domMap_ren_mem f a⟩, domMap_comm f⟩

/-- Restriction to canonical domains is a functor `PCharDecoder ⥤ CharDecoder`. -/
@[expose] def domFunctor : PCharDecoder ⥤ CharDecoder where
  obj := domDec
  map := domMap
  map_id _ := Decoder.hom_ext rfl
  map_comp _ _ := Decoder.hom_ext rfl

theorem domDec_injective {X : PCharDecoder} (h : InjOnDom X.dec) :
    Function.Injective (domDec X).dec :=
  Silmaril.Proofs.Formats.Unicode.TextDecoder.domDec_injective h

/-- The canonical domain of a uniquely representing decoder, as an injective decoder. -/
@[expose] def domInj (X : PCharDecoder) (h : InjOnDom X.dec) : InjCharDecoder :=
  ⟨domDec X, domDec_injective h⟩

theorem injOnDom_utf8Codeword : InjOnDom utf8Codeword :=
  Silmaril.Proofs.Formats.Unicode.TextDecoder.injOnDom_utf8Codeword

theorem injOnDom_utf16Codeword : InjOnDom utf16Codeword :=
  Silmaril.Proofs.Formats.Unicode.TextDecoder.injOnDom_utf16Codeword

theorem injOnDom_uint32Char : InjOnDom uint32Char :=
  Silmaril.Proofs.Formats.Unicode.TextDecoder.injOnDom_uint32Char

/-- Scalar values as numbers (`Dom natCharDec`). -/
@[expose] def scalarInj : InjCharDecoder := domInj natCharDec injOnDom_natChar

/-- Strict UTF-8 codewords (`Dom utf8CodewordDec`). -/
@[expose] def utf8WordInj : InjCharDecoder := domInj utf8CodewordDec injOnDom_utf8Codeword

/-- Strict UTF-16 codewords (`Dom utf16CodewordDec`). -/
@[expose] def utf16WordInj : InjCharDecoder := domInj utf16CodewordDec injOnDom_utf16Codeword

/-- Valid UTF-32 code units (`Dom uint32CharDec`). -/
@[expose] def utf32UnitInj : InjCharDecoder := domInj uint32CharDec injOnDom_uint32Char

/-- Strict UTF-8 codewords are scalar values: the restrictions of `utf8CodewordToNat` and
`natToUtf8Codeword`. Neither sentinel is reached on these domains. -/
@[expose] def utf8ScalarIso : utf8WordInj ≅ scalarInj where
  hom := ObjectProperty.homMk (domMap utf8CodewordToNat)
  inv := ObjectProperty.homMk (domMap natToUtf8Codeword)
  hom_inv_id := Subsingleton.elim _ _
  inv_hom_id := Subsingleton.elim _ _

/-- Strict UTF-16 codewords are scalar values. -/
@[expose] def utf16ScalarIso : utf16WordInj ≅ scalarInj where
  hom := ObjectProperty.homMk (domMap utf16CodewordToNat)
  inv := ObjectProperty.homMk (domMap natToUtf16Codeword)
  hom_inv_id := Subsingleton.elim _ _
  inv_hom_id := Subsingleton.elim _ _

/-- Valid UTF-32 code units are scalar values (`uint32ToNat` and `natToUInt32`). -/
@[expose] def utf32ScalarIso : utf32UnitInj ≅ scalarInj where
  hom := ObjectProperty.homMk (domMap uint32ToNat)
  inv := ObjectProperty.homMk (domMap natToUInt32)
  hom_inv_id := Subsingleton.elim _ _
  inv_hom_id := Subsingleton.elim _ _

/-! ## Byte order -/

theorem utf16ByteCodeword_serialize (e : Endian) (us : List UInt16) :
    utf16ByteCodeword e (Silmaril.Formats.Utf16.serialize e us) = utf16Codeword us :=
  Silmaril.Proofs.Formats.Unicode.TextDecoder.utf16ByteCodeword_serialize e us

theorem utf16ByteCodeword_eq_some_iff {e : Endian} {b : List UInt8} {c : Char} :
    utf16ByteCodeword e b = some c ↔
      b = Silmaril.Formats.Utf16.serialize e (UTF16.encodeChar c) :=
  Silmaril.Proofs.Formats.Unicode.TextDecoder.utf16ByteCodeword_eq_some_iff

theorem utf32ByteCodeword_unitBytes (e : Endian) (u : UInt32) :
    utf32ByteCodeword e (UTF32.unitBytes e u) = UTF32.decodeUnit? u :=
  Silmaril.Proofs.Formats.Unicode.TextDecoder.utf32ByteCodeword_unitBytes e u

/-- A UTF-16 codeword in byte order `e`. -/
@[expose] def utf16UnitsToBytes (e : Endian) : utf16CodewordDec ⟶ utf16ByteCodewordDec e :=
  ⟨Silmaril.Formats.Utf16.serialize e, utf16ByteCodeword_serialize e⟩

/-- A UTF-32 code unit in byte order `e`. -/
@[expose] def utf32UnitToBytes (e : Endian) : utf32UnitDec ⟶ utf32ByteCodewordDec e :=
  ⟨UTF32.unitBytes e, utf32ByteCodeword_unitBytes e⟩

/-! ## Whole text from codewords -/

/-- Decoding the codewords of `cs` one by one and concatenating gives `cs`. -/
theorem partialCharsToText_of_dec (X : PCharDecoder) (enc : Char → X.Src)
    (h : ∀ c, X.dec (enc c) = some c) (cs : List Char) :
    (partialCharsToText.obj X).dec (cs.map enc) = some (String.ofList cs) :=
  Silmaril.Proofs.Formats.Unicode.TextDecoder.partialCharsToText_of_dec X enc h cs

theorem utf8StrictDec_encodeChars (cs : List Char) :
    utf8StrictDec (UTF8.encodeChars cs) = some (String.ofList cs) :=
  Silmaril.Proofs.Formats.Unicode.TextDecoder.utf8StrictDec_encodeChars cs

/-! ## WTF-8 and WTF-16 -/

theorem wtf8_decode?_ofWTF16 (us : List UInt16) :
    WTF8.decode? (WTF8.ofWTF16 us) = some (UTF16.toCodePoints us) :=
  Silmaril.Proofs.Formats.Unicode.TextDecoder.wtf8_decode?_ofWTF16 us

/-- WTF-16 to WTF-8 is a strict renaming. -/
@[expose] def wtf16ToWtf8 : wtf16Dec ⟶ wtf8Dec :=
  ⟨WTF8.ofWTF16, fun us => wtf8_decode?_ofWTF16 us⟩

theorem wtf8ToWtf16_preserves :
    Extends WTF8.decode? (fun bs => some (UTF16.toCodePoints ((WTF8.toWTF16? bs).getD []))) :=
  Silmaril.Proofs.Formats.Unicode.TextDecoder.wtf8ToWtf16_preserves

/-- WTF-8 to WTF-16 is a lax renaming: it is correct on well-formed WTF-8 (the domain of
`wtf8Dec`), and ill-formed input is sent to the empty WTF-16 string. -/
@[expose] def wtf8ToWtf16Lax : (⟨wtf8Dec⟩ : LaxDecoder (List CodePoint)) ⟶ ⟨wtf16Dec⟩ :=
  ⟨fun bs => (WTF8.toWTF16? bs).getD [],
    wtf8ToWtf16_preserves⟩

/-- No strict renaming from WTF-8 to WTF-16: `[0xFF]` is rejected, and `wtf16Dec` rejects
nothing. -/
theorem isEmpty_wtf8Dec_hom_wtf16Dec : IsEmpty (wtf8Dec ⟶ wtf16Dec) :=
  Silmaril.Proofs.Formats.Unicode.TextDecoder.isEmpty_wtf8Dec_hom_wtf16Dec

/-! ## Punycode -/

theorem punycodeDec_encode (cps : List CodePoint) :
    punycodeDec.dec (Punycode.encode cps) = some cps :=
  Punycode.decode?_encode cps

theorem punycodeTextDec_encodeChars (cs : List Char) :
    punycodeTextDec.dec (Punycode.encodeChars cs) = some (String.ofList cs) :=
  Silmaril.Proofs.Formats.Unicode.TextDecoder.punycodeTextDec_encodeChars cs

end Silmaril.Formats.Unicode.Decoders

end
