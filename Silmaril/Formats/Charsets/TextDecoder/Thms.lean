module

public import Silmaril.Formats.Charsets.TextDecoder.Defs
public import Silmaril.Formats.Charsets.Iso8859.Thms
public import Silmaril.Formats.Charsets.Windows1252.Thms
public import Silmaril.Formats.Charsets.Ebcdic.Thms
public import Silmaril.Formats.TextDecoder.Bytes.Thms
public import Silmaril.Formats.TextDecoder.Coverage.Defs
public import Silmaril.Formats.TextDecoder.Instances.Thms
import Silmaril.Proofs.Formats.Charsets.TextDecoder.Basic

/-!
# Legacy charsets in the decoder foundation

* ISO/IEC 8859-1 *is* the foundation's `latin1Dec` (`iso8859_1_eq_latin1Dec`).
* In the extension order `ByteTextOrder`, every ISO/IEC 8859 part, both windows-1252 profiles and
  the Windows-31J and WHATWG Shift_JIS decoders extend `asciiDec` (`asciiDec_le_iso8859`, …).
  The JIS X 0208 profile does not (`5C` is `¥`), and neither does any EBCDIC page (`41` is a
  no-break space in IBM037).
* Injective tables decode uniquely (`InjOnDom`): all ISO/IEC 8859 parts, windows-1252 and all
  EBCDIC pages. Total tables are maximal in `ByteTextOrder` (`isMax_ebcdic`,
  `isMax_windows1252_whatwg`).
* Coverage: every EBCDIC page covers NUL, and every core page covers `U+0000..U+00FF`
  (`CoversCodeRange … 0 255`).
* Byte renaming is a strict renaming in `PCharDecoder`: `SingleByte.latin1RenamingIso` is an
  isomorphism between any two permutations of ISO/IEC 8859-1, also in the fixed category on `UInt8`
  (`SingleByte.latin1RenamingFixedIso`). `Ebcdic.latin1Iso p` relates a core page to
  ISO/IEC 8859-1 by `Ebcdic.latin1Perm`; `Ebcdic.latin1CharIso p` relates it to the foundation's
  `latin1CharDec` (as a partial decoder). `Ebcdic.coreIso p q` relates two core pages, and
  `Ebcdic.toLatin1Lax p` is the same renaming into `latin1Lax`.
* Code points: `toNatChar X : X ⟶ natCharDec` is a strict renaming of *any* partial character
  decoder into `natCharDec` through the exact guard `charCode`, hence also a lax
  (success-preserving) one, `toNatCharLax`. `UtfEbcdic.toNatChar` and `ShiftJis.toNatChar p`
  are its instances on one-codeword inputs.

Proofs: `Silmaril.Proofs.Formats.Charsets.TextDecoder.Basic`.
-/

@[expose] public section

namespace Silmaril.Formats.Charsets

open Silmaril.Formats.TextDecoder CategoryTheory

theorem iso8859_1_eq_latin1Dec : (Iso8859.table .p1).toByteTextDecoder = latin1Dec :=
  Proofs.Formats.Charsets.TextDecoder.eq_latin1Dec (by decide +kernel)

theorem asciiDec_le_iso8859 :
    ∀ p ∈ Iso8859.Part.all, PDec.of asciiDec ≤ PDec.of (Iso8859.table p).toByteTextDecoder :=
  fun p hp => Proofs.Formats.Charsets.TextDecoder.extends_asciiDec ((by decide +kernel :
    ∀ p ∈ Iso8859.Part.all, ((Iso8859.table p).codes.toList.take 128 = List.range 128)) p hp)

theorem asciiDec_le_windows1252_microsoft :
    PDec.of asciiDec ≤ PDec.of Windows1252.microsoft.toByteTextDecoder :=
  Proofs.Formats.Charsets.TextDecoder.extends_asciiDec (by decide +kernel)

theorem asciiDec_le_windows1252_whatwg :
    PDec.of asciiDec ≤ PDec.of Windows1252.whatwg.toByteTextDecoder :=
  Proofs.Formats.Charsets.TextDecoder.extends_asciiDec (by decide +kernel)

theorem asciiDec_le_shiftJis {p : ShiftJis.Profile} (hp : p ≠ .jisX0208) :
    PDec.of asciiDec ≤ PDec.of (ShiftJis.decoder p).toByteTextDecoder :=
  Proofs.Formats.Charsets.TextDecoder.shiftJis_extends_asciiDec hp

theorem not_asciiDec_le_shiftJis_jisX0208 :
    ¬ PDec.of asciiDec ≤ PDec.of (ShiftJis.decoder .jisX0208).toByteTextDecoder := by
  intro h
  have := (h [0x5C] "\\" (by decide)).symm.trans
    Proofs.Formats.Charsets.TextDecoder.shiftJis_jisX0208_yen
  exact absurd this (by decide)

theorem not_asciiDec_le_ibm037 :
    ¬ PDec.of asciiDec ≤ PDec.of (Ebcdic.table .ibm037).toByteTextDecoder := by
  intro h
  have := h [0x41] "A" (by decide)
  exact absurd this (by decide +kernel)

theorem injOnDom_iso8859 : ∀ p ∈ Iso8859.Part.all, InjOnDom (Iso8859.table p).toByteTextDecoder :=
  fun p hp => Proofs.Formats.Charsets.TextDecoder.injOnDom (Iso8859.isInjective_table p hp)

theorem injOnDom_windows1252_microsoft : InjOnDom Windows1252.microsoft.toByteTextDecoder :=
  Proofs.Formats.Charsets.TextDecoder.injOnDom Windows1252.isInjective_microsoft

theorem injOnDom_windows1252_whatwg : InjOnDom Windows1252.whatwg.toByteTextDecoder :=
  Proofs.Formats.Charsets.TextDecoder.injOnDom Windows1252.isInjective_whatwg

theorem injOnDom_ebcdic : ∀ cp ∈ Ebcdic.CodePage.all, InjOnDom (Ebcdic.table cp).toByteTextDecoder :=
  fun cp hcp => Proofs.Formats.Charsets.TextDecoder.injOnDom (Ebcdic.isInjective_table cp hcp)

theorem isMax_ebcdic :
    ∀ cp ∈ Ebcdic.CodePage.all, IsMax (PDec.of (Ebcdic.table cp).toByteTextDecoder) :=
  fun cp hcp => isMax_of_isTotal (Proofs.Formats.Charsets.TextDecoder.isTotal (Ebcdic.isTotal_table cp hcp))

theorem isMax_windows1252_whatwg : IsMax (PDec.of Windows1252.whatwg.toByteTextDecoder) :=
  isMax_of_isTotal (Proofs.Formats.Charsets.TextDecoder.isTotal Windows1252.isTotal_whatwg)

theorem coversNul_ebcdic : ∀ cp ∈ Ebcdic.CodePage.all, CoversNul (Ebcdic.table cp).decodeByte :=
  fun cp hcp => ⟨0, (Ebcdic.controls cp hcp).1⟩

theorem coversCodeRange_ebcdic_core :
    ∀ p ∈ Ebcdic.CorePage.all, CoversCodeRange (Ebcdic.table p.toCodePage).decodeByte 0 255 :=
  fun p hp => Proofs.Formats.Charsets.TextDecoder.coversCodeRange_latin1 (Ebcdic.isLatin1Permutation_core p hp)

theorem SingleByte.decodeByte_latin1Renaming {s d : SingleByte} (hs : s.isLatin1Permutation = true)
    (hd : d.isLatin1Permutation = true) (b : UInt8) :
    d.decodeByte (SingleByte.latin1Renaming s d hs hd b) = s.decodeByte b :=
  Proofs.Formats.Charsets.TextDecoder.decodeByte_latin1Renaming hs hd b

/-- Byte renaming between two permutations of ISO/IEC 8859-1 as an isomorphism of partial
character decoders: a strict renaming each way. -/
def SingleByte.latin1RenamingIso (s d : SingleByte) (hs : s.isLatin1Permutation = true)
    (hd : d.isLatin1Permutation = true) : s.toPCharDecoder ≅ d.toPCharDecoder where
  hom := ⟨SingleByte.latin1Renaming s d hs hd, SingleByte.decodeByte_latin1Renaming hs hd⟩
  inv := ⟨SingleByte.latin1Renaming d s hd hs, SingleByte.decodeByte_latin1Renaming hd hs⟩
  hom_inv_id := Decoder.hom_ext (funext (SingleByte.latin1Renaming s d hs hd).left_inv)
  inv_hom_id := Decoder.hom_ext (funext (SingleByte.latin1Renaming s d hs hd).right_inv)

/-- A core EBCDIC page and ISO/IEC 8859-1 are isomorphic partial character decoders; the
renaming is the byte permutation `Ebcdic.latin1Perm`. -/
def Ebcdic.latin1Iso (p : Ebcdic.CorePage) (hp : p ∈ Ebcdic.CorePage.all) :
    (Ebcdic.table p.toCodePage).toPCharDecoder ≅ (Iso8859.table .p1).toPCharDecoder :=
  SingleByte.latin1RenamingIso _ _ (Ebcdic.isLatin1Permutation_core p hp)
    Iso8859.isLatin1Permutation_p1

theorem iso8859_1_toPCharDecoder :
    (Iso8859.table .p1).toPCharDecoder = totalToPartial.obj latin1CharDec :=
  Proofs.Formats.Charsets.TextDecoder.toPCharDecoder_eq_latin1 (by decide +kernel)

/-- `SingleByte.latin1RenamingIso` in the fixed-alphabet category on `UInt8`. -/
def SingleByte.latin1RenamingFixedIso (s d : SingleByte) (hs : s.isLatin1Permutation = true)
    (hd : d.isLatin1Permutation = true) : s.toFixed ≅ d.toFixed :=
  InducedCategory.isoMk (SingleByte.latin1RenamingIso s d hs hd)

/-- A core EBCDIC page is isomorphic to the foundation's Latin-1 decoder, as partial decoders. -/
def Ebcdic.latin1CharIso (p : Ebcdic.CorePage) (hp : p ∈ Ebcdic.CorePage.all) :
    (Ebcdic.table p.toCodePage).toPCharDecoder ≅ totalToPartial.obj latin1CharDec :=
  Ebcdic.latin1Iso p hp ≪≫ eqToIso iso8859_1_toPCharDecoder

/-- Two core EBCDIC pages are isomorphic, through ISO/IEC 8859-1. -/
def Ebcdic.coreIso (p q : Ebcdic.CorePage) (hp : p ∈ Ebcdic.CorePage.all)
    (hq : q ∈ Ebcdic.CorePage.all) :
    (Ebcdic.table p.toCodePage).toPCharDecoder ≅ (Ebcdic.table q.toCodePage).toPCharDecoder :=
  Ebcdic.latin1Iso p hp ≪≫ (Ebcdic.latin1Iso q hq).symm

/-- The renaming of a core EBCDIC page into Latin-1, as a lax renaming into `latin1Lax`. -/
def Ebcdic.toLatin1Lax (p : Ebcdic.CorePage) (hp : p ∈ Ebcdic.CorePage.all) :
    (LaxDecoder.strictToLax Char).obj (Ebcdic.table p.toCodePage).toPCharDecoder ⟶ latin1Lax :=
  (LaxDecoder.strictToLax Char).map (Ebcdic.latin1CharIso p hp).hom

theorem natChar_charCode (o : Option Char) : natChar (charCode o) = o := by
  cases o with
  | some c => exact natChar_toNat c
  | none => decide

/-- Every partial character decoder renames strictly into code points: a decoded symbol goes to
its character's code point, a rejected one to `0x110000`. -/
def toNatChar (X : PCharDecoder) : X ⟶ natCharDec :=
  ⟨fun a => charCode (X.dec a), fun a => natChar_charCode (X.dec a)⟩

/-- `toNatChar` as a lax renaming: successes are preserved. -/
def toNatCharLax (X : PCharDecoder) :
    (LaxDecoder.strictToLax Char).obj X ⟶ (LaxDecoder.strictToLax Char).obj natCharDec :=
  (LaxDecoder.strictToLax Char).map (toNatChar X)

/-- One UTF-EBCDIC codeword renamed to its code point. -/
def UtfEbcdic.toNatChar : UtfEbcdic.decoder.toPCharDecoder ⟶ natCharDec :=
  Charsets.toNatChar _

/-- One Shift_JIS codeword of a profile renamed to its code point. -/
def ShiftJis.toNatChar (p : ShiftJis.Profile) :
    (ShiftJis.decoder p).toPCharDecoder ⟶ natCharDec :=
  Charsets.toNatChar _

end Silmaril.Formats.Charsets

end
