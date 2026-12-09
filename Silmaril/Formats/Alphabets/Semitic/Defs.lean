module

public import Silmaril.Formats.Alphabets.Core.Defs
public import Mathlib.Data.Fintype.Basic

/-!
# Arabic and Hebrew abjads

An abjad writes consonants. Vowels are optional marks. Each script has two kinds of
alphabet here:

* an inductive type of the **abjad letters only** (`Arabic.Letter`, 28 letters;
  `Hebrew.Letter`, 22 letters), with their numeric (abjad/gematria) values;
* ordered code-point inventories: the letters in a named order, and a wider set from the
  Unicode block.

| alphabet | content | source |
|----------|---------|--------|
| `Arabic.hijai` | 28 letters, hijāʾī order | Arabic block; the CLDR 49 `ar` index |
| `Arabic.abjadi` | the same letters, Mashriqi abjadī order | the *abjad hawwaz* sequence |
| `Arabic.basicLetters` | U+0621–U+063A, U+0641–U+064A (36) | Unicode 17.0 Arabic block |
| `Hebrew.letters` | 22 letters, base forms | Hebrew block; the CLDR 49 `he` index |
| `Hebrew.withFinals` | U+05D0–U+05EA (22 letters, 5 finals) | Unicode 17.0 Hebrew block |

What `basicLetters` adds to the abjad: hamza `ء` and its seats `آ أ ؤ إ ئ`, `ة` (tāʾ
marbūṭa) and `ى` (alif maqṣūra). These are orthographic variants, not letters of the
28-letter abjad. The vowel marks (ḥarakāt U+064B–U+0652) and Hebrew niqqud are
combining marks outside all these inventories. CLDR lists them separately.

Ambiguities. Abjad numerals have two traditions. The Maghrebi order and values differ
from the Mashriqi ones used here. The Maghrebi variant is **not encoded**: no
authoritative source was pinned for it. Hebrew final forms take the base letter's value
in standard gematria. Some systems give them 500–900, and that variant is not encoded.
Arabic letters change shape by position (initial, medial, final, isolated). Those
shapes are presentation forms (U+FB50–U+FEFF) and are not separate letters here. Persian
and Urdu add letters such as `پ چ ژ گ`, which CLDR lists as Arabic auxiliary
characters.
-/

@[expose] public section

namespace Silmaril.Formats.Alphabets

namespace Arabic

/-- The 28 letters of the Arabic abjad, in hijāʾī order. -/
inductive Letter where
  | alif | ba | ta | tha | jim | hha | kha | dal | dhal | ra | zay | sin | shin | sad | dad | tta
  | zza | ain | ghain | fa | qaf | kaf | lam | mim | nun | ha | waw | ya
  deriving DecidableEq, Repr, Inhabited

namespace Letter

/-- All letters in hijāʾī order. -/
def all : List Letter := [
  alif, ba, ta, tha, jim, hha, kha, dal, dhal, ra, zay, sin, shin, sad, dad, tta, zza, ain, ghain,
  fa, qaf, kaf, lam, mim, nun, ha, waw, ya]

instance : Fintype Letter := Fintype.ofList all (by intro l; cases l <;> simp [all])

/-- The isolated letter as a Unicode scalar value. -/
def char : Letter → Char
  | alif => 'ا' -- U+0627 ARABIC LETTER ALEF
  | ba => 'ب' -- U+0628 ARABIC LETTER BEH
  | ta => 'ت' -- U+062A ARABIC LETTER TEH
  | tha => 'ث' -- U+062B ARABIC LETTER THEH
  | jim => 'ج' -- U+062C ARABIC LETTER JEEM
  | hha => 'ح' -- U+062D ARABIC LETTER HAH
  | kha => 'خ' -- U+062E ARABIC LETTER KHAH
  | dal => 'د' -- U+062F ARABIC LETTER DAL
  | dhal => 'ذ' -- U+0630 ARABIC LETTER THAL
  | ra => 'ر' -- U+0631 ARABIC LETTER REH
  | zay => 'ز' -- U+0632 ARABIC LETTER ZAIN
  | sin => 'س' -- U+0633 ARABIC LETTER SEEN
  | shin => 'ش' -- U+0634 ARABIC LETTER SHEEN
  | sad => 'ص' -- U+0635 ARABIC LETTER SAD
  | dad => 'ض' -- U+0636 ARABIC LETTER DAD
  | tta => 'ط' -- U+0637 ARABIC LETTER TAH
  | zza => 'ظ' -- U+0638 ARABIC LETTER ZAH
  | ain => 'ع' -- U+0639 ARABIC LETTER AIN
  | ghain => 'غ' -- U+063A ARABIC LETTER GHAIN
  | fa => 'ف' -- U+0641 ARABIC LETTER FEH
  | qaf => 'ق' -- U+0642 ARABIC LETTER QAF
  | kaf => 'ك' -- U+0643 ARABIC LETTER KAF
  | lam => 'ل' -- U+0644 ARABIC LETTER LAM
  | mim => 'م' -- U+0645 ARABIC LETTER MEEM
  | nun => 'ن' -- U+0646 ARABIC LETTER NOON
  | ha => 'ه' -- U+0647 ARABIC LETTER HEH
  | waw => 'و' -- U+0648 ARABIC LETTER WAW
  | ya => 'ي' -- U+064A ARABIC LETTER YEH

/-- The Mashriqi abjadī order (*abjad hawwaz ḥuṭṭī kalaman saʿfaṣ qarashat thakhadh
ḍaẓagh*). -/
def abjadOrder : List Letter := [
  .alif, .ba, .jim, .dal, .ha, .waw, .zay, .hha, .tta, .ya, .kaf, .lam, .mim, .nun, .sin, .ain,
  .fa, .sad, .qaf, .ra, .shin, .ta, .tha, .kha, .dhal, .dad, .zza, .ghain]

/-- The Mashriqi abjad numeral value. -/
def value : Letter → Nat
  | alif => 1
  | ba => 2
  | jim => 3
  | dal => 4
  | ha => 5
  | waw => 6
  | zay => 7
  | hha => 8
  | tta => 9
  | ya => 10
  | kaf => 20
  | lam => 30
  | mim => 40
  | nun => 50
  | sin => 60
  | ain => 70
  | fa => 80
  | sad => 90
  | qaf => 100
  | ra => 200
  | shin => 300
  | ta => 400
  | tha => 500
  | kha => 600
  | dhal => 700
  | dad => 800
  | zza => 900
  | ghain => 1000

end Letter

/-- The 28 letters in hijāʾī order. -/
def hijai : Ordered := Ordered.ofList (Letter.all.map Letter.char)

/-- The 28 letters in Mashriqi abjadī order. -/
def abjadi : Ordered := Ordered.ofList (Letter.abjadOrder.map Letter.char)

/-- The basic Arabic letters of the Unicode block: U+0621–U+063A and U+0641–U+064A. -/
def basicLetters : Ordered := (Ordered.codeRange 0x0621 26).append (Ordered.codeRange 0x0641 10)

end Arabic

namespace Hebrew

/-- The 22 letters of the Hebrew alphabet, in order. -/
inductive Letter where
  | alef | bet | gimel | dalet | he | vav | zayin | het | tet | yod | kaf | lamed | mem | nun
  | samekh | ayin | pe | tsadi | qof | resh | shin | tav
  deriving DecidableEq, Repr, Inhabited

namespace Letter

/-- All letters in order. -/
def all : List Letter := [
  alef, bet, gimel, dalet, he, vav, zayin, het, tet, yod, kaf, lamed, mem, nun, samekh, ayin, pe,
  tsadi, qof, resh, shin, tav]

instance : Fintype Letter := Fintype.ofList all (by intro l; cases l <;> simp [all])

/-- The base (non-final) form. -/
def char : Letter → Char
  | alef => 'א' -- U+05D0 HEBREW LETTER ALEF
  | bet => 'ב' -- U+05D1 HEBREW LETTER BET
  | gimel => 'ג' -- U+05D2 HEBREW LETTER GIMEL
  | dalet => 'ד' -- U+05D3 HEBREW LETTER DALET
  | he => 'ה' -- U+05D4 HEBREW LETTER HE
  | vav => 'ו' -- U+05D5 HEBREW LETTER VAV
  | zayin => 'ז' -- U+05D6 HEBREW LETTER ZAYIN
  | het => 'ח' -- U+05D7 HEBREW LETTER HET
  | tet => 'ט' -- U+05D8 HEBREW LETTER TET
  | yod => 'י' -- U+05D9 HEBREW LETTER YOD
  | kaf => 'כ' -- U+05DB HEBREW LETTER KAF
  | lamed => 'ל' -- U+05DC HEBREW LETTER LAMED
  | mem => 'מ' -- U+05DE HEBREW LETTER MEM
  | nun => 'נ' -- U+05E0 HEBREW LETTER NUN
  | samekh => 'ס' -- U+05E1 HEBREW LETTER SAMEKH
  | ayin => 'ע' -- U+05E2 HEBREW LETTER AYIN
  | pe => 'פ' -- U+05E4 HEBREW LETTER PE
  | tsadi => 'צ' -- U+05E6 HEBREW LETTER TSADI
  | qof => 'ק' -- U+05E7 HEBREW LETTER QOF
  | resh => 'ר' -- U+05E8 HEBREW LETTER RESH
  | shin => 'ש' -- U+05E9 HEBREW LETTER SHIN
  | tav => 'ת' -- U+05EA HEBREW LETTER TAV

/-- The final form (*sofit*), for the five letters that have one. -/
def final? : Letter → Option Char
  | kaf => some 'ך' -- U+05DA HEBREW LETTER FINAL KAF
  | mem => some 'ם' -- U+05DD HEBREW LETTER FINAL MEM
  | nun => some 'ן' -- U+05DF HEBREW LETTER FINAL NUN
  | pe => some 'ף' -- U+05E3 HEBREW LETTER FINAL PE
  | tsadi => some 'ץ' -- U+05E5 HEBREW LETTER FINAL TSADI
  | _ => none

/-- The standard gematria value. -/
def value : Letter → Nat
  | alef => 1
  | bet => 2
  | gimel => 3
  | dalet => 4
  | he => 5
  | vav => 6
  | zayin => 7
  | het => 8
  | tet => 9
  | yod => 10
  | kaf => 20
  | lamed => 30
  | mem => 40
  | nun => 50
  | samekh => 60
  | ayin => 70
  | pe => 80
  | tsadi => 90
  | qof => 100
  | resh => 200
  | shin => 300
  | tav => 400

end Letter

/-- The 22 base letters in order. -/
def letters : Ordered := Ordered.ofList (Letter.all.map Letter.char)

/-- U+05D0–U+05EA: the 22 letters and 5 final forms in code-point order. -/
def withFinals : Ordered := Ordered.codeRange 0x05D0 27

/-- The five final forms. -/
def finals : Ordered := Ordered.ofList (Letter.all.filterMap Letter.final?)

end Hebrew

end Silmaril.Formats.Alphabets
