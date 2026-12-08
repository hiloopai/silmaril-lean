module

public import Silmaril.Formats.Alphabets.Core.Defs

/-!
# Phonetic alphabets: IPA, extIPA and VoQS

Three named inventories, with exact Unicode encodings. Each data line carries the code
points and Unicode character names. `scripts/alphabets/ucd_names.py` checks those
comments against UCD 17.0.0 `UnicodeData.txt`.

## IPA (the chart revised to 2015)

Source: International Phonetic Association, *The International Phonetic Alphabet*
chart, revised to 2015, available under CC BY-SA 3.0. The local copy is
`IPA_Kiel.pdf` from the Association's chart page, SHA-256
`c8203013c676b243959072234526d60b874851d0509a00fd7528f4e56c706787`.

* `pulmonic`: the 59 pulmonic consonants as (place, manner, voicing, symbol) entries.
  `t d n r ɾ ɹ l ɬ ɮ` occupy the merged dental/alveolar/postalveolar columns of the
  chart. They are recorded as `alveolar`.
* `vowels`: the 28 vowels as (height, backness, rounding, symbol). Rounding is `none`
  for `ə` and `ɐ`, which stand alone on the chart.
* `nonPulmonic` (clicks, implosives, the ejective mark), `otherSymbols`, `ties`,
  `diacritics`, `suprasegmentals`, `toneDiacritics` and `toneLetters`.

Ambiguities that the encodings settle:
* The voiced velar plosive is `ɡ` (U+0261 SCRIPT G). ASCII `g` is not on the chart.
* Length is `ː` (U+02D0), not the colon `:`. The ejective mark is `ʼ` (U+02BC), not the
  apostrophe.
* Unicode names some clicks after an older analysis: `ǃ` is LATIN LETTER RETROFLEX
  CLICK (IPA postalveolar) and `ǂ` is LATIN LETTER ALVEOLAR CLICK (IPA
  palatoalveolar).
* Downstep and upstep are the modifier arrows `ꜜ ꜛ` (U+A71C, U+A71B). The plain arrow
  `↓` is extIPA's and VoQS's ingressive-airflow mark.
* Affricates and double articulations are sequences with a tie bar, such as `t͡s`.
  They are not single symbols.

## extIPA (the ICPLA 2025 chart, complete for its closed inventories)

Source: International Clinical Phonetics and Linguistics Association, *ExtIPA Symbols
for Disordered Speech*, ICPLA 2025, CC BY-SA, `extIPAChart2025KM4.pdf` from
<https://www.icpla.org.uk/resources>, SHA-256
`6ee2e6433d2520e4c546a8af3b0d81fd25fd27385e4d5ab08aee23e11f84688f`. The chart's text
layer is Unicode, and every item below was matched against it mechanically. The chart
layout is not reproduced: items are listed in reading order with their meaning.

* `extIpaLetters` (16): the single-code-point letters the chart adds to the IPA.
* `extIpaDiacritics` (29): the diacritics and modifier marks the chart adds to the IPA.
  This includes the consonant-table marks, the diacritics and voicing sections, the
  release modifiers and the indeterminacy circle `U+20DD`.
* `extIpaConsonants` (66): every cell of the consonant table.
* `extIpaExamples` (30): the worked examples of the diacritics and voicing sections.
* `extIpaOtherSounds` (18): the "other sounds" section.
* `extIpaNotation` (24): pauses, partially indeterminate classes such as `C⃝` and `σ⃝`,
  and the span delimiters `( ) ⸨ ⸩ 🤇 ⨵ { }`.
* `extIpaSpeechLabels` (8): the loudness and tempo labels the chart names.

Sequences are stored in NFC. The text layer writes some marks in non-canonical order,
for example `r` `U+0346 U+032A` beside `t` `U+032A U+0346`, and `t` `U+0361 U+033C`
in `t̼͡θ̼`. These are canonically equivalent to the stored forms. Text-layer artifacts
that are not chart content were dropped: a `!` after `𝼆̬` and `𝼄̬`, `U+001F 0` after
the nasal fricatives, `x` inside `d̼͡ð̼`, and `U+F12F` (private use) in the cartouche
example. The alveolar click with sublaminal release is ASCII `!¡` in the text layer
and is stored with the IPA click `ǃ` (U+01C3).

Out of scope, because it is open-ended or not a fixed string:
* timed pauses such as `(1.3 sec)`, where the number varies;
* labels beyond the eight named ones (the chart: "*etc.* may also be used");
* partially indeterminate classes beyond the thirteen shown ("*etc.*"), and the
  contents of `⸨…⸩` and `🤇…⨵` spans, which are free text or transcriptions;
* the dotted circle `◌` (U+25CC), which only marks where a diacritic attaches.

Changes from the 2015 chart (`extIPA_2016.pdf`, SHA-256
`6efdcc9230cf9ec7f367f8e39c4626beaab460b81379ab35b85bdf29f3ce1a64`):
* Fricative nasal escape moved from `U+034B` to `U+033E`.
* Velopharyngeal friction moved from `U+034C` to the modifier letter `𐞐` (U+10790).
* Denasal became "partially denasal" (`U+034A` in both versions).
* Post-creak, the partial (de)voicing parentheses, long aspiration and the release
  modifiers are new.

`extIpa2015Diacritics` records the 2015 single-code-point marks. The 2015 text layer
spells `U+0346 U+0347 U+034A U+034C U+034D U+0362 ˬ ˭ ↓ \` directly. It draws the other
marks with private-use glyphs, so `U+0348 U+0349 U+034B U+034E` follow the "IPA:"
annotations of UCD 17.0.0 `NamesList.txt` (SHA-256
`0dcedcb47ab03d71bdd6864dd6224508c5722c9556786b1c65c8d7296cad3af4`). `U+0354` and
`U+0355` (offset) follow the 2025 text layer.

## VoQS (the 2016 chart, complete as transcribed)

The authoritative source is Ball, Esling & Dickson, *Revisions to the VoQS system for
the transcription of voice quality*, JIPA 48(2), 2018, doi:10.1017/S0025100317000159.
The article is paywalled and was **not consulted**. `voqs` transcribes the 56 symbols of
the chart table in the English Wikipedia article *Voice Quality Symbols*, revision
1385721072 (wikitext SHA-256
`c6900a2a288e803b1cfd16bbfd5f67d11ea8eb5db56ea8b2a57f0ea12ce2df3b`). Each entry was
cross-checked visually against the Wikimedia Commons copy of the chart,
*VOQS chart (2016).pdf* (SHA-1 `bf787b8cd514cabc83e968e459c8d31b690284e2`). The items
are graphemic: a capital letter (V, F, W, C, L, J) with diacritics, `!` or `‼`. They
are kept in the transcription's code points and are not normalized. The transcription
uses `ˁ` (U+02C1) for pharyngealized voice but `ˤ` (U+02E4) in laryngo-pharyngealized
voice. `Thms` records this inconsistency rather than correcting it.

ICPLA hosts the chart itself as `VOQSchart_2016_X199.pdf` on
<https://www.icpla.org.uk/resources>. It is maintained by ICPLA, and Ball, Esling &
Dickson hold the copyright. Its SHA-256 is
`0fe0a33343910058f3aa9165f0353b77302ebcff8f9bf3541cca02d271370979`. Most of its text
layer is private-use codes of the legacy IPAPhon font, so it cannot replace the
transcription mechanically. The characters it sets in a Unicode font agree with
`voqs`: the marks of `V̰̣`, `V̰̣!` and `F̰̣` (U+0330 then U+0323), of `V͉`, `V͈` and `V̻`,
of `J̞` and `J̝`, and the symbols `ꟿ` and `ↀ`. Two
superscripts are drawn with raised base letters there: `Ꜳ` (U+A732) for aryepiglottic
and `Ħ` (U+0126) for faucalized. `voqs` keeps the modifier letters `𐞀` (U+10780) and
`ꟸ` (U+A7F8), which Unicode encodes for superscript use.
-/

@[expose] public section

namespace Silmaril.Formats.Alphabets.Phonetic

/-! ## IPA consonants -/

/-- The columns of the pulmonic consonant table. -/
inductive Place where
  | bilabial | labiodental | dental | alveolar | postalveolar | retroflex | palatal | velar
  | uvular | pharyngeal | glottal
  deriving DecidableEq, Repr

/-- The rows of the pulmonic consonant table. -/
inductive Manner where
  | plosive | nasal | trill | tapFlap | fricative | lateralFricative | approximant
  | lateralApproximant
  deriving DecidableEq, Repr

/-- One cell entry of the pulmonic table. -/
structure Pulmonic where
  place : Place
  manner : Manner
  voiced : Bool
  symbol : Char
  deriving DecidableEq, Repr

/-- The pulmonic consonants of the IPA chart, row by row. -/
def pulmonic : List Pulmonic := [
  ⟨.bilabial, .plosive, false, 'p'⟩, -- U+0070 LATIN SMALL LETTER P
  ⟨.bilabial, .plosive, true, 'b'⟩, -- U+0062 LATIN SMALL LETTER B
  ⟨.alveolar, .plosive, false, 't'⟩, -- U+0074 LATIN SMALL LETTER T
  ⟨.alveolar, .plosive, true, 'd'⟩, -- U+0064 LATIN SMALL LETTER D
  ⟨.retroflex, .plosive, false, 'ʈ'⟩, -- U+0288 LATIN SMALL LETTER T WITH RETROFLEX HOOK
  ⟨.retroflex, .plosive, true, 'ɖ'⟩, -- U+0256 LATIN SMALL LETTER D WITH TAIL
  ⟨.palatal, .plosive, false, 'c'⟩, -- U+0063 LATIN SMALL LETTER C
  ⟨.palatal, .plosive, true, 'ɟ'⟩, -- U+025F LATIN SMALL LETTER DOTLESS J WITH STROKE
  ⟨.velar, .plosive, false, 'k'⟩, -- U+006B LATIN SMALL LETTER K
  ⟨.velar, .plosive, true, 'ɡ'⟩, -- U+0261 LATIN SMALL LETTER SCRIPT G
  ⟨.uvular, .plosive, false, 'q'⟩, -- U+0071 LATIN SMALL LETTER Q
  ⟨.uvular, .plosive, true, 'ɢ'⟩, -- U+0262 LATIN LETTER SMALL CAPITAL G
  ⟨.glottal, .plosive, false, 'ʔ'⟩, -- U+0294 LATIN LETTER GLOTTAL STOP
  ⟨.bilabial, .nasal, true, 'm'⟩, -- U+006D LATIN SMALL LETTER M
  ⟨.labiodental, .nasal, true, 'ɱ'⟩, -- U+0271 LATIN SMALL LETTER M WITH HOOK
  ⟨.alveolar, .nasal, true, 'n'⟩, -- U+006E LATIN SMALL LETTER N
  ⟨.retroflex, .nasal, true, 'ɳ'⟩, -- U+0273 LATIN SMALL LETTER N WITH RETROFLEX HOOK
  ⟨.palatal, .nasal, true, 'ɲ'⟩, -- U+0272 LATIN SMALL LETTER N WITH LEFT HOOK
  ⟨.velar, .nasal, true, 'ŋ'⟩, -- U+014B LATIN SMALL LETTER ENG
  ⟨.uvular, .nasal, true, 'ɴ'⟩, -- U+0274 LATIN LETTER SMALL CAPITAL N
  ⟨.bilabial, .trill, true, 'ʙ'⟩, -- U+0299 LATIN LETTER SMALL CAPITAL B
  ⟨.alveolar, .trill, true, 'r'⟩, -- U+0072 LATIN SMALL LETTER R
  ⟨.uvular, .trill, true, 'ʀ'⟩, -- U+0280 LATIN LETTER SMALL CAPITAL R
  ⟨.labiodental, .tapFlap, true, 'ⱱ'⟩, -- U+2C71 LATIN SMALL LETTER V WITH RIGHT HOOK
  ⟨.alveolar, .tapFlap, true, 'ɾ'⟩, -- U+027E LATIN SMALL LETTER R WITH FISHHOOK
  ⟨.retroflex, .tapFlap, true, 'ɽ'⟩, -- U+027D LATIN SMALL LETTER R WITH TAIL
  ⟨.bilabial, .fricative, false, 'ɸ'⟩, -- U+0278 LATIN SMALL LETTER PHI
  ⟨.bilabial, .fricative, true, 'β'⟩, -- U+03B2 GREEK SMALL LETTER BETA
  ⟨.labiodental, .fricative, false, 'f'⟩, -- U+0066 LATIN SMALL LETTER F
  ⟨.labiodental, .fricative, true, 'v'⟩, -- U+0076 LATIN SMALL LETTER V
  ⟨.dental, .fricative, false, 'θ'⟩, -- U+03B8 GREEK SMALL LETTER THETA
  ⟨.dental, .fricative, true, 'ð'⟩, -- U+00F0 LATIN SMALL LETTER ETH
  ⟨.alveolar, .fricative, false, 's'⟩, -- U+0073 LATIN SMALL LETTER S
  ⟨.alveolar, .fricative, true, 'z'⟩, -- U+007A LATIN SMALL LETTER Z
  ⟨.postalveolar, .fricative, false, 'ʃ'⟩, -- U+0283 LATIN SMALL LETTER ESH
  ⟨.postalveolar, .fricative, true, 'ʒ'⟩, -- U+0292 LATIN SMALL LETTER EZH
  ⟨.retroflex, .fricative, false, 'ʂ'⟩, -- U+0282 LATIN SMALL LETTER S WITH HOOK
  ⟨.retroflex, .fricative, true, 'ʐ'⟩, -- U+0290 LATIN SMALL LETTER Z WITH RETROFLEX HOOK
  ⟨.palatal, .fricative, false, 'ç'⟩, -- U+00E7 LATIN SMALL LETTER C WITH CEDILLA
  ⟨.palatal, .fricative, true, 'ʝ'⟩, -- U+029D LATIN SMALL LETTER J WITH CROSSED-TAIL
  ⟨.velar, .fricative, false, 'x'⟩, -- U+0078 LATIN SMALL LETTER X
  ⟨.velar, .fricative, true, 'ɣ'⟩, -- U+0263 LATIN SMALL LETTER GAMMA
  ⟨.uvular, .fricative, false, 'χ'⟩, -- U+03C7 GREEK SMALL LETTER CHI
  ⟨.uvular, .fricative, true, 'ʁ'⟩, -- U+0281 LATIN LETTER SMALL CAPITAL INVERTED R
  ⟨.pharyngeal, .fricative, false, 'ħ'⟩, -- U+0127 LATIN SMALL LETTER H WITH STROKE
  ⟨.pharyngeal, .fricative, true, 'ʕ'⟩, -- U+0295 LATIN LETTER PHARYNGEAL VOICED FRICATIVE
  ⟨.glottal, .fricative, false, 'h'⟩, -- U+0068 LATIN SMALL LETTER H
  ⟨.glottal, .fricative, true, 'ɦ'⟩, -- U+0266 LATIN SMALL LETTER H WITH HOOK
  ⟨.alveolar, .lateralFricative, false, 'ɬ'⟩, -- U+026C LATIN SMALL LETTER L WITH BELT
  ⟨.alveolar, .lateralFricative, true, 'ɮ'⟩, -- U+026E LATIN SMALL LETTER LEZH
  ⟨.labiodental, .approximant, true, 'ʋ'⟩, -- U+028B LATIN SMALL LETTER V WITH HOOK
  ⟨.alveolar, .approximant, true, 'ɹ'⟩, -- U+0279 LATIN SMALL LETTER TURNED R
  ⟨.retroflex, .approximant, true, 'ɻ'⟩, -- U+027B LATIN SMALL LETTER TURNED R WITH HOOK
  ⟨.palatal, .approximant, true, 'j'⟩, -- U+006A LATIN SMALL LETTER J
  ⟨.velar, .approximant, true, 'ɰ'⟩, -- U+0270 LATIN SMALL LETTER TURNED M WITH LONG LEG
  ⟨.alveolar, .lateralApproximant, true, 'l'⟩, -- U+006C LATIN SMALL LETTER L
  ⟨.retroflex, .lateralApproximant, true, 'ɭ'⟩, -- U+026D LATIN SMALL LETTER L WITH RETROFLEX HOOK
  ⟨.palatal, .lateralApproximant, true, 'ʎ'⟩, -- U+028E LATIN SMALL LETTER TURNED Y
  ⟨.velar, .lateralApproximant, true, 'ʟ'⟩] -- U+029F LATIN LETTER SMALL CAPITAL L

/-! ## IPA vowels -/

inductive Height where
  | close | nearClose | closeMid | mid | openMid | nearOpen | open
  deriving DecidableEq, Repr

inductive Backness where
  | front | nearFront | central | nearBack | back
  deriving DecidableEq, Repr

/-- One vowel of the chart. `rounded = none` where the chart gives one symbol only. -/
structure Vowel where
  height : Height
  backness : Backness
  rounded : Option Bool
  symbol : Char
  deriving DecidableEq, Repr

/-- The 28 vowels of the IPA chart, from close to open. -/
def vowels : List Vowel := [
  ⟨.close, .front, some false, 'i'⟩, -- U+0069 LATIN SMALL LETTER I
  ⟨.close, .front, some true, 'y'⟩, -- U+0079 LATIN SMALL LETTER Y
  ⟨.close, .central, some false, 'ɨ'⟩, -- U+0268 LATIN SMALL LETTER I WITH STROKE
  ⟨.close, .central, some true, 'ʉ'⟩, -- U+0289 LATIN SMALL LETTER U BAR
  ⟨.close, .back, some false, 'ɯ'⟩, -- U+026F LATIN SMALL LETTER TURNED M
  ⟨.close, .back, some true, 'u'⟩, -- U+0075 LATIN SMALL LETTER U
  ⟨.nearClose, .nearFront, some false, 'ɪ'⟩, -- U+026A LATIN LETTER SMALL CAPITAL I
  ⟨.nearClose, .nearFront, some true, 'ʏ'⟩, -- U+028F LATIN LETTER SMALL CAPITAL Y
  ⟨.nearClose, .nearBack, some true, 'ʊ'⟩, -- U+028A LATIN SMALL LETTER UPSILON
  ⟨.closeMid, .front, some false, 'e'⟩, -- U+0065 LATIN SMALL LETTER E
  ⟨.closeMid, .front, some true, 'ø'⟩, -- U+00F8 LATIN SMALL LETTER O WITH STROKE
  ⟨.closeMid, .central, some false, 'ɘ'⟩, -- U+0258 LATIN SMALL LETTER REVERSED E
  ⟨.closeMid, .central, some true, 'ɵ'⟩, -- U+0275 LATIN SMALL LETTER BARRED O
  ⟨.closeMid, .back, some false, 'ɤ'⟩, -- U+0264 LATIN SMALL LETTER RAMS HORN
  ⟨.closeMid, .back, some true, 'o'⟩, -- U+006F LATIN SMALL LETTER O
  ⟨.mid, .central, none, 'ə'⟩, -- U+0259 LATIN SMALL LETTER SCHWA
  ⟨.openMid, .front, some false, 'ɛ'⟩, -- U+025B LATIN SMALL LETTER OPEN E
  ⟨.openMid, .front, some true, 'œ'⟩, -- U+0153 LATIN SMALL LIGATURE OE
  ⟨.openMid, .central, some false, 'ɜ'⟩, -- U+025C LATIN SMALL LETTER REVERSED OPEN E
  ⟨.openMid, .central, some true, 'ɞ'⟩, -- U+025E LATIN SMALL LETTER CLOSED REVERSED OPEN E
  ⟨.openMid, .back, some false, 'ʌ'⟩, -- U+028C LATIN SMALL LETTER TURNED V
  ⟨.openMid, .back, some true, 'ɔ'⟩, -- U+0254 LATIN SMALL LETTER OPEN O
  ⟨.nearOpen, .front, some false, 'æ'⟩, -- U+00E6 LATIN SMALL LETTER AE
  ⟨.nearOpen, .central, none, 'ɐ'⟩, -- U+0250 LATIN SMALL LETTER TURNED A
  ⟨.open, .front, some false, 'a'⟩, -- U+0061 LATIN SMALL LETTER A
  ⟨.open, .front, some true, 'ɶ'⟩, -- U+0276 LATIN LETTER SMALL CAPITAL OE
  ⟨.open, .back, some false, 'ɑ'⟩, -- U+0251 LATIN SMALL LETTER ALPHA
  ⟨.open, .back, some true, 'ɒ'⟩] -- U+0252 LATIN SMALL LETTER TURNED ALPHA

/-! ## Other IPA sections -/

/-- Clicks, voiced implosives and the ejective mark. -/
def nonPulmonic : Ordered := Ordered.ofList [
  'ʘ', -- U+0298 LATIN LETTER BILABIAL CLICK
  'ǀ', -- U+01C0 LATIN LETTER DENTAL CLICK
  'ǃ', -- U+01C3 LATIN LETTER RETROFLEX CLICK
  'ǂ', -- U+01C2 LATIN LETTER ALVEOLAR CLICK
  'ǁ', -- U+01C1 LATIN LETTER LATERAL CLICK
  'ɓ', -- U+0253 LATIN SMALL LETTER B WITH HOOK
  'ɗ', -- U+0257 LATIN SMALL LETTER D WITH HOOK
  'ʄ', -- U+0284 LATIN SMALL LETTER DOTLESS J WITH STROKE AND HOOK
  'ɠ', -- U+0260 LATIN SMALL LETTER G WITH HOOK
  'ʛ', -- U+029B LATIN LETTER SMALL CAPITAL G WITH HOOK
  'ʼ'] -- U+02BC MODIFIER LETTER APOSTROPHE

/-- The chart's "other symbols" letters. -/
def otherSymbols : Ordered := Ordered.ofList [
  'ʍ', -- U+028D LATIN SMALL LETTER TURNED W
  'w', -- U+0077 LATIN SMALL LETTER W
  'ɥ', -- U+0265 LATIN SMALL LETTER TURNED H
  'ʜ', -- U+029C LATIN LETTER SMALL CAPITAL H
  'ʢ', -- U+02A2 LATIN LETTER REVERSED GLOTTAL STOP WITH STROKE
  'ʡ', -- U+02A1 LATIN LETTER GLOTTAL STOP WITH STROKE
  'ɕ', -- U+0255 LATIN SMALL LETTER C WITH CURL
  'ʑ', -- U+0291 LATIN SMALL LETTER Z WITH CURL
  'ɺ', -- U+027A LATIN SMALL LETTER TURNED R WITH LONG LEG
  'ɧ'] -- U+0267 LATIN SMALL LETTER HENG WITH HOOK

/-- The tie bars, below and above. -/
def ties : Ordered := Ordered.ofList [
  '\u0361', -- U+0361 COMBINING DOUBLE INVERTED BREVE
  '\u035C'] -- U+035C COMBINING DOUBLE BREVE BELOW

/-- The diacritics of the chart, in chart order. `̊` and `̍` are the above-variants
for letters with descenders. -/
def diacritics : Ordered := Ordered.ofList [
  '\u0325', -- U+0325 COMBINING RING BELOW
  '\u030A', -- U+030A COMBINING RING ABOVE
  '\u032C', -- U+032C COMBINING CARON BELOW
  'ʰ', -- U+02B0 MODIFIER LETTER SMALL H
  '\u0339', -- U+0339 COMBINING RIGHT HALF RING BELOW
  '\u031C', -- U+031C COMBINING LEFT HALF RING BELOW
  '\u031F', -- U+031F COMBINING PLUS SIGN BELOW
  '\u0320', -- U+0320 COMBINING MINUS SIGN BELOW
  '\u0308', -- U+0308 COMBINING DIAERESIS
  '\u033D', -- U+033D COMBINING X ABOVE
  '\u0329', -- U+0329 COMBINING VERTICAL LINE BELOW
  '\u030D', -- U+030D COMBINING VERTICAL LINE ABOVE
  '\u032F', -- U+032F COMBINING INVERTED BREVE BELOW
  '˞', -- U+02DE MODIFIER LETTER RHOTIC HOOK
  '\u0324', -- U+0324 COMBINING DIAERESIS BELOW
  '\u0330', -- U+0330 COMBINING TILDE BELOW
  '\u033C', -- U+033C COMBINING SEAGULL BELOW
  'ʷ', -- U+02B7 MODIFIER LETTER SMALL W
  'ʲ', -- U+02B2 MODIFIER LETTER SMALL J
  'ˠ', -- U+02E0 MODIFIER LETTER SMALL GAMMA
  'ˤ', -- U+02E4 MODIFIER LETTER SMALL REVERSED GLOTTAL STOP
  '\u0334', -- U+0334 COMBINING TILDE OVERLAY
  '\u031D', -- U+031D COMBINING UP TACK BELOW
  '\u031E', -- U+031E COMBINING DOWN TACK BELOW
  '\u0318', -- U+0318 COMBINING LEFT TACK BELOW
  '\u0319', -- U+0319 COMBINING RIGHT TACK BELOW
  '\u032A', -- U+032A COMBINING BRIDGE BELOW
  '\u033A', -- U+033A COMBINING INVERTED BRIDGE BELOW
  '\u033B', -- U+033B COMBINING SQUARE BELOW
  '\u0303', -- U+0303 COMBINING TILDE
  'ⁿ', -- U+207F SUPERSCRIPT LATIN SMALL LETTER N
  'ˡ', -- U+02E1 MODIFIER LETTER SMALL L
  '\u031A'] -- U+031A COMBINING LEFT ANGLE ABOVE

/-- Stress, length, grouping and linking marks. -/
def suprasegmentals : Ordered := Ordered.ofList [
  'ˈ', -- U+02C8 MODIFIER LETTER VERTICAL LINE
  'ˌ', -- U+02CC MODIFIER LETTER LOW VERTICAL LINE
  'ː', -- U+02D0 MODIFIER LETTER TRIANGULAR COLON
  'ˑ', -- U+02D1 MODIFIER LETTER HALF TRIANGULAR COLON
  '\u0306', -- U+0306 COMBINING BREVE
  '|', -- U+007C VERTICAL LINE
  '‖', -- U+2016 DOUBLE VERTICAL LINE
  '.', -- U+002E FULL STOP
  '‿'] -- U+203F UNDERTIE

/-- Tone diacritics: level (extra high to extra low), then contour. -/
def toneDiacritics : Ordered := Ordered.ofList [
  '\u030B', -- U+030B COMBINING DOUBLE ACUTE ACCENT
  '\u0301', -- U+0301 COMBINING ACUTE ACCENT
  '\u0304', -- U+0304 COMBINING MACRON
  '\u0300', -- U+0300 COMBINING GRAVE ACCENT
  '\u030F', -- U+030F COMBINING DOUBLE GRAVE ACCENT
  '\u030C', -- U+030C COMBINING CARON
  '\u0302', -- U+0302 COMBINING CIRCUMFLEX ACCENT
  '\u1DC4', -- U+1DC4 COMBINING MACRON-ACUTE
  '\u1DC5', -- U+1DC5 COMBINING GRAVE-MACRON
  '\u1DC8'] -- U+1DC8 COMBINING GRAVE-ACUTE-GRAVE

/-- Tone letters, downstep, upstep and global rise and fall. -/
def toneLetters : Ordered := Ordered.ofList [
  '˥', -- U+02E5 MODIFIER LETTER EXTRA-HIGH TONE BAR
  '˦', -- U+02E6 MODIFIER LETTER HIGH TONE BAR
  '˧', -- U+02E7 MODIFIER LETTER MID TONE BAR
  '˨', -- U+02E8 MODIFIER LETTER LOW TONE BAR
  '˩', -- U+02E9 MODIFIER LETTER EXTRA-LOW TONE BAR
  'ꜜ', -- U+A71C MODIFIER LETTER RAISED DOWN ARROW
  'ꜛ', -- U+A71B MODIFIER LETTER RAISED UP ARROW
  '↗', -- U+2197 NORTH EAST ARROW
  '↘'] -- U+2198 SOUTH EAST ARROW

/-- The pulmonic consonants as an ordered alphabet. -/
def pulmonicSymbols : Ordered := Ordered.ofList (pulmonic.map (·.symbol))

/-- The vowels as an ordered alphabet. -/
def vowelSymbols : Ordered := Ordered.ofList (vowels.map (·.symbol))

/-- All IPA letters: pulmonic consonants, non-pulmonic symbols, other symbols and vowels. -/
def ipaLetters : Ordered :=
  ((pulmonicSymbols.append nonPulmonic).append otherSymbols).append vowelSymbols

/-- All IPA marks: ties, diacritics, suprasegmentals and tones. -/
def ipaMarks : Ordered :=
  (((ties.append diacritics).append suprasegmentals).append toneDiacritics).append toneLetters

/-! ## extIPA (ICPLA 2025 chart) -/

/-- The single-code-point letters of the 2025 chart that are not IPA letters, in chart
reading order: the consonant table row by row, then the other sounds. -/
def extIpaLetters : Ordered := Ordered.ofList [
  'ꞯ', -- U+A7AF LATIN LETTER SMALL CAPITAL Q (velopharyngeal plosive, voiceless)
  '𝼂', -- U+1DF02 LATIN LETTER SMALL CAPITAL TURNED G (velopharyngeal plosive, voiced)
  '𝼀', -- U+1DF00 LATIN SMALL LETTER FENG DIGRAPH WITH TRILL (velopharyngeal trill)
  'ʩ', -- U+02A9 LATIN SMALL LETTER FENG DIGRAPH (velopharyngeal fricative)
  'ꞎ', -- U+A78E LATIN SMALL LETTER L WITH RETROFLEX HOOK AND BELT (retroflex lateral fricative, voiceless)
  '𝼅', -- U+1DF05 LATIN SMALL LETTER LEZH WITH RETROFLEX HOOK (retroflex lateral fricative, voiced)
  '𝼆', -- U+1DF06 LATIN SMALL LETTER TURNED Y WITH BELT (palatal lateral fricative)
  '𝼄', -- U+1DF04 LATIN LETTER SMALL CAPITAL L WITH BELT (velar lateral fricative)
  'ʪ', -- U+02AA LATIN SMALL LETTER LS DIGRAPH (lateral + median fricative, voiceless)
  'ʫ', -- U+02AB LATIN SMALL LETTER LZ DIGRAPH (lateral + median fricative, voiced)
  'ʬ', -- U+02AC LATIN LETTER BILABIAL PERCUSSIVE (bilabial percussive)
  'ʭ', -- U+02AD LATIN LETTER BIDENTAL PERCUSSIVE (bidental percussive)
  '𝼃', -- U+1DF03 LATIN SMALL LETTER REVERSED K (velodorsal plosive, voiceless)
  '𝼁', -- U+1DF01 LATIN SMALL LETTER REVERSED SCRIPT G (velodorsal plosive, voiced)
  '𝼇', -- U+1DF07 LATIN SMALL LETTER REVERSED ENG (velodorsal nasal)
  '¡'] -- U+00A1 INVERTED EXCLAMATION MARK (sublaminal lower-alveolar percussive)

/-- The diacritics and modifier marks the 2025 chart adds to the IPA: those of the
consonant table, the diacritics section, the voicing section, the release modifiers
of the other sounds and the indeterminacy circle. -/
def extIpaDiacritics : Ordered := Ordered.ofList [
  '\u0346', -- U+0346 COMBINING BRIDGE ABOVE (dentolabial, bidental and interdental: bridge above)
  '\u0347', -- U+0347 COMBINING EQUALS SIGN BELOW (labioalveolar: equals below)
  '\u034D', -- U+034D COMBINING LEFT RIGHT ARROW BELOW (labial spreading)
  '\u034A', -- U+034A COMBINING NOT TILDE ABOVE (partially denasal)
  '\u0354', -- U+0354 COMBINING LEFT ARROWHEAD BELOW (main gesture offset right)
  '\u0348', -- U+0348 COMBINING DOUBLE VERTICAL LINE BELOW (strong articulation)
  '\u033E', -- U+033E COMBINING VERTICAL TILDE (fricative nasal escape)
  '\u0355', -- U+0355 COMBINING RIGHT ARROWHEAD BELOW (main gesture offset left)
  '\u0349', -- U+0349 COMBINING LEFT ANGLE BELOW (weak articulation)
  '𐞐', -- U+10790 MODIFIER LETTER SMALL FENG DIGRAPH (velopharyngeal friction)
  '\u034E', -- U+034E COMBINING UPWARDS ARROW BELOW (whistled articulation)
  '\u005C', -- U+005C REVERSE SOLIDUS (reiteration)
  '↓', -- U+2193 DOWNWARDS ARROW (ingressive airflow)
  '\u0362', -- U+0362 COMBINING DOUBLE RIGHTWARDS ARROW BELOW (sliding articulation)
  'ˬ', -- U+02EC MODIFIER LETTER VOICING (pre- or post-voicing)
  '˷', -- U+02F7 MODIFIER LETTER LOW TILDE (post-creak)
  '\u1ABD', -- U+1ABD COMBINING PARENTHESES BELOW (partial voicing or devoicing)
  '\u1AC3', -- U+1AC3 COMBINING LEFT PARENTHESIS BELOW LEFT (initial partial voicing or devoicing)
  '\u1AC4', -- U+1AC4 COMBINING RIGHT PARENTHESIS BELOW RIGHT (final partial voicing or devoicing)
  '\u1ABB', -- U+1ABB COMBINING PARENTHESES ABOVE (partial devoicing, above)
  '\u1AC1', -- U+1AC1 COMBINING LEFT PARENTHESIS ABOVE LEFT (initial partial devoicing, above)
  '\u1AC2', -- U+1AC2 COMBINING RIGHT PARENTHESIS ABOVE RIGHT (final partial devoicing, above)
  '˭', -- U+02ED MODIFIER LETTER UNASPIRATED (unaspirated)
  '𐞁', -- U+10781 MODIFIER LETTER SUPERSCRIPT TRIANGULAR COLON (long aspiration)
  '𐞞', -- U+1079E MODIFIER LETTER SMALL LEZH (lateral fricated release)
  '𐞜', -- U+1079C MODIFIER LETTER SMALL CAPITAL L WITH BELT (lateral fricated release)
  '𐞙', -- U+10799 MODIFIER LETTER SMALL LS DIGRAPH (lateral and median release)
  '𐞚', -- U+1079A MODIFIER LETTER SMALL LZ DIGRAPH (lateral and median release)
  '\u20DD'] -- U+20DD COMBINING ENCLOSING CIRCLE (indeterminate sound)

/-- Every cell of the 2025 consonant table, row by row (NFC). -/
def extIpaConsonants : Graphemic := Graphemic.ofList [
  "p̪", -- U+0070 U+032A LATIN SMALL LETTER P + COMBINING BRIDGE BELOW
  "b̪", -- U+0062 U+032A LATIN SMALL LETTER B + COMBINING BRIDGE BELOW
  "p͇", -- U+0070 U+0347 LATIN SMALL LETTER P + COMBINING EQUALS SIGN BELOW
  "b͇", -- U+0062 U+0347 LATIN SMALL LETTER B + COMBINING EQUALS SIGN BELOW
  "p͆", -- U+0070 U+0346 LATIN SMALL LETTER P + COMBINING BRIDGE ABOVE
  "b͆", -- U+0062 U+0346 LATIN SMALL LETTER B + COMBINING BRIDGE ABOVE
  "t̼", -- U+0074 U+033C LATIN SMALL LETTER T + COMBINING SEAGULL BELOW
  "d̼", -- U+0064 U+033C LATIN SMALL LETTER D + COMBINING SEAGULL BELOW
  "t̪͆", -- U+0074 U+032A U+0346 LATIN SMALL LETTER T + COMBINING BRIDGE BELOW + COMBINING BRIDGE ABOVE
  "d̪͆", -- U+0064 U+032A U+0346 LATIN SMALL LETTER D + COMBINING BRIDGE BELOW + COMBINING BRIDGE ABOVE
  "ꞯ", -- U+A7AF LATIN LETTER SMALL CAPITAL Q
  "𝼂", -- U+1DF02 LATIN LETTER SMALL CAPITAL TURNED G
  "m͇̊", -- U+006D U+0347 U+030A LATIN SMALL LETTER M + COMBINING EQUALS SIGN BELOW + COMBINING RING ABOVE
  "m͇", -- U+006D U+0347 LATIN SMALL LETTER M + COMBINING EQUALS SIGN BELOW
  "m̥͆", -- U+006D U+0325 U+0346 LATIN SMALL LETTER M + COMBINING RING BELOW + COMBINING BRIDGE ABOVE
  "m͆", -- U+006D U+0346 LATIN SMALL LETTER M + COMBINING BRIDGE ABOVE
  "n̼̊", -- U+006E U+033C U+030A LATIN SMALL LETTER N + COMBINING SEAGULL BELOW + COMBINING RING ABOVE
  "n̼", -- U+006E U+033C LATIN SMALL LETTER N + COMBINING SEAGULL BELOW
  "n̪̥͆", -- U+006E U+032A U+0325 U+0346 LATIN SMALL LETTER N + COMBINING BRIDGE BELOW + COMBINING RING BELOW + COMBINING BRIDGE ABOVE
  "n̪͆", -- U+006E U+032A U+0346 LATIN SMALL LETTER N + COMBINING BRIDGE BELOW + COMBINING BRIDGE ABOVE
  "r̼", -- U+0072 U+033C LATIN SMALL LETTER R + COMBINING SEAGULL BELOW
  "r̪͆", -- U+0072 U+032A U+0346 LATIN SMALL LETTER R + COMBINING BRIDGE BELOW + COMBINING BRIDGE ABOVE
  "𝼀", -- U+1DF00 LATIN SMALL LETTER FENG DIGRAPH WITH TRILL
  "𝼀̬", -- U+1DF00 U+032C LATIN SMALL LETTER FENG DIGRAPH WITH TRILL + COMBINING CARON BELOW
  "f͇", -- U+0066 U+0347 LATIN SMALL LETTER F + COMBINING EQUALS SIGN BELOW
  "v͇", -- U+0076 U+0347 LATIN SMALL LETTER V + COMBINING EQUALS SIGN BELOW
  "f͆", -- U+0066 U+0346 LATIN SMALL LETTER F + COMBINING BRIDGE ABOVE
  "v͆", -- U+0076 U+0346 LATIN SMALL LETTER V + COMBINING BRIDGE ABOVE
  "h̪͆", -- U+0068 U+032A U+0346 LATIN SMALL LETTER H + COMBINING BRIDGE BELOW + COMBINING BRIDGE ABOVE
  "ɦ̪͆", -- U+0266 U+032A U+0346 LATIN SMALL LETTER H WITH HOOK + COMBINING BRIDGE BELOW + COMBINING BRIDGE ABOVE
  "θ̼", -- U+03B8 U+033C GREEK SMALL LETTER THETA + COMBINING SEAGULL BELOW
  "ð̼", -- U+00F0 U+033C LATIN SMALL LETTER ETH + COMBINING SEAGULL BELOW
  "θ̪͆", -- U+03B8 U+032A U+0346 GREEK SMALL LETTER THETA + COMBINING BRIDGE BELOW + COMBINING BRIDGE ABOVE
  "ð̪͆", -- U+00F0 U+032A U+0346 LATIN SMALL LETTER ETH + COMBINING BRIDGE BELOW + COMBINING BRIDGE ABOVE
  "θ͇", -- U+03B8 U+0347 GREEK SMALL LETTER THETA + COMBINING EQUALS SIGN BELOW
  "ð͇", -- U+00F0 U+0347 LATIN SMALL LETTER ETH + COMBINING EQUALS SIGN BELOW
  "ʩ", -- U+02A9 LATIN SMALL LETTER FENG DIGRAPH
  "ʩ̬", -- U+02A9 U+032C LATIN SMALL LETTER FENG DIGRAPH + COMBINING CARON BELOW
  "ɬ̼", -- U+026C U+033C LATIN SMALL LETTER L WITH BELT + COMBINING SEAGULL BELOW
  "ɮ̼", -- U+026E U+033C LATIN SMALL LETTER LEZH + COMBINING SEAGULL BELOW
  "ɬ̪͆", -- U+026C U+032A U+0346 LATIN SMALL LETTER L WITH BELT + COMBINING BRIDGE BELOW + COMBINING BRIDGE ABOVE
  "ɮ̪͆", -- U+026E U+032A U+0346 LATIN SMALL LETTER LEZH + COMBINING BRIDGE BELOW + COMBINING BRIDGE ABOVE
  "ꞎ", -- U+A78E LATIN SMALL LETTER L WITH RETROFLEX HOOK AND BELT
  "𝼅", -- U+1DF05 LATIN SMALL LETTER LEZH WITH RETROFLEX HOOK
  "𝼆", -- U+1DF06 LATIN SMALL LETTER TURNED Y WITH BELT
  "𝼆̬", -- U+1DF06 U+032C LATIN SMALL LETTER TURNED Y WITH BELT + COMBINING CARON BELOW
  "𝼄", -- U+1DF04 LATIN LETTER SMALL CAPITAL L WITH BELT
  "𝼄̬", -- U+1DF04 U+032C LATIN LETTER SMALL CAPITAL L WITH BELT + COMBINING CARON BELOW
  "ʪ", -- U+02AA LATIN SMALL LETTER LS DIGRAPH
  "ʫ", -- U+02AB LATIN SMALL LETTER LZ DIGRAPH
  "m̥̾", -- U+006D U+0325 U+033E LATIN SMALL LETTER M + COMBINING RING BELOW + COMBINING VERTICAL TILDE
  "m̾", -- U+006D U+033E LATIN SMALL LETTER M + COMBINING VERTICAL TILDE
  "ɱ̥̾", -- U+0271 U+0325 U+033E LATIN SMALL LETTER M WITH HOOK + COMBINING RING BELOW + COMBINING VERTICAL TILDE
  "ɱ̾", -- U+0271 U+033E LATIN SMALL LETTER M WITH HOOK + COMBINING VERTICAL TILDE
  "n̥̾", -- U+006E U+0325 U+033E LATIN SMALL LETTER N + COMBINING RING BELOW + COMBINING VERTICAL TILDE
  "n̾", -- U+006E U+033E LATIN SMALL LETTER N + COMBINING VERTICAL TILDE
  "ɳ̥̾", -- U+0273 U+0325 U+033E LATIN SMALL LETTER N WITH RETROFLEX HOOK + COMBINING RING BELOW + COMBINING VERTICAL TILDE
  "ɳ̾", -- U+0273 U+033E LATIN SMALL LETTER N WITH RETROFLEX HOOK + COMBINING VERTICAL TILDE
  "ɲ̥̾", -- U+0272 U+0325 U+033E LATIN SMALL LETTER N WITH LEFT HOOK + COMBINING RING BELOW + COMBINING VERTICAL TILDE
  "ɲ̾", -- U+0272 U+033E LATIN SMALL LETTER N WITH LEFT HOOK + COMBINING VERTICAL TILDE
  "ŋ̥̾", -- U+014B U+0325 U+033E LATIN SMALL LETTER ENG + COMBINING RING BELOW + COMBINING VERTICAL TILDE
  "ŋ̾", -- U+014B U+033E LATIN SMALL LETTER ENG + COMBINING VERTICAL TILDE
  "l̼", -- U+006C U+033C LATIN SMALL LETTER L + COMBINING SEAGULL BELOW
  "l̪͆", -- U+006C U+032A U+0346 LATIN SMALL LETTER L + COMBINING BRIDGE BELOW + COMBINING BRIDGE ABOVE
  "ʬ", -- U+02AC LATIN LETTER BILABIAL PERCUSSIVE
  "ʭ"] -- U+02AD LATIN LETTER BIDENTAL PERCUSSIVE

/-- The worked examples of the diacritics and voicing sections (NFC). -/
def extIpaExamples : Graphemic := Graphemic.ofList [
  "s͍", -- U+0073 U+034D LATIN SMALL LETTER S + COMBINING LEFT RIGHT ARROW BELOW
  "u͍", -- U+0075 U+034D LATIN SMALL LETTER U + COMBINING LEFT RIGHT ARROW BELOW
  "m͊", -- U+006D U+034A LATIN SMALL LETTER M + COMBINING NOT TILDE ABOVE
  "s͔", -- U+0073 U+0354 LATIN SMALL LETTER S + COMBINING LEFT ARROWHEAD BELOW
  "f͈", -- U+0066 U+0348 LATIN SMALL LETTER F + COMBINING DOUBLE VERTICAL LINE BELOW
  "v̾", -- U+0076 U+033E LATIN SMALL LETTER V + COMBINING VERTICAL TILDE
  "s͕", -- U+0073 U+0355 LATIN SMALL LETTER S + COMBINING RIGHT ARROWHEAD BELOW
  "v͉", -- U+0076 U+0349 LATIN SMALL LETTER V + COMBINING LEFT ANGLE BELOW
  "s𐞐", -- U+0073 U+10790 LATIN SMALL LETTER S + MODIFIER LETTER SMALL FENG DIGRAPH
  "ʒ𐞐", -- U+0292 U+10790 LATIN SMALL LETTER EZH + MODIFIER LETTER SMALL FENG DIGRAPH
  "s͎", -- U+0073 U+034E LATIN SMALL LETTER S + COMBINING UPWARDS ARROW BELOW
  "p\\p\\p", -- U+0070 U+005C U+0070 U+005C U+0070 LATIN SMALL LETTER P + REVERSE SOLIDUS + LATIN SMALL LETTER P + REVERSE SOLIDUS + LATIN SMALL LETTER P
  "p↓", -- U+0070 U+2193 LATIN SMALL LETTER P + DOWNWARDS ARROW
  "θ͢s", -- U+03B8 U+0362 U+0073 GREEK SMALL LETTER THETA + COMBINING DOUBLE RIGHTWARDS ARROW BELOW + LATIN SMALL LETTER S
  "ˬz", -- U+02EC U+007A MODIFIER LETTER VOICING + LATIN SMALL LETTER Z
  "zˬ", -- U+007A U+02EC LATIN SMALL LETTER Z + MODIFIER LETTER VOICING
  "a˷", -- U+0061 U+02F7 LATIN SMALL LETTER A + MODIFIER LETTER LOW TILDE
  "z̥᪽", -- U+007A U+0325 U+1ABD LATIN SMALL LETTER Z + COMBINING RING BELOW + COMBINING PARENTHESES BELOW
  "ʒ̊᪻", -- U+0292 U+030A U+1ABB LATIN SMALL LETTER EZH + COMBINING RING ABOVE + COMBINING PARENTHESES ABOVE
  "z̥᫃", -- U+007A U+0325 U+1AC3 LATIN SMALL LETTER Z + COMBINING RING BELOW + COMBINING LEFT PARENTHESIS BELOW LEFT
  "ʒ̊᫁", -- U+0292 U+030A U+1AC1 LATIN SMALL LETTER EZH + COMBINING RING ABOVE + COMBINING LEFT PARENTHESIS ABOVE LEFT
  "z̥᫄", -- U+007A U+0325 U+1AC4 LATIN SMALL LETTER Z + COMBINING RING BELOW + COMBINING RIGHT PARENTHESIS BELOW RIGHT
  "ʒ̊᫂", -- U+0292 U+030A U+1AC2 LATIN SMALL LETTER EZH + COMBINING RING ABOVE + COMBINING RIGHT PARENTHESIS ABOVE RIGHT
  "s̬᪽", -- U+0073 U+032C U+1ABD LATIN SMALL LETTER S + COMBINING CARON BELOW + COMBINING PARENTHESES BELOW
  "s̬᫃", -- U+0073 U+032C U+1AC3 LATIN SMALL LETTER S + COMBINING CARON BELOW + COMBINING LEFT PARENTHESIS BELOW LEFT
  "s̬᫄", -- U+0073 U+032C U+1AC4 LATIN SMALL LETTER S + COMBINING CARON BELOW + COMBINING RIGHT PARENTHESIS BELOW RIGHT
  "ʰp", -- U+02B0 U+0070 MODIFIER LETTER SMALL H + LATIN SMALL LETTER P
  "p˭", -- U+0070 U+02ED LATIN SMALL LETTER P + MODIFIER LETTER UNASPIRATED
  "tʰʰ", -- U+0074 U+02B0 U+02B0 LATIN SMALL LETTER T + MODIFIER LETTER SMALL H + MODIFIER LETTER SMALL H
  "tʰ𐞁"] -- U+0074 U+02B0 U+10781 LATIN SMALL LETTER T + MODIFIER LETTER SMALL H + MODIFIER LETTER SUPERSCRIPT TRIANGULAR COLON

/-- The "other sounds" of the 2025 chart (NFC). -/
def extIpaOtherSounds : Graphemic := Graphemic.ofList [
  "ɹ̺", -- U+0279 U+033A LATIN SMALL LETTER TURNED R + COMBINING INVERTED BRIDGE BELOW (apical r)
  "ɹ̈", -- U+0279 U+0308 LATIN SMALL LETTER TURNED R + COMBINING DIAERESIS (bunched or molar r)
  "s̻", -- U+0073 U+033B LATIN SMALL LETTER S + COMBINING SQUARE BELOW (laminal fricative)
  "z̻", -- U+007A U+033B LATIN SMALL LETTER Z + COMBINING SQUARE BELOW (laminal fricative)
  "𝼃", -- U+1DF03 LATIN SMALL LETTER REVERSED K (velodorsal plosive)
  "𝼁", -- U+1DF01 LATIN SMALL LETTER REVERSED SCRIPT G (velodorsal plosive)
  "𝼇", -- U+1DF07 LATIN SMALL LETTER REVERSED ENG (velodorsal nasal)
  "¡", -- U+00A1 INVERTED EXCLAMATION MARK (sublaminal lower-alveolar percussive)
  "ǃ¡", -- U+01C3 U+00A1 LATIN LETTER RETROFLEX CLICK + INVERTED EXCLAMATION MARK (alveolar click with sublaminal percussive release)
  "d𐞞", -- U+0064 U+1079E LATIN SMALL LETTER D + MODIFIER LETTER SMALL LEZH ([d] with lateral fricated release)
  "k𐞜", -- U+006B U+1079C LATIN SMALL LETTER K + MODIFIER LETTER SMALL CAPITAL L WITH BELT ([k] with lateral fricated release)
  "t𐞙", -- U+0074 U+10799 LATIN SMALL LETTER T + MODIFIER LETTER SMALL LS DIGRAPH ([t] with lateral and median release)
  "d𐞚", -- U+0064 U+1079A LATIN SMALL LETTER D + MODIFIER LETTER SMALL LZ DIGRAPH ([d] with lateral and median release)
  "ↀ͡r̪͆", -- U+2180 U+0361 U+0072 U+032A U+0346 ROMAN NUMERAL ONE THOUSAND C D + COMBINING DOUBLE INVERTED BREVE + LATIN SMALL LETTER R + COMBINING BRIDGE BELOW + COMBINING BRIDGE ABOVE (buccal interdental trill)
  "tʰ̪͆", -- U+0074 U+02B0 U+032A U+0346 LATIN SMALL LETTER T + MODIFIER LETTER SMALL H + COMBINING BRIDGE BELOW + COMBINING BRIDGE ABOVE ([t] with bidental aspiration)
  "t̼͡θ̼", -- U+0074 U+033C U+0361 U+03B8 U+033C LATIN SMALL LETTER T + COMBINING SEAGULL BELOW + COMBINING DOUBLE INVERTED BREVE + GREEK SMALL LETTER THETA + COMBINING SEAGULL BELOW (linguolabial affricate)
  "d̼͡ð̼", -- U+0064 U+033C U+0361 U+00F0 U+033C LATIN SMALL LETTER D + COMBINING SEAGULL BELOW + COMBINING DOUBLE INVERTED BREVE + LATIN SMALL LETTER ETH + COMBINING SEAGULL BELOW (linguolabial affricate)
  "*"] -- U+002A ASTERISK (sound with no available symbol)

/-- The closed, representable rhythm and uncertainty notation of the 2025 chart:
pauses, the partially indeterminate classes, and the span delimiters. The open-ended
notation is listed in the module documentation instead. -/
def extIpaNotation : Graphemic := Graphemic.ofList [
  "(.)", -- U+0028 U+002E U+0029 LEFT PARENTHESIS + FULL STOP + RIGHT PARENTHESIS (short pause)
  "(..)", -- U+0028 U+002E U+002E U+0029 LEFT PARENTHESIS + FULL STOP + FULL STOP + RIGHT PARENTHESIS (medium pause)
  "(…)", -- U+0028 U+2026 U+0029 LEFT PARENTHESIS + HORIZONTAL ELLIPSIS + RIGHT PARENTHESIS (long pause)
  "C⃝", -- U+0043 U+20DD LATIN CAPITAL LETTER C + COMBINING ENCLOSING CIRCLE (consonant)
  "Ȼ⃝", -- U+023B U+20DD LATIN CAPITAL LETTER C WITH STROKE + COMBINING ENCLOSING CIRCLE (obstruent)
  "F⃝", -- U+0046 U+20DD LATIN CAPITAL LETTER F + COMBINING ENCLOSING CIRCLE (fricative)
  "L⃝", -- U+004C U+20DD LATIN CAPITAL LETTER L + COMBINING ENCLOSING CIRCLE (liquid)
  "G⃝", -- U+0047 U+20DD LATIN CAPITAL LETTER G + COMBINING ENCLOSING CIRCLE (glide)
  "N⃝", -- U+004E U+20DD LATIN CAPITAL LETTER N + COMBINING ENCLOSING CIRCLE (nasal)
  "P⃝", -- U+0050 U+20DD LATIN CAPITAL LETTER P + COMBINING ENCLOSING CIRCLE (plosive)
  "R⃝", -- U+0052 U+20DD LATIN CAPITAL LETTER R + COMBINING ENCLOSING CIRCLE (rhotic or resonant)
  "S⃝", -- U+0053 U+20DD LATIN CAPITAL LETTER S + COMBINING ENCLOSING CIRCLE (sibilant)
  "T⃝", -- U+0054 U+20DD LATIN CAPITAL LETTER T + COMBINING ENCLOSING CIRCLE (tone/accent)
  "Ṽ⃝", -- U+1E7C U+20DD LATIN CAPITAL LETTER V WITH TILDE + COMBINING ENCLOSING CIRCLE (nasal vowel)
  "Ʞ⃝", -- U+A7B0 U+20DD LATIN CAPITAL LETTER TURNED K + COMBINING ENCLOSING CIRCLE (click)
  "σ⃝", -- U+03C3 U+20DD GREEK SMALL LETTER SIGMA + COMBINING ENCLOSING CIRCLE (syllable)
  "(", -- U+0028 LEFT PARENTHESIS (silent articulation, open)
  ")", -- U+0029 RIGHT PARENTHESIS (silent articulation, close)
  "⸨", -- U+2E28 LEFT DOUBLE PARENTHESIS (extraneous noise, open)
  "⸩", -- U+2E29 RIGHT DOUBLE PARENTHESIS (extraneous noise, close)
  "🤇", -- U+1F907 LEFT HALF CIRCLE (cartouche, open)
  "⨵", -- U+2A35 MULTIPLICATION SIGN IN RIGHT HALF CIRCLE (cartouche, close)
  "{", -- U+007B LEFT CURLY BRACKET (connected-speech span, open)
  "}"] -- U+007D RIGHT CURLY BRACKET (connected-speech span, close)

/-- The connected-speech labels the chart names. The chart says other musical terms
"may also be used", so this list is not closed. -/
def extIpaSpeechLabels : Graphemic := Graphemic.ofList
  ["f", "ff", "p", "pp", "allegro", "lento", "crescendo", "rallentando"]

/-- The diacritics of the 2015 chart with one code point, as encoded in
`extIPA_2016.pdf`. Kept to record the 2025 changes. -/
def extIpa2015Diacritics : Ordered := Ordered.ofList [
  '\u034D', -- U+034D COMBINING LEFT RIGHT ARROW BELOW
  '\u0348', -- U+0348 COMBINING DOUBLE VERTICAL LINE BELOW
  '\u0349', -- U+0349 COMBINING LEFT ANGLE BELOW
  '\u034A', -- U+034A COMBINING NOT TILDE ABOVE
  '\u034B', -- U+034B COMBINING HOMOTHETIC ABOVE
  '\u034C', -- U+034C COMBINING ALMOST EQUAL TO ABOVE
  '\u034E', -- U+034E COMBINING UPWARDS ARROW BELOW
  '\u0362', -- U+0362 COMBINING DOUBLE RIGHTWARDS ARROW BELOW
  '\u0346', -- U+0346 COMBINING BRIDGE ABOVE
  '\u0347', -- U+0347 COMBINING EQUALS SIGN BELOW
  '\u0354', -- U+0354 COMBINING LEFT ARROWHEAD BELOW
  '\u0355', -- U+0355 COMBINING RIGHT ARROWHEAD BELOW
  'ˬ', -- U+02EC MODIFIER LETTER VOICING
  '˭', -- U+02ED MODIFIER LETTER UNASPIRATED
  '↓', -- U+2193 DOWNWARDS ARROW
  '\u005C'] -- U+005C REVERSE SOLIDUS

/-! ## VoQS -/

/-- The 2016 VoQS chart, as transcribed (see the module documentation). -/
def voqs : Graphemic := Graphemic.ofList [
  "ↀ", -- U+2180 ROMAN NUMERAL ONE THOUSAND C D (buccal airstream)
  "↓", -- U+2193 DOWNWARDS ARROW (pulmonic ingressive speech)
  "Œ", -- U+0152 LATIN CAPITAL LIGATURE OE (œsophageal airstream)
  "Ю", -- U+042E CYRILLIC CAPITAL LETTER YU (tracheo-œsophageal speech)
  "V", -- U+0056 LATIN CAPITAL LETTER V (modal voice)
  "F", -- U+0046 LATIN CAPITAL LETTER F (falsetto)
  "W", -- U+0057 LATIN CAPITAL LETTER W (whisper)
  "C", -- U+0043 LATIN CAPITAL LETTER C (creak)
  "Ṿ", -- U+1E7E LATIN CAPITAL LETTER V WITH DOT BELOW (whispery voice)
  "V̰", -- U+0056 U+0330 LATIN CAPITAL LETTER V + COMBINING TILDE BELOW (creaky voice)
  "V̤", -- U+0056 U+0324 LATIN CAPITAL LETTER V + COMBINING DIAERESIS BELOW (breathy voice)
  "V!", -- U+0056 U+0021 LATIN CAPITAL LETTER V + EXCLAMATION MARK (harsh voice)
  "F̣", -- U+0046 U+0323 LATIN CAPITAL LETTER F + COMBINING DOT BELOW (whispery falsetto)
  "F̰", -- U+0046 U+0330 LATIN CAPITAL LETTER F + COMBINING TILDE BELOW (creaky falsetto)
  "F!", -- U+0046 U+0021 LATIN CAPITAL LETTER F + EXCLAMATION MARK (harsh falsetto)
  "C!", -- U+0043 U+0021 LATIN CAPITAL LETTER C + EXCLAMATION MARK (harsh creak)
  "Ṿ!", -- U+1E7E U+0021 LATIN CAPITAL LETTER V WITH DOT BELOW + EXCLAMATION MARK (harsh whispery voice)
  "V̰!", -- U+0056 U+0330 U+0021 LATIN CAPITAL LETTER V + COMBINING TILDE BELOW + EXCLAMATION MARK (harsh creaky voice)
  "V̰̣", -- U+0056 U+0330 U+0323 LATIN CAPITAL LETTER V + COMBINING TILDE BELOW + COMBINING DOT BELOW (whispery creaky voice)
  "V̰̣!", -- U+0056 U+0330 U+0323 U+0021 LATIN CAPITAL LETTER V + COMBINING TILDE BELOW + COMBINING DOT BELOW + EXCLAMATION MARK (harsh whispery creaky voice)
  "F̰̣", -- U+0046 U+0330 U+0323 LATIN CAPITAL LETTER F + COMBINING TILDE BELOW + COMBINING DOT BELOW (whispery creaky falsetto)
  "F̰̣!", -- U+0046 U+0330 U+0323 U+0021 LATIN CAPITAL LETTER F + COMBINING TILDE BELOW + COMBINING DOT BELOW + EXCLAMATION MARK (harsh whispery creaky falsetto)
  "V͉", -- U+0056 U+0349 LATIN CAPITAL LETTER V + COMBINING LEFT ANGLE BELOW (slack/lax voice)
  "V͈", -- U+0056 U+0348 LATIN CAPITAL LETTER V + COMBINING DOUBLE VERTICAL LINE BELOW (pressed phonation / tight voice)
  "V‼", -- U+0056 U+203C LATIN CAPITAL LETTER V + DOUBLE EXCLAMATION MARK (ventricular phonation)
  "V̬‼", -- U+0056 U+032C U+203C LATIN CAPITAL LETTER V + COMBINING CARON BELOW + DOUBLE EXCLAMATION MARK (diplophonia)
  "Ṿ‼", -- U+1E7E U+203C LATIN CAPITAL LETTER V WITH DOT BELOW + DOUBLE EXCLAMATION MARK (whispery ventricular phonation)
  "V𐞀", -- U+0056 U+10780 LATIN CAPITAL LETTER V + MODIFIER LETTER SMALL CAPITAL AA (aryepiglottic phonation)
  "ꟿ", -- U+A7FF LATIN EPIGRAPHIC LETTER ARCHAIC M (spasmodic dysphonia)
  "И", -- U+0418 CYRILLIC CAPITAL LETTER I (electrolarynx phonation)
  "L̝", -- U+004C U+031D LATIN CAPITAL LETTER L + COMBINING UP TACK BELOW (raised larynx-voice)
  "L̞", -- U+004C U+031E LATIN CAPITAL LETTER L + COMBINING DOWN TACK BELOW (lowered larynx-voice)
  "Vꟹ", -- U+0056 U+A7F9 LATIN CAPITAL LETTER V + MODIFIER LETTER SMALL LIGATURE OE (labialized voice, open rounded)
  "Vʷ", -- U+0056 U+02B7 LATIN CAPITAL LETTER V + MODIFIER LETTER SMALL W (labialized voice, close rounded)
  "V͍", -- U+0056 U+034D LATIN CAPITAL LETTER V + COMBINING LEFT RIGHT ARROW BELOW (spread-lip voice)
  "Vᶹ", -- U+0056 U+1DB9 LATIN CAPITAL LETTER V + MODIFIER LETTER SMALL V WITH HOOK (labio-dentalized voice)
  "V̺", -- U+0056 U+033A LATIN CAPITAL LETTER V + COMBINING INVERTED BRIDGE BELOW (linguo-apicalized voice)
  "V̻", -- U+0056 U+033B LATIN CAPITAL LETTER V + COMBINING SQUARE BELOW (linguo-laminalized voice)
  "V˞", -- U+0056 U+02DE LATIN CAPITAL LETTER V + MODIFIER LETTER RHOTIC HOOK (retroflex voice)
  "V̪", -- U+0056 U+032A LATIN CAPITAL LETTER V + COMBINING BRIDGE BELOW (dentalized voice)
  "V͇", -- U+0056 U+0347 LATIN CAPITAL LETTER V + COMBINING EQUALS SIGN BELOW (alveolarized voice)
  "V͇ʲ", -- U+0056 U+0347 U+02B2 LATIN CAPITAL LETTER V + COMBINING EQUALS SIGN BELOW + MODIFIER LETTER SMALL J (palato-alveolarized voice)
  "Vʲ", -- U+0056 U+02B2 LATIN CAPITAL LETTER V + MODIFIER LETTER SMALL J (palatalized voice)
  "Vˠ", -- U+0056 U+02E0 LATIN CAPITAL LETTER V + MODIFIER LETTER SMALL GAMMA (velarized voice)
  "Vʶ", -- U+0056 U+02B6 LATIN CAPITAL LETTER V + MODIFIER LETTER SMALL CAPITAL INVERTED R (uvularized voice)
  "Vˁ", -- U+0056 U+02C1 LATIN CAPITAL LETTER V + MODIFIER LETTER REVERSED GLOTTAL STOP (pharyngealized voice)
  "V̙ˤ", -- U+0056 U+0319 U+02E4 LATIN CAPITAL LETTER V + COMBINING RIGHT TACK BELOW + MODIFIER LETTER SMALL REVERSED GLOTTAL STOP (laryngo-pharyngealized voice)
  "Vꟸ", -- U+0056 U+A7F8 LATIN CAPITAL LETTER V + MODIFIER LETTER CAPITAL H WITH STROKE (faucalized voice)
  "Ṽ", -- U+1E7C LATIN CAPITAL LETTER V WITH TILDE (nasalized voice)
  "V͊", -- U+0056 U+034A LATIN CAPITAL LETTER V + COMBINING NOT TILDE ABOVE (denasalized voice)
  "J̞", -- U+004A U+031E LATIN CAPITAL LETTER J + COMBINING DOWN TACK BELOW (open-jaw voice)
  "J̝", -- U+004A U+031D LATIN CAPITAL LETTER J + COMBINING UP TACK BELOW (close-jaw voice)
  "J͔", -- U+004A U+0354 LATIN CAPITAL LETTER J + COMBINING LEFT ARROWHEAD BELOW (right offset-jaw voice)
  "J͕", -- U+004A U+0355 LATIN CAPITAL LETTER J + COMBINING RIGHT ARROWHEAD BELOW (left offset-jaw voice)
  "J̟", -- U+004A U+031F LATIN CAPITAL LETTER J + COMBINING PLUS SIGN BELOW (protruded-jaw voice)
  "Θ"] -- U+0398 GREEK CAPITAL LETTER THETA (protruded-tongue voice)

end Silmaril.Formats.Alphabets.Phonetic
