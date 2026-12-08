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

## extIPA (representative, version-pinned)

Source for the diacritics: ICPLA, *extIPA Symbols for Disordered Speech* (revised to
2015), `extIPA_2016.pdf`, SHA-256
`6efdcc9230cf9ec7f367f8e39c4626beaab460b81379ab35b85bdf29f3ce1a64`. The 2015 chart
draws several letters with private-use glyphs. Unicode 14.0 encoded them later. The
letter encodings are those given in the Letters table of the English Wikipedia article
*Extensions to the International Phonetic Alphabet*, revision 1387317329. That is a
secondary source, so each code point is only checked against its UCD name.

`extIpaLetters` and `extIpaDiacritics` are **representative**, not the full chart.
They hold the single-code-point letters and diacritics. Composite symbols are left out:
the dentolabial, linguolabial and interdental cells written as a base letter plus a
diacritic, the connected-speech notation (`(.)`, `{f … f}`), and the circled
indeterminate symbols. The 2024 revision, for example the nasal escape
`U+034B` → `U+033E`, is not encoded.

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

/-! ## extIPA -/

/-- extIPA letters with one code point (representative; see the module documentation). -/
def extIpaLetters : Ordered := Ordered.ofList [
  'ʪ', -- U+02AA LATIN SMALL LETTER LS DIGRAPH
  'ʫ', -- U+02AB LATIN SMALL LETTER LZ DIGRAPH
  'ꞎ', -- U+A78E LATIN SMALL LETTER L WITH RETROFLEX HOOK AND BELT
  '𝼅', -- U+1DF05 LATIN SMALL LETTER LEZH WITH RETROFLEX HOOK
  '𝼆', -- U+1DF06 LATIN SMALL LETTER TURNED Y WITH BELT
  '𝼄', -- U+1DF04 LATIN LETTER SMALL CAPITAL L WITH BELT
  'ʩ', -- U+02A9 LATIN SMALL LETTER FENG DIGRAPH
  '𝼀', -- U+1DF00 LATIN SMALL LETTER FENG DIGRAPH WITH TRILL
  '𝼃', -- U+1DF03 LATIN SMALL LETTER REVERSED K
  '𝼁', -- U+1DF01 LATIN SMALL LETTER REVERSED SCRIPT G
  '𝼇', -- U+1DF07 LATIN SMALL LETTER REVERSED ENG
  'ꞯ', -- U+A7AF LATIN LETTER SMALL CAPITAL Q
  '𝼂', -- U+1DF02 LATIN LETTER SMALL CAPITAL TURNED G
  'ʬ', -- U+02AC LATIN LETTER BILABIAL PERCUSSIVE
  'ʭ', -- U+02AD LATIN LETTER BIDENTAL PERCUSSIVE
  '¡'] -- U+00A1 INVERTED EXCLAMATION MARK

/-- extIPA diacritics and marks of the 2015 chart with one code point (representative). -/
def extIpaDiacritics : Ordered := Ordered.ofList [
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
