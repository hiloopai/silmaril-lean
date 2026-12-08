module

public import Silmaril.Formats.Alphabets.Core.Defs

/-!
# Japanese kana

Kana are syllabaries, not alphabets. The catalog gives them as ordered inventories of
Unicode scalar values.

| alphabet | content | source |
|----------|---------|--------|
| `hiraganaLetters` | U+3041–U+3096 (86 letters, small kana included) | Unicode 17.0 Hiragana |
| `hiraganaMarks` | U+3099–U+309F (combining and spacing sound marks, iteration marks, `ゟ`) | same |
| `katakanaLetters` | U+30A1–U+30FA (90 letters) | Unicode 17.0 Katakana block |
| `katakanaMarks` | U+30A0, U+30FB–U+30FF (`゠ ・ ー ヽ ヾ ヿ`) | same |
| `gojuon` | the 46 basic modern hiragana in gojūon order | traditional order |
| `gojuonHistorical` | `gojuon` with the obsolete `ゐ ゑ` in the wa row | same |
| `iroha` | the 47 kana of the *Iroha* poem, in poem order | the classical poem |
| `gojuonKatakana` | `gojuon` shifted to katakana | `toKatakana` |
| `halfwidthKatakana` | U+FF65–U+FF9F (59 halfwidth katakana, marks included) | Unicode 17.0 Halfwidth and Fullwidth Forms |
| `halfwidthWide` | the `<narrow>` decomposition of each, in the same order | UCD 17.0.0 `UnicodeData.txt` field 5 |

U+3040, U+3097 and U+3098 are unassigned. The block ranges therefore list only assigned
code points.

Ambiguities. Voiced kana have two spellings. `が` is U+304C, and `か` followed by
the combining voiced sound mark is U+304B U+3099. They are canonically equivalent, and
this catalog does not normalize. The prolonged sound mark `ー` belongs to the Katakana
block but is also used with hiragana. The gojūon and iroha orders are conventions with
no single normative specification. Both are given, and `Thms` proves they list the same
kana.

Halfwidth katakana (U+FF65–U+FF9F) have no precomposed voiced forms. `ｶﾞ` is `ｶ`
followed by the spacing halfwidth voiced mark U+FF9E. Its `<narrow>` decomposition is the
*combining* mark U+3099, so `widen` turns `ｶﾞ` into `カ` U+3099, which is canonically
equivalent to `ガ`. The halfwidth CJK punctuation U+FF61–U+FF64 (`｡ ｢ ｣ ､`) is
punctuation and is left out.
-/

@[expose] public section

namespace Silmaril.Formats.Alphabets.Japanese

/-- The assigned hiragana letters U+3041–U+3096. -/
def hiraganaLetters : Ordered := Ordered.codeRange 0x3041 86

/-- U+3099–U+309F: combining and spacing (semi-)voiced sound marks, iteration marks and
the digraph `ゟ`. -/
def hiraganaMarks : Ordered := Ordered.codeRange 0x3099 7

/-- The katakana letters U+30A1–U+30FA. -/
def katakanaLetters : Ordered := Ordered.codeRange 0x30A1 90

/-- U+30A0 and U+30FB–U+30FF: double hyphen, middle dot, prolonged sound mark, iteration
marks and the digraph `ヿ`. -/
def katakanaMarks : Ordered := (Ordered.codeRange 0x30A0 1).append (Ordered.codeRange 0x30FB 5)

/-- Hiragana letters map to katakana by adding `0x60`. Other characters are unchanged. -/
def toKatakana (c : Char) : Char :=
  if 0x3041 ≤ c.toNat ∧ c.toNat ≤ 0x3096 then Char.ofNat (c.toNat + 0x60) else c

/-- The 46 basic modern hiragana in gojūon order (a i u e o, ka ki …, wa wo, n). -/
def gojuon : Ordered := Ordered.ofList [
  'あ', -- U+3042 HIRAGANA LETTER A
  'い', -- U+3044 HIRAGANA LETTER I
  'う', -- U+3046 HIRAGANA LETTER U
  'え', -- U+3048 HIRAGANA LETTER E
  'お', -- U+304A HIRAGANA LETTER O
  'か', -- U+304B HIRAGANA LETTER KA
  'き', -- U+304D HIRAGANA LETTER KI
  'く', -- U+304F HIRAGANA LETTER KU
  'け', -- U+3051 HIRAGANA LETTER KE
  'こ', -- U+3053 HIRAGANA LETTER KO
  'さ', -- U+3055 HIRAGANA LETTER SA
  'し', -- U+3057 HIRAGANA LETTER SI
  'す', -- U+3059 HIRAGANA LETTER SU
  'せ', -- U+305B HIRAGANA LETTER SE
  'そ', -- U+305D HIRAGANA LETTER SO
  'た', -- U+305F HIRAGANA LETTER TA
  'ち', -- U+3061 HIRAGANA LETTER TI
  'つ', -- U+3064 HIRAGANA LETTER TU
  'て', -- U+3066 HIRAGANA LETTER TE
  'と', -- U+3068 HIRAGANA LETTER TO
  'な', -- U+306A HIRAGANA LETTER NA
  'に', -- U+306B HIRAGANA LETTER NI
  'ぬ', -- U+306C HIRAGANA LETTER NU
  'ね', -- U+306D HIRAGANA LETTER NE
  'の', -- U+306E HIRAGANA LETTER NO
  'は', -- U+306F HIRAGANA LETTER HA
  'ひ', -- U+3072 HIRAGANA LETTER HI
  'ふ', -- U+3075 HIRAGANA LETTER HU
  'へ', -- U+3078 HIRAGANA LETTER HE
  'ほ', -- U+307B HIRAGANA LETTER HO
  'ま', -- U+307E HIRAGANA LETTER MA
  'み', -- U+307F HIRAGANA LETTER MI
  'む', -- U+3080 HIRAGANA LETTER MU
  'め', -- U+3081 HIRAGANA LETTER ME
  'も', -- U+3082 HIRAGANA LETTER MO
  'や', -- U+3084 HIRAGANA LETTER YA
  'ゆ', -- U+3086 HIRAGANA LETTER YU
  'よ', -- U+3088 HIRAGANA LETTER YO
  'ら', -- U+3089 HIRAGANA LETTER RA
  'り', -- U+308A HIRAGANA LETTER RI
  'る', -- U+308B HIRAGANA LETTER RU
  'れ', -- U+308C HIRAGANA LETTER RE
  'ろ', -- U+308D HIRAGANA LETTER RO
  'わ', -- U+308F HIRAGANA LETTER WA
  'を', -- U+3092 HIRAGANA LETTER WO
  'ん'] -- U+3093 HIRAGANA LETTER N

/-- Gojūon with the obsolete `ゐ` (wi) and `ゑ` (we) in the wa row: 48 kana. -/
def gojuonHistorical : Ordered :=
  Ordered.ofList ((gojuon.symbols.take 44) ++ ['ゐ', 'ゑ'] ++ (gojuon.symbols.drop 44))

/-- The *Iroha* poem: each of the 47 historical kana except `ん` once, in poem order. -/
def iroha : Ordered := Ordered.ofList [
  'い', -- U+3044 HIRAGANA LETTER I
  'ろ', -- U+308D HIRAGANA LETTER RO
  'は', -- U+306F HIRAGANA LETTER HA
  'に', -- U+306B HIRAGANA LETTER NI
  'ほ', -- U+307B HIRAGANA LETTER HO
  'へ', -- U+3078 HIRAGANA LETTER HE
  'と', -- U+3068 HIRAGANA LETTER TO
  'ち', -- U+3061 HIRAGANA LETTER TI
  'り', -- U+308A HIRAGANA LETTER RI
  'ぬ', -- U+306C HIRAGANA LETTER NU
  'る', -- U+308B HIRAGANA LETTER RU
  'を', -- U+3092 HIRAGANA LETTER WO
  'わ', -- U+308F HIRAGANA LETTER WA
  'か', -- U+304B HIRAGANA LETTER KA
  'よ', -- U+3088 HIRAGANA LETTER YO
  'た', -- U+305F HIRAGANA LETTER TA
  'れ', -- U+308C HIRAGANA LETTER RE
  'そ', -- U+305D HIRAGANA LETTER SO
  'つ', -- U+3064 HIRAGANA LETTER TU
  'ね', -- U+306D HIRAGANA LETTER NE
  'な', -- U+306A HIRAGANA LETTER NA
  'ら', -- U+3089 HIRAGANA LETTER RA
  'む', -- U+3080 HIRAGANA LETTER MU
  'う', -- U+3046 HIRAGANA LETTER U
  'ゐ', -- U+3090 HIRAGANA LETTER WI
  'の', -- U+306E HIRAGANA LETTER NO
  'お', -- U+304A HIRAGANA LETTER O
  'く', -- U+304F HIRAGANA LETTER KU
  'や', -- U+3084 HIRAGANA LETTER YA
  'ま', -- U+307E HIRAGANA LETTER MA
  'け', -- U+3051 HIRAGANA LETTER KE
  'ふ', -- U+3075 HIRAGANA LETTER HU
  'こ', -- U+3053 HIRAGANA LETTER KO
  'え', -- U+3048 HIRAGANA LETTER E
  'て', -- U+3066 HIRAGANA LETTER TE
  'あ', -- U+3042 HIRAGANA LETTER A
  'さ', -- U+3055 HIRAGANA LETTER SA
  'き', -- U+304D HIRAGANA LETTER KI
  'ゆ', -- U+3086 HIRAGANA LETTER YU
  'め', -- U+3081 HIRAGANA LETTER ME
  'み', -- U+307F HIRAGANA LETTER MI
  'し', -- U+3057 HIRAGANA LETTER SI
  'ゑ', -- U+3091 HIRAGANA LETTER WE
  'ひ', -- U+3072 HIRAGANA LETTER HI
  'も', -- U+3082 HIRAGANA LETTER MO
  'せ', -- U+305B HIRAGANA LETTER SE
  'す'] -- U+3059 HIRAGANA LETTER SU

/-- The basic modern katakana in gojūon order. -/
def gojuonKatakana : Ordered := gojuon.map toKatakana

/-- The halfwidth katakana U+FF65–U+FF9F, in code-point order. -/
def halfwidthKatakana : Ordered := Ordered.codeRange 0xFF65 59

/-- The `<narrow>` compatibility decomposition of each halfwidth katakana, in the same
order (UCD 17.0.0). -/
def halfwidthWide : Ordered := Ordered.ofList [
  '・', -- U+30FB KATAKANA MIDDLE DOT (from U+FF65)
  'ヲ', -- U+30F2 KATAKANA LETTER WO (from U+FF66)
  'ァ', -- U+30A1 KATAKANA LETTER SMALL A (from U+FF67)
  'ィ', -- U+30A3 KATAKANA LETTER SMALL I (from U+FF68)
  'ゥ', -- U+30A5 KATAKANA LETTER SMALL U (from U+FF69)
  'ェ', -- U+30A7 KATAKANA LETTER SMALL E (from U+FF6A)
  'ォ', -- U+30A9 KATAKANA LETTER SMALL O (from U+FF6B)
  'ャ', -- U+30E3 KATAKANA LETTER SMALL YA (from U+FF6C)
  'ュ', -- U+30E5 KATAKANA LETTER SMALL YU (from U+FF6D)
  'ョ', -- U+30E7 KATAKANA LETTER SMALL YO (from U+FF6E)
  'ッ', -- U+30C3 KATAKANA LETTER SMALL TU (from U+FF6F)
  'ー', -- U+30FC KATAKANA-HIRAGANA PROLONGED SOUND MARK (from U+FF70)
  'ア', -- U+30A2 KATAKANA LETTER A (from U+FF71)
  'イ', -- U+30A4 KATAKANA LETTER I (from U+FF72)
  'ウ', -- U+30A6 KATAKANA LETTER U (from U+FF73)
  'エ', -- U+30A8 KATAKANA LETTER E (from U+FF74)
  'オ', -- U+30AA KATAKANA LETTER O (from U+FF75)
  'カ', -- U+30AB KATAKANA LETTER KA (from U+FF76)
  'キ', -- U+30AD KATAKANA LETTER KI (from U+FF77)
  'ク', -- U+30AF KATAKANA LETTER KU (from U+FF78)
  'ケ', -- U+30B1 KATAKANA LETTER KE (from U+FF79)
  'コ', -- U+30B3 KATAKANA LETTER KO (from U+FF7A)
  'サ', -- U+30B5 KATAKANA LETTER SA (from U+FF7B)
  'シ', -- U+30B7 KATAKANA LETTER SI (from U+FF7C)
  'ス', -- U+30B9 KATAKANA LETTER SU (from U+FF7D)
  'セ', -- U+30BB KATAKANA LETTER SE (from U+FF7E)
  'ソ', -- U+30BD KATAKANA LETTER SO (from U+FF7F)
  'タ', -- U+30BF KATAKANA LETTER TA (from U+FF80)
  'チ', -- U+30C1 KATAKANA LETTER TI (from U+FF81)
  'ツ', -- U+30C4 KATAKANA LETTER TU (from U+FF82)
  'テ', -- U+30C6 KATAKANA LETTER TE (from U+FF83)
  'ト', -- U+30C8 KATAKANA LETTER TO (from U+FF84)
  'ナ', -- U+30CA KATAKANA LETTER NA (from U+FF85)
  'ニ', -- U+30CB KATAKANA LETTER NI (from U+FF86)
  'ヌ', -- U+30CC KATAKANA LETTER NU (from U+FF87)
  'ネ', -- U+30CD KATAKANA LETTER NE (from U+FF88)
  'ノ', -- U+30CE KATAKANA LETTER NO (from U+FF89)
  'ハ', -- U+30CF KATAKANA LETTER HA (from U+FF8A)
  'ヒ', -- U+30D2 KATAKANA LETTER HI (from U+FF8B)
  'フ', -- U+30D5 KATAKANA LETTER HU (from U+FF8C)
  'ヘ', -- U+30D8 KATAKANA LETTER HE (from U+FF8D)
  'ホ', -- U+30DB KATAKANA LETTER HO (from U+FF8E)
  'マ', -- U+30DE KATAKANA LETTER MA (from U+FF8F)
  'ミ', -- U+30DF KATAKANA LETTER MI (from U+FF90)
  'ム', -- U+30E0 KATAKANA LETTER MU (from U+FF91)
  'メ', -- U+30E1 KATAKANA LETTER ME (from U+FF92)
  'モ', -- U+30E2 KATAKANA LETTER MO (from U+FF93)
  'ヤ', -- U+30E4 KATAKANA LETTER YA (from U+FF94)
  'ユ', -- U+30E6 KATAKANA LETTER YU (from U+FF95)
  'ヨ', -- U+30E8 KATAKANA LETTER YO (from U+FF96)
  'ラ', -- U+30E9 KATAKANA LETTER RA (from U+FF97)
  'リ', -- U+30EA KATAKANA LETTER RI (from U+FF98)
  'ル', -- U+30EB KATAKANA LETTER RU (from U+FF99)
  'レ', -- U+30EC KATAKANA LETTER RE (from U+FF9A)
  'ロ', -- U+30ED KATAKANA LETTER RO (from U+FF9B)
  'ワ', -- U+30EF KATAKANA LETTER WA (from U+FF9C)
  'ン', -- U+30F3 KATAKANA LETTER N (from U+FF9D)
  '\u3099', -- U+3099 COMBINING KATAKANA-HIRAGANA VOICED SOUND MARK (from U+FF9E)
  '\u309A'] -- U+309A COMBINING KATAKANA-HIRAGANA SEMI-VOICED SOUND MARK (from U+FF9F)

/-- Replace a halfwidth katakana by its `<narrow>` decomposition. Other characters are
unchanged. -/
def widen (c : Char) : Char :=
  match halfwidthKatakana.index? c with
  | some i => halfwidthWide.symbols.getD i.val c
  | none => c

end Silmaril.Formats.Alphabets.Japanese
