module

public import Silmaril.Languages.Starlark.FloatText.Defs
public import Silmaril.Languages.Starlark.IntegerText.Operational.Defs

public section

namespace Silmaril.Languages.Starlark.FloatText

open IntegerText (digitCode DigitsValue splitSign signed)

inductive NormalizesDigits (base : Nat) : Bool → List Char → List Char → Prop where
  | nil (previous) : NormalizesDigits base previous [] []
  | digit {previous c rest digits} : c ≠ '_' → digitCode c < base →
      NormalizesDigits base true rest digits → NormalizesDigits base previous (c :: rest) (c :: digits)
  | separator {c rest digits} : c ≠ '_' → digitCode c < base →
      NormalizesDigits base true rest digits → NormalizesDigits base true ('_' :: c :: rest) (c :: digits)

inductive ReadsMantissa (radix : Radix) (chars : List Char) : Nat → Nat → Prop where
  | digits {whole fraction coefficient} :
      NormalizesDigits radix.digitBase (decide (radix = .hexadecimal)) (mantissaParts chars).1 whole →
      NormalizesDigits radix.digitBase false (mantissaParts chars).2 fraction →
      whole ++ fraction ≠ [] → DigitsValue radix.digitBase (whole ++ fraction) coefficient →
      ReadsMantissa radix chars coefficient fraction.length

inductive ReadsExponent : Radix → Option (List Char) → Int → Prop where
  | omitted : ReadsExponent .decimal none 0
  | written {radix chars digits n} : NormalizesDigits 10 false (splitSign chars).2 digits →
      digits ≠ [] → DigitsValue 10 digits n →
      ReadsExponent radix (some chars) (signed (splitSign chars).1 n)

inductive ReadsNumeral (negative : Bool) (radix : Radix) (chars : List Char) : Finite → Prop where
  | parts {coefficient places exponent} :
      ReadsMantissa radix (beforeMark radix.exponentMark chars).1 coefficient places →
      ReadsExponent radix (beforeMark radix.exponentMark chars).2 exponent →
      ReadsNumeral negative radix chars (fromParts negative radix coefficient places exponent)

inductive ReadsToken (chars : List Char) : Token → Prop where
  | special {token} : special (splitSign chars).1 (splitSign chars).2 = some token → ReadsToken chars token
  | numeral {value} : special (splitSign chars).1 (splitSign chars).2 = none →
      ReadsNumeral (splitSign chars).1 (radixParts (splitSign chars).2).1
        (radixParts (splitSign chars).2).2 value → ReadsToken chars (.finite value)

end Silmaril.Languages.Starlark.FloatText
