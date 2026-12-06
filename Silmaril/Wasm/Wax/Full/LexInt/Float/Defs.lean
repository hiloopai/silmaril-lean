module

public import Silmaril.Wasm.Wax.Full.LexInt.Defs

@[expose] public section

/-! # Float literal spellings for the lexer lane

These conditions describe the float magnitudes the decompiler prints (`Convert.floatMagnitude`),
as the scanner lemmas of `LexInt.Float.Thms` consume them:

* `HexRun hs`: a non-empty run of hexadecimal digits (`Lex.isHexDigit`);
* `HexStop c`: a scalar that ends a hexadecimal digit run: not a hex digit and not `_`;
* `FloatStop c`: a scalar that ends every emitted magnitude;
* `floatMagTok mag`: the expected token kind of a magnitude.
-/

namespace Silmaril.Wasm.Wax.Full.LexInt

open Silmaril.Wasm.Wax.Full

/-- A non-empty run of hexadecimal digits. -/
def HexRun (hs : List Char) : Prop := hs ≠ [] ∧ ∀ d ∈ hs, Lex.isHexDigit d = true

/-- A scalar that ends a hexadecimal digit run. -/
def HexStop (c : Char) : Prop := Lex.isHexDigit c = false ∧ c ≠ '_'

instance (c : Char) : Decidable (HexStop c) := inferInstanceAs (Decidable (_ ∧ _))

/-- A scalar that ends every emitted float magnitude: it ends a decimal exponent (`IntStop`), a
hexadecimal payload (`HexStop`) and the keyword `inf` (not an identifier character). A space,
`;` and `)` all qualify. -/
def FloatStop (c : Char) : Prop :=
  IntStop c ∧ HexStop c ∧ Lex.idCont c = false

instance (c : Char) : Decidable (FloatStop c) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- The token kind of an emitted float magnitude: the keyword `.inf` for `inf`, otherwise one
`.float` token with the magnitude's exact spelling. -/
def floatMagTok (mag : String) : Token := if mag = "inf" then .inf else .float mag

/-- The shape of an emitted finite hexadecimal float: `0x`, a hexadecimal run `H`, an optional
`.` and hexadecimal fraction `F`, `p`, a sign and a decimal exponent `E`. -/
structure HexShape (H F E : List Char) (sg : Char) : Prop where
  head : HexRun H
  frac : F = [] ∨ ∃ fr, F = '.' :: fr ∧ HexRun fr
  sign : sg = '+' ∨ sg = '-'
  exp : DecRun E

/-- The text of the shape. -/
abbrev hexText (H F E : List Char) (sg : Char) : List Char :=
  '0' :: 'x' :: (H ++ F ++ 'p' :: sg :: E)

end Silmaril.Wasm.Wax.Full.LexInt
