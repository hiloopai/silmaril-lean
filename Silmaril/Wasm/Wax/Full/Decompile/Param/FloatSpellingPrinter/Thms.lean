module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.Num.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.FlatLineLex.Defs
public import Silmaril.Wasm.Text.Values
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamFloatSpellingPrinter

/-! # The decompiler's float spelling is one plain WAT word, both widths

These are printer and lexer facts. They have no premise and hold for **any** `t : FloatType` and
**any** `b : BitVec t.width`. Here `spelling t b` is `signedText (floatNeg …) (floatMag …)`, the
same expression as `FloatSpellingReader.spelling`.

* `plainWord_spelling`: the spelling is a nonempty run of WAT `IsIdChar` characters
  (`FlatLineLex.PlainWord`). So Wax's `.plain` printer can emit it as one flat word.
* `spelling_len`: at most 25 characters at either width. For f64 the longest form is
  `-0x1.<13 hex>p+1023`, which is 24.
* `classify_spelling`: the production WAT lexer's `classify` reads it as the symbol atom
  `.sym (spelling t b)`. The spelling never starts with `$`.
* `dollar_free`: no character of the spelling is `$`.

These complement the reader facts in `FloatSpellingReader`: `parseFloat`/`sourceFloat` take exactly
this `.sym` atom. Nothing here concerns a template, elaboration or lowering.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.FloatSpellingPrinter

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Formats.SExpEncoding.Wat

/-- The decompiler's text of the float with bits `b` (as `FloatSpellingReader.spelling`). -/
abbrev spelling (t : FloatType) (b : BitVec t.width) : String :=
  signedText (floatNeg (Text.exponBits t) (Text.signifBits t) b.toNat)
    (floatMag (Text.exponBits t) (Text.signifBits t) b.toNat)

theorem plainWord_spelling (t : FloatType) (b : BitVec t.width) : PlainWord (spelling t b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FloatSpellingPrinter.plainWord_spelling t b

theorem spelling_len (t : FloatType) (b : BitVec t.width) : (spelling t b).length ≤ 25 :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FloatSpellingPrinter.spelling_len t b

theorem classify_spelling (t : FloatType) (b : BitVec t.width) :
    classify (spelling t b).toList = .sym (spelling t b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FloatSpellingPrinter.classify_spelling t b

theorem dollar_free (t : FloatType) (b : BitVec t.width) : '$' ∉ (spelling t b).toList :=
  fun h => (Proofs.Wasm.Wax.Full.Decompile.Param.FloatSpellingPrinter.allW_spelling t b _ h).2 rfl

end Silmaril.Wasm.Wax.Full.Decompile.Param.FloatSpellingPrinter
