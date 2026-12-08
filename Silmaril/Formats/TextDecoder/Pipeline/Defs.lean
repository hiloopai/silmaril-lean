module

public import Silmaril.Formats.TextDecoder.String.Defs
public import Silmaril.Encoding.Unicode

/-!
# End-to-end text pipelines

Character decoders become sequence-to-text decoders: decode each symbol to a
character, turn the character into a one-character text, and concatenate.

* **Total.** `charsToText : CharDecoder ⥤ ListHomDecoder String` is
  `Decoder.post String.singleton ⋙ concatHomFunctor String`.  The encoding
  analogue `charsToUtf8 : CharDecoder ⥤ ListHomDecoder ByteString` uses the
  per-character UTF-8 bytes `utf8Char c = String.utf8EncodeChar c` instead of
  `String.singleton`.
* **Partial.** `concatOpt d` decodes a sequence with a partial decoder
  `d : α → Option τ` into any monoid `τ`: it fails exactly when some symbol is
  rejected (rejection propagates) and otherwise concatenates.
  `partialCharsToText : PCharDecoder ⥤ ListDecoder (Option String)` is
  `Decoder.post (Option.map String.singleton) ⋙ concatOptFunctor String`.  It
  is natural for **strict** renamings (the functor laws hold on the nose).  It
  is **not** natural for lax renamings: a lax renaming may send a rejected
  symbol to an accepted one, which turns a failing sequence into a succeeding
  one.  For lax renamings one only gets graph extension
  (`concatOpt_extends_of_lax` in `Thms`), so there is no functor out of
  `LaxCharDecoder` with equalities.
-/

@[expose] public section

namespace Silmaril.Formats.TextDecoder

variable {α τ : Type}

/-- Decode every symbol and concatenate; fail if any symbol is rejected. -/
def concatOpt [Monoid τ] (d : α → Option τ) : List α → Option τ
  | [] => some 1
  | a :: l => (d a).bind fun x => (concatOpt d l).map (x * ·)

/-- The UTF-8 bytes of one character, as a byte string. -/
def utf8Char (c : Char) : ByteString := FreeMonoid.ofList (String.utf8EncodeChar c)

end Silmaril.Formats.TextDecoder
