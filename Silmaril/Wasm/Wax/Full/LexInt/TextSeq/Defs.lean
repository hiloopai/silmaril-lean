module

public import Silmaril.Wasm.Wax.Full.LexInt.RunSeg.Defs

@[expose] public section

/-! # Context-free text segments of a production lexer run

`TextSeg text ks` says that the production lexer reads `text` to tokens of kinds `ks` wherever
`text` occurs, whatever scalars come before and after it. A `TextPiece` pairs a text with its
kinds. `TextSeq.Thms` composes pieces, so a lexer theorem for a concatenation of field texts
follows from one `TextSeg` per field kind.
-/

namespace Silmaril.Wasm.Wax.Full.LexInt

open Silmaril.Wasm.Wax.Full

/-- **A context-free lexer segment.** In every source whose scalars are `pre ++ text ++ rest`,
some number of `Lex.run` steps from `pre.length` reach the end of `text` and push tokens of kinds
`ks`. -/
def TextSeg (text : String) (ks : List Token) : Prop :=
  ∀ (src : LexSource) (pre rest : List Char), src.chars.toList = pre ++ text.toList ++ rest →
    ∃ n, RunSeg src pre.length (pre.length + text.length) n ks

/-- A text and the token kinds it lexes to. -/
structure TextPiece where
  text : String
  kinds : List Token

/-- The concatenated text of a list of pieces. -/
def TextPiece.joinText (ps : List TextPiece) : String := String.join (ps.map TextPiece.text)

/-- The concatenated kinds of a list of pieces. -/
def TextPiece.joinKinds (ps : List TextPiece) : List Token := ps.flatMap TextPiece.kinds

end Silmaril.Wasm.Wax.Full.LexInt
