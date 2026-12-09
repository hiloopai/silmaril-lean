module

import Silmaril.Wasm.Wax.Full.LexInt.TextSeq.Thms
public meta import Silmaril.Wasm.Wax.Full.Lex.Defs
public meta import Silmaril.Wasm.Wax.Full.Render.Defs
public meta import Silmaril.Wasm.Wax.Full.LexInt.TextSeq.Defs

/-! Executable check of `lex_join` on adjacent rendered string literals, including bytes that
take the escape branch. -/

namespace Silmaril.Wasm.Wax.Full.LexInt.TextSeq.Tests

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.LexInt

def pieces : List TextPiece :=
  [⟨Render.stringLit [97], [.string [97]]⟩, ⟨Render.stringLit [34, 92, 200], [.string [34, 92, 200]]⟩,
   ⟨Render.stringLit [], [.string []]⟩]

#guard match lex (TextPiece.joinText pieces).toUTF8 with
  | .ok ts => ts.toList.map (·.tok) == TextPiece.joinKinds pieces ++ [.eof]
  | .error _ => false

end Silmaril.Wasm.Wax.Full.LexInt.TextSeq.Tests
