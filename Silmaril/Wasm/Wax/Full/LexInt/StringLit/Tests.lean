module

import Silmaril.Wasm.Wax.Full.LexInt.StringLit.Defs
import Silmaril.Wasm.Wax.Full.Lex.Defs
meta import Silmaril.Wasm.Wax.Full.LexInt.StringLit.Defs
meta import Silmaril.Wasm.Wax.Full.Lex.Defs

/-! # Rendered string literals against the production lexer (executable evidence)

`#guard` runs in the interpreter, not the kernel. These check, on samples, what
`LexInt.StringLit.Thms` proves for every byte list: `Render.stringLit` prints `chunk` per byte
(all 256 bytes), and the production `lex` reads the printed literal back as the bytes, alone and
between other tokens. They are not part of the proof. -/

namespace Silmaril.Wasm.Wax.Full.LexInt.StringLit.Tests

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.LexInt.StringLit

/-- `lex` of the printed literal is `STRING bytes` then `eof`. -/
def readsBack (bytes : List UInt8) : Bool :=
  match lex (Render.stringLit bytes).toUTF8 with
  | .ok ts => ts.toList.map (·.tok) == [.string bytes, .eof]
  | .error _ => false

/-- Every byte value, in order. -/
def allBytes : List UInt8 := (List.range 256).map Nat.toUInt8

#guard allBytes.all fun b => (Render.stringLit [b]).toList == '"' :: chunk b ++ ['"']
#guard (Render.stringLit allBytes).toList == '"' :: body allBytes ++ ['"']
#guard allBytes.all fun b => readsBack [b]
#guard readsBack allBytes
#guard readsBack []
#guard readsBack "run".toUTF8.toList
#guard readsBack "a\"b\\c\n\t\x7f".toUTF8.toList
#guard readsBack "héllo, 世界 🌍".toUTF8.toList
#guard Render.stringLit "é\"".toUTF8.toList == "\"\\xc3\\xa9\\x22\""
-- between other tokens, with a non-space follower
#guard match lex ("f(" ++ Render.stringLit "x\x00é".toUTF8.toList ++ ");").toUTF8 with
  | .ok ts => ts.toList.map (·.tok) ==
      [.ident "f", .lparen, .string "x\x00é".toUTF8.toList, .rparen, .semi, .eof]
  | .error _ => false

end Silmaril.Wasm.Wax.Full.LexInt.StringLit.Tests
