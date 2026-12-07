module

import Silmaril.Wasm.Wax.Full.Decompile.Param.NestWatLex.Thms
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.NestWatLex.Thms

/-! # Executable regression tests: a printed nested body, read by the production lexer

These `#guard`s run in the interpreter. They are executable evidence, not proofs.
* The representative's rendered body lexes, at the end of the input, as `elemToks nestRepToks`.
* Those tokens bracket back to `nestRepToks`.
* A triply nested `i64` body lexes and brackets the same way.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.NestWatLexTests

meta section

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Formats.SExpEncoding Silmaril.Formats.SExpEncoding.Wat
open Silmaril.Formats.SExpEncoding.Wat.Render

/-- The lexer's tokens for a rendered body, at the end of the input. -/
def lexBody (is : List Target.TInstr) : Option (List Tok) :=
  (Wat.renderInstrs is 1).toOption.bind fun s => lexGo .core3 (s.length + 1) s.toList

#guard (lexBody nestRepBody).map reprStr == some (reprStr (elemToks nestRepToks))

#guard (treesGo ((elemToks nestRepToks).length + 1) (elemToks nestRepToks)).map
    (reprStr ·.1) == some (reprStr nestRepToks)

/-- Three nested `i64` value blocks around `local.get $x_1`. -/
def deepBody : List Target.TInstr :=
  [valBlock .i64 [valBlock .i64 [valBlock .i64 ((OpTree.param 1).tcode .i64)]]]

/-- Its tokens. -/
def deepToks : List SExp :=
  let hd := [.atom (.sym "block"), listOf [.atom (.sym "result"), .atom (.sym "i64")]]
  hd ++ hd ++ hd ++ [.atom (.sym "local.get"), .atom (.id "x_1")] ++
    [.atom (.sym "end"), .atom (.sym "end"), .atom (.sym "end")]

#guard (lexBody deepBody).map reprStr == some (reprStr (elemToks deepToks))

#guard (treesGo ((elemToks deepToks).length + 1) (elemToks deepToks)).map (reprStr ·.1) ==
  some (reprStr deepToks)

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.NestWatLexTests
