module

import Silmaril.Wasm.Wax.Full.Decompile.Param.FoldedCursor.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.FoldedCursor.Defs

/-! # Executable regression tests: the production folded cursor

These `#guard`s run in the interpreter. They are executable evidence on fixtures, not proofs; the
general statement is `FoldedCursor.expr_ftrees`. In the context with locals `$x_0`, `$x_1` and
functions `$f_0`, `$f_1`, production `Source.expr?` reads (compared by `repr`):
* the nested fixture;
* the call fixture;
* a sequence of both;
* the call fixture's flat postorder spelling.

Each reads as the same postorder code. A folded call to `$f_2`, outside the function names, is
rejected. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.FoldedCursorTests

meta section

open Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit.Wat Silmaril.Formats.SExpEncoding
open Silmaril.Wasm.Wax.Full.Decompile.Param

def reads (xs : List SExp) (code : List Instr) : Bool :=
  match Source.expr? foldedCtx xs with
  | some e => reprStr e.1 == reprStr code
  | none => false

#guard reads [foldedNested.sexp] foldedNested.code
#guard reads [foldedCall.sexp] foldedCall.code
#guard reads [foldedNested.sexp, foldedCall.sexp] (foldedNested.code ++ foldedCall.code)

-- The flat spelling of the call fixture reads as the same code.
#guard reads [.atom (.sym "local.get"), .atom (.id "x_0"), .atom (.sym "i32.const"),
  .atom (.sym "-3"), .atom (.sym "call"), .atom (.id "f_1"), .atom (.sym "local.get"),
  .atom (.id "x_1"), .atom (.sym "i32.sub")] foldedCall.code

-- A folded call outside the function names is rejected.
#guard (Source.expr? foldedCtx [listOf [.atom (.sym "call"), .atom (.id "f_2")]]).isNone

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.FoldedCursorTests
