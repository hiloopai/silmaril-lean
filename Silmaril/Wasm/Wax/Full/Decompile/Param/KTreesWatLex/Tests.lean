module

import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesWatLex.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesEncode.Defs
import Silmaril.Formats.SExp.EncodingWatFullLexer
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesWatLex.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesEncode.Defs
meta import Silmaril.Formats.SExp.EncodingWatFullLexer

/-! # Executable regression tests: the production reader on the multi-function text

These `#guard`s run in the interpreter. They are executable evidence on samples, not proofs; the
general statement is `KTreesWatLex.sexpWatFullExec_ktreesWatText`. The production reader reads
`ktreesWatText fs` as `ktreesDoc fs` for:
* the mixed-width call sample;
* a module whose export names need escapes: a quote and a backslash, a tab, non-ASCII text, and
  a control character (hex mode).
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesWatLexTests

meta section

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Formats.SExpEncoding Silmaril.Formats.SExpEncoding.Wat

def reads (fs : List (String × KFn)) : Bool :=
  match sexpWatFullExec? .core3 (ktreesWatText fs) with
  | some t => decide (t = ktreesDoc fs)
  | none => false

def escaped : List (String × KFn) :=
  [("a\"b\\c", ⟨.i32, .call 1 (.param 0) (.lit 7)⟩), ("tab\té名", ⟨.i32, .param 1⟩),
   ("x\x01é", ⟨.i64, .bin .rotr (.param 0) (.lit (BitVec.ofInt 64 (-1)))⟩)]

#guard reads ktreesSample
#guard reads escaped

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesWatLexTests
