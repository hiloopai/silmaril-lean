module

import Silmaril.Wasm.Wax.Full.Decompile.Param.ManyParse.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Param.ManyRender.Defs
import Silmaril.Wasm.Wax.Full.Parse.Defs
import Silmaril.Wasm.Wax.Full.Relocate.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.ManyParse.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.ManyRender.Defs
meta import Silmaril.Wasm.Wax.Full.Parse.Defs
meta import Silmaril.Wasm.Wax.Full.Relocate.Defs

/-! # Executable regression tests: token kinds and parse-back of the list template

These `#guard`s run in the interpreter. They are not proofs. For small lists they check:

* production `lex` of `manyConstText fs` yields exactly the kinds `manyKinds fs`. This is the
  format the lexer-lane theorem targets;
* production `parseTokens` of that token array is `manyConstAst fs` up to locations.

The export names include a quote, a backslash and a non-ASCII character. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.ManyParseTests

meta section

open Silmaril.Wasm.Wax.Full

def kinds (fs : List (String × BitVec 32)) : Option (List Token) :=
  match lex (manyConstText fs).toUTF8 with
  | .ok ts => some (ts.toList.map (·.tok))
  | .error _ => none

def parsedBack (fs : List (String × BitVec 32)) : Bool :=
  match lex (manyConstText fs).toUTF8 with
  | .ok ts =>
    match parseTokens ts with
    | .ok p => relocModule Loc.dummy p == manyConstAst fs
    | .error _ => false
  | .error _ => false

def sample : List (String × BitVec 32) :=
  [("x", 1#32), ("y", BitVec.ofInt 32 (-2)), ("q\"x", 0#32), ("a\\b", 5#32), ("é", 9#32)]

#guard kinds [] == some (manyKinds [])
#guard kinds sample == some (manyKinds sample)
#guard parsedBack []
#guard parsedBack sample
#guard parsedBack [("run", BitVec.ofInt 32 (-2147483648)), ("max", 2147483647#32)]

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.ManyParseTests
