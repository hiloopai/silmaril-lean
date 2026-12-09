module

import Silmaril.Wasm.Wax.Full.Decompile.Param.FieldSeqParse.Thms
public meta import Silmaril.Wasm.Wax.Full.Parse.Defs
public meta import Silmaril.Wasm.Wax.Full.Lex.Defs
public meta import Silmaril.Wasm.Wax.Full.Relocate.Defs
public meta import Silmaril.Wasm.Wax.Full.Decompile.Param.FieldSeqParse.Defs

/-! Executable checks: production `lex` of a mixed source text gives the token kinds of the
segment list, and production `parseString` reads it to the segment targets up to locations. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.FieldSeqParse.Tests

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldSeqParse

def mixSrc : String :=
  "let g_0: f64 = -1.5;\n#[export = \"a\"]\nfn f_0: t_0() -> i32 { 7; }\nconst g_1: f64 = 2.0;\n"

def mixSegs : List FieldSeg :=
  [f64GlobalSeg true "g_0" true "1.5", constFnSeg 0 "a" 7, f64GlobalSeg false "g_1" false "2.0"]

#guard match lex mixSrc.toUTF8 with
  | .ok ts => ts.toList.map (·.tok) == segsToks mixSegs ++ [.eof]
  | .error _ => false

#guard match parseString mixSrc with
  | .ok p => relocModule Loc.dummy p == mixSegs.map FieldSeg.target
  | .error _ => false

end Silmaril.Wasm.Wax.Full.Decompile.Param.FieldSeqParse.Tests
