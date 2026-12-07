module

import Silmaril.Wasm.Wax.Full.Parse.Defs
public meta import Silmaril.Wasm.Wax.Full.Parse.Defs
public meta import Silmaril.Wasm.Wax.Full.Lex.Defs
public meta import Silmaril.Wasm.Wax.Full.Relocate.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Param.StmtBlockParse.Thms

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.StmtBlockParse.Tests

meta section

open Silmaril.Wasm.Wax.Full

/-- Production `lex`, then production `stmtList`, on a statement run followed by `}`. -/
def stmtsOf (src : String) : Option (List (Instr Loc)) :=
  match lex src.toUTF8 with
  | .error _ => none
  | .ok ts => match (Parse.stmtList ts 20).run 0 with
    | .ok (es, j) => if (ts[j]?.map (·.tok)) == some .rbrace then
        some (es.map (relocInstr Loc.dummy)) else none
    | .error _ => none

def block (es : List (Instr Loc)) : Instr Loc :=
  .mk (.block none { params := [], results := [] } ⟨es, Loc.dummy⟩) Loc.dummy {}

def get (x : String) : Instr Loc := .mk (.get ⟨x, Loc.dummy⟩) Loc.dummy {}

-- A block followed by `;` (`blockSemi`), then a statement.
#guard stmtsOf "do { x_0; }; x_1; }" == some [block [get "x_0"], get "x_1"]
-- A block followed directly by the next statement (`block`, no `;`).
#guard stmtsOf "do { x_0; } x_1; }" == some [block [get "x_0"], get "x_1"]
-- A block as the last item, before `}`.
#guard stmtsOf "x_1; do { }; }" == some [get "x_1", block []]
#guard stmtsOf "x_1; do { } }" == some [get "x_1", block []]

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.StmtBlockParse.Tests
