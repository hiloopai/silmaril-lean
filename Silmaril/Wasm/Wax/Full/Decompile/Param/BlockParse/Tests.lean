module

import Silmaril.Wasm.Wax.Full.Parse.Defs
public meta import Silmaril.Wasm.Wax.Full.Parse.Defs
public meta import Silmaril.Wasm.Wax.Full.Lex.Defs
public meta import Silmaril.Wasm.Wax.Full.Relocate.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Param.BlockParse.Thms

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.BlockParse.Tests

meta section

open Silmaril.Wasm.Wax.Full

/-- Production `lex`, then production `blockInstr`, on `src`. The result must stop before the
trailing `;`, giving the relocated block. -/
def blockOf (src : String) : Option (Instr Loc × Bool) :=
  match lex src.toUTF8 with
  | .error _ => none
  | .ok ts => match (Parse.blockInstr ts 20).run 0 with
    | .ok (x, j) => some (relocInstr Loc.dummy x, (ts[j]?.map (·.tok)) == some .semi)
    | .error _ => none

def block (es : List (Instr Loc)) : Instr Loc :=
  .mk (.block none { params := [], results := [] } ⟨es, Loc.dummy⟩) Loc.dummy {}

def get (x : String) : Instr Loc := .mk (.get ⟨x, Loc.dummy⟩) Loc.dummy {}

-- The `blockInstr_do_seq` shape: a body of plain statements.
#guard blockOf "do { x_0; x_1; };" == some (block [get "x_0", get "x_1"], true)
-- An empty body.
#guard blockOf "do { };" == some (block [], true)
-- A nested sample. The outer body's `stmtList` result contains a block; this composes through
-- `blockInstr_do` once the `stmtList` block branch is staged.
#guard blockOf "do { do { x_0; }; x_1; };" ==
  some (block [block [get "x_0"], get "x_1"], true)

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.BlockParse.Tests
