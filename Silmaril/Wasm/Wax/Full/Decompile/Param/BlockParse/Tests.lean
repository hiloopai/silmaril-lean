module

import Silmaril.Wasm.Wax.Full.Parse.Defs
public meta import Silmaril.Wasm.Wax.Full.Parse.Defs
public meta import Silmaril.Wasm.Wax.Full.Lex.Defs
public meta import Silmaril.Wasm.Wax.Full.Relocate.Defs
public meta import Silmaril.Wasm.Wax.Full.Render.Defs
public meta import Silmaril.Wasm.Wax.Full.Decompile.Param.ETrees.Defs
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

def loopB (bt : FuncType) (es : List (Instr Loc)) : Instr Loc :=
  .mk (.loop none bt ⟨es, Loc.dummy⟩) Loc.dummy {}

def ifNo (c : Instr Loc) (es : List (Instr Loc)) : Instr Loc :=
  .mk (.if_ none { params := [], results := [] } c ⟨es, Loc.dummy⟩ none) Loc.dummy {}

-- `loop { … }` and `loop T { … }`.
#guard blockOf "loop { x_0; };" == some (loopB { params := [], results := [] } [get "x_0"], true)
#guard blockOf "loop i32 { x_0; };" ==
  some (loopB { params := [], results := [.i32] } [get "x_0"], true)
-- `if c { a }` without `else`, before `;` and before another statement.
#guard blockOf "if x_0 { x_1; };" == some (ifNo (get "x_0") [get "x_1"], true)
#guard (blockOf "if x_0 { x_1; } x_2;").map (·.1) == some (ifNo (get "x_0") [get "x_1"])
-- At end of input: production `lex` ends every token array with `.eof`, so the follower is `.eof`,
-- which is not `else`. `blockInstr_if_noelse` covers this case with `u = .eof`.
#guard match lex "if x_0 { x_1; }".toUTF8 with
  | .ok ts => match (Parse.blockInstr ts 20).run 0 with
    | .ok (x, j) => relocInstr Loc.dummy x == ifNo (get "x_0") [get "x_1"] &&
        (ts[j]?.map (·.tok)) == some .eof
    | .error _ => false
  | .error _ => false
-- With `else` after `}`, production reads a two-armed `if`, hence the follower condition.
#guard (blockOf "if x_0 { x_1; } else { x_2; };").map (·.1) !=
  some (ifNo (get "x_0") [get "x_1"])

-- The decompiler's own spelling of `ETree.block`. Production render prints `do i32 { … }`;
-- production `lex` and `blockInstr` read it back, up to locations.
def etreeBlock (e : Decompile.Param.ETree) : Bool :=
  let x := e.pw.2
  match Render.expr 0 Render.pStmt x with
  | .error _ => false
  | .ok s => blockOf (s ++ ";") == some (relocInstr Loc.dummy x, true)

#guard etreeBlock (.block (.int .i32) (.int .i32 5#32))
#guard etreeBlock (.block (.int .i64) (.local 0))
#guard etreeBlock (.block (.float .f64) (.flt .f64 0x3FF8000000000000#64))

-- The decompiler's own spelling of `ETree.ite`, `if c => T { a } else { b }`, read back the same
-- way. This includes conditions that are operator trees.
#guard etreeBlock (.ite (.int .i32) (.local 0) (.int .i32 1#32) (.int .i32 2#32))
#guard etreeBlock (.ite (.int .i64) (.local 1) (.local 0) (.int .i64 7#64))
#guard etreeBlock (.ite (.int .i32) (.bin .i32 .add (.local 0) (.local 1)) (.local 0) (.local 1))

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.BlockParse.Tests
