module

import Silmaril.Wasm.Wax.Full.Parse.Defs
public meta import Silmaril.Wasm.Wax.Full.Parse.Defs
public meta import Silmaril.Wasm.Wax.Full.Lex.Defs
public meta import Silmaril.Wasm.Wax.Full.Relocate.Defs
public meta import Silmaril.Wasm.Wax.Full.Render.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Param.LabelBlockParse.Thms

/-! Executable regression: production `lex` then `blockInstr` reads labelled `do`, `loop` and
typed `if`/`else` blocks to the labelled instruction, stopping before the trailing `;`. A keyword
spelling is accepted as the label name. The production renderer prints the same text back. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.LabelBlockParse.Tests

meta section

open Silmaril.Wasm.Wax.Full

def blockOf (src : String) : Option (Instr Loc × Bool) :=
  match lex src.toUTF8 with
  | .error _ => none
  | .ok ts => match (Parse.blockInstr ts 20).run 0 with
    | .ok (x, j) => some (relocInstr Loc.dummy x, (ts[j]?.map (·.tok)) == some .semi)
    | .error _ => none

def lbl (l : String) : Option Label := some ⟨l, Loc.dummy⟩
def get (x : String) : Instr Loc := .mk (.get ⟨x, Loc.dummy⟩) Loc.dummy {}
def i32T : FuncType := { params := [], results := [.i32] }
def unitT : FuncType := { params := [], results := [] }

def doB (l : String) (bt : FuncType) (es : List (Instr Loc)) : Instr Loc :=
  .mk (.block (lbl l) bt ⟨es, Loc.dummy⟩) Loc.dummy {}
def loopB (l : String) (bt : FuncType) (es : List (Instr Loc)) : Instr Loc :=
  .mk (.loop (lbl l) bt ⟨es, Loc.dummy⟩) Loc.dummy {}
def ifB (l : String) (c : Instr Loc) (a b : List (Instr Loc)) : Instr Loc :=
  .mk (.if_ (lbl l) i32T c ⟨a, Loc.dummy⟩ (some ⟨b, Loc.dummy⟩)) Loc.dummy {}

#guard blockOf "'l: do { x_0; };" == some (doB "l" unitT [get "x_0"], true)
#guard blockOf "'l: do i32 { x_0; };" == some (doB "l" i32T [get "x_0"], true)
#guard blockOf "'l: loop { x_0; };" == some (loopB "l" unitT [get "x_0"], true)
#guard blockOf "'l: loop i32 { x_0; };" == some (loopB "l" i32T [get "x_0"], true)
#guard blockOf "'l: if x_0 => i32 { x_1; } else { x_0; };" ==
  some (ifB "l" (get "x_0") [get "x_1"] [get "x_0"], true)
-- A keyword spelling as the label name (`identOrKeyword?`).
#guard blockOf "'loop: do { x_0; };" == some (doB "loop" unitT [get "x_0"], true)
-- The renderer prints the label prefix that these cursors read.
#guard (Render.expr 0 0 (doB "l" i32T [get "x_0"])).toOption.map (·.startsWith "'l: do i32 {") ==
  some true

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.LabelBlockParse.Tests
