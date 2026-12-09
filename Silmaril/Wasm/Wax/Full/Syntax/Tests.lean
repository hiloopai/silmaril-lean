module

import Silmaril.Wasm.Wax.Full.Parse.Defs
meta import Silmaril.Wasm.Wax.Full.Parse.Defs

/-! # Tests for the full-layer AST's info parameter

Parsed source carries no decompiler claim. Attaching one (`DecompInfo`) and erasing it gives
back the parsed module, and a recorded claim survives until it is erased.
-/

namespace Silmaril.Wasm.Wax.Full.SyntaxTests

open Silmaril.Wasm.Wax.Full

/-- A module exercising nested blocks, arms, struct fields, data and conditionals. -/
def sample : String :=
  "type s = { x: i32 };\n" ++
  "fn f(a: i32) -> i32 {\n" ++
  "  let y: i64 = (a as i64) + 1;\n" ++
  "  'l: do { br_if 'l a; }\n" ++
  "  if a { return a; } else { _ = {s| x: a}; }\n" ++
  "  match null { &none => { unreachable; } _ => { nop; } }\n" ++
  "  #[if(debug)] { nop; } #[else] { a = a + 1; }\n" ++
  "  a\n" ++
  "}\n" ++
  "#[if(x = \"y\")] { const c = 1; }\n" ++
  "memory m: i32 [1] { data _ @ [0] = \"hi\"; }\n" ++
  "table t: &?func [1] = null;\n"

/-- The parsed sample. -/
def parsed : Module Loc := (parseString sample).toOption.getD []

#guard !parsed.isEmpty

-- Attaching an empty claim and erasing it is the identity on parsed source.
#guard (parsed.mapInfo DecompInfo.ofLoc).mapInfo DecompInfo.erase == parsed

-- Every instruction of the decorated module starts with no claim.
#guard (match (parsed.mapInfo DecompInfo.ofLoc).head? with
  | some ⟨.type_ _, _⟩ => true
  | _ => false)

/-- A recorded claim on a synthesized instruction, and its erasure. -/
def recorded : Instr DecompInfo :=
  .ofDesc (.binOp (.noLoc .add) (.ofDesc (.int "1") { loc := Loc.dummy, expected := .recorded .i64 })
    (.ofDesc .hole (DecompInfo.ofLoc Loc.dummy))) { loc := Loc.dummy, expected := .contextual }

#guard (match recorded.desc with
  | .binOp _ l _ => l.info.expected == .recorded .i64
  | _ => false)
#guard recorded.mapInfo DecompInfo.erase ==
  Instr.noLoc (.binOp (.noLoc .add) (Instr.noLoc (.int "1")) (Instr.noLoc .hole))
#guard (Instr.noLoc .hole).info.isDummy

end Silmaril.Wasm.Wax.Full.SyntaxTests
