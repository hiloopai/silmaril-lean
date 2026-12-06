module

import Silmaril.Wasm.Wax.Full.Decompile.Param.StmtListParse.Defs
public meta import Silmaril.Wasm.Wax.Full.Decompile.Param.StmtListParse.Defs
public meta import Silmaril.Wasm.Wax.Full.Parse.Defs
public meta import Silmaril.Wasm.Wax.Full.Relocate.Defs
public meta import Silmaril.Wasm.Wax.Full.Decompile.Convert.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Param.StmtListParse.Thms

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.StmtListParse.Tests

meta section

open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Decompile

/-- Production `stmtList` on `x = y; f(x); 5; }`: three statements, stopping before `}`. -/
def stmtsCheck : Bool :=
  let toks : List Token := [.ident "x", .equal, .ident "y", .semi, .ident "f", .lparen,
    .ident "x", .rparen, .semi, .int "5", .semi, .rbrace]
  let ts : Array LToken := (toks.zipIdx.map fun (t, k) => (⟨t, ⟨2 * k, 2 * k + 1⟩⟩ : LToken)).toArray
  let g (x : String) : Instr Loc := Convert.mk (.get (Convert.ident x))
  match (Parse.stmtList ts 8).run 0 with
  | .ok ([a, b, c], 11) =>
    relocInstr Loc.dummy a == Convert.mk (.set (Convert.ident "x") none (g "y")) &&
    relocInstr Loc.dummy b == Convert.mk (.call (g "f") [g "x"]) &&
    relocInstr Loc.dummy c == Convert.mk (.int "5")
  | _ => false

#guard stmtsCheck

/-- An empty body: `}` alone. -/
def emptyCheck : Bool :=
  let ts : Array LToken := #[⟨.rbrace, ⟨0, 1⟩⟩]
  match (Parse.stmtList ts 2).run 0 with
  | .ok ([], 0) => true
  | _ => false

#guard emptyCheck

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.StmtListParse.Tests
