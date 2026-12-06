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

/-- Keyword statements: `let x: i32 = y; x += 1; nop; return x; let z: i64; unreachable; return; }`. -/
def keywordCheck : Bool :=
  let toks : List Token := [.let_, .ident "x", .colon, .ident "i32", .equal, .ident "y", .semi,
    .ident "x", .plusequal, .int "1", .semi, .nop, .semi, .return_, .ident "x", .semi,
    .let_, .ident "z", .colon, .ident "i64", .semi, .unreachable, .semi, .return_, .semi, .rbrace]
  let ts : Array LToken := (toks.zipIdx.map fun (t, k) => (⟨t, ⟨2 * k, 2 * k + 1⟩⟩ : LToken)).toArray
  let g (x : String) : Instr Loc := Convert.mk (.get (Convert.ident x))
  match (Parse.stmtList ts 8).run 0 with
  | .ok ([a, b, c, d, e, f, h], 25) =>
    relocInstr Loc.dummy a ==
      Convert.mk (.let_ [(some (Convert.ident "x"), some .i32)] (some (g "y"))) &&
    relocInstr Loc.dummy b ==
      Convert.mk (.set (Convert.ident "x") (some (Convert.L .add)) (Convert.mk (.int "1"))) &&
    relocInstr Loc.dummy c == Convert.mk .nop &&
    relocInstr Loc.dummy d == Convert.mk (.return_ (some (g "x"))) &&
    relocInstr Loc.dummy e == Convert.mk (.let_ [(some (Convert.ident "z"), some .i64)] none) &&
    relocInstr Loc.dummy f == Convert.mk .unreachable &&
    relocInstr Loc.dummy h == Convert.mk (.return_ none)
  | _ => false

#guard keywordCheck

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.StmtListParse.Tests
