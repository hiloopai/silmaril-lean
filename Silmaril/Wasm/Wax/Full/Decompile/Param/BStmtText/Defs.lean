module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.BStmtParse.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CallModuleParse.Defs
public import Silmaril.Wasm.Wax.Full.LexInt.OpTree.Defs
public import Silmaril.Wasm.Wax.Full.LexInt.OpTreeModule.Defs

@[expose] public section

/-! # Generated supported statements, and their rendered text

`BStmt` (`BStmtParse`) allows any `String` name, and the renderer prints names verbatim, so not
every `BStmt` survives lexing (`return let;`, `return a b;`). `GStmt` is a generated supported
subfamily. It is not a claim about everything the decompiler produces:
* locals are `x_k` (`Convert.localName k`);
* calls are flat generated calls (`FlatCall`, `f_j(x_k, …)`).

`GStmt.toB` maps it into `BStmt`.

`GStmt.text t s` is the printed statement without its `;`. `gBody t s ss` is the printed body
of the non-empty statement list `s :: ss`: statements joined by `;\n    `. `gModText t s ss` is
the whole printed two-parameter module.

Exact token equality (the lexer reads this text as `bodyKinds`) is a different claim from name
resolution. Nothing here checks that a name is declared.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.LexInt

/-- A supported statement with generated names. -/
inductive GStmt where
  | call (c : FlatCall)
  | letTree (k : Nat) (e : OpTree)
  | setTree (k : Nat) (e : OpTree)
  | retTree (e : OpTree)
  | retName (k : Nat)
  | tree (e : OpTree)

/-- The `BStmt` of a generated statement. -/
def GStmt.toB : GStmt → BStmt
  | .call c => .call (genSpec c)
  | .letTree k e => .letTree (Convert.localName k) e
  | .setTree k e => .setTree (Convert.localName k) e
  | .retTree e => .retTree e
  | .retName k => .retName (Convert.localName k)
  | .tree e => .tree e

/-- The printed statement at integer type `t`, without its `;`. -/
def GStmt.text (t : Silmaril.Wasm.IntType) : GStmt → List Char
  | .call c => (flatCall c).text
  | .letTree k e => "let ".toList ++ (Convert.localName k).toList ++ ": ".toList ++
      (tyName t).toList ++ " = ".toList ++ opText 2 e
  | .setTree k e => (Convert.localName k).toList ++ " = ".toList ++ opText 2 e
  | .retTree e => "return ".toList ++ opText 2 e
  | .retName k => "return ".toList ++ (Convert.localName k).toList
  | .tree e => opText 1 e

/-- The printed body of the non-empty statement list `s :: ss`. -/
def gBody (t : Silmaril.Wasm.IntType) (s : GStmt) (ss : List GStmt) : List Char :=
  s.text t ++ ss.flatMap (fun s => ";\n    ".toList ++ s.text t)

/-- The printed two-parameter module whose body is `s :: ss`. -/
def gModText (t : Silmaril.Wasm.IntType) (s : GStmt) (ss : List GStmt) : String :=
  String.ofList ((modPrefix t).toList ++ gBody t s ss ++ ";\n}\n".toList)

end Silmaril.Wasm.Wax.Full.Decompile.Param
