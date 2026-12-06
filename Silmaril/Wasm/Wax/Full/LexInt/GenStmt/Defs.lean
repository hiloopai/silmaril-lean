module

public import Silmaril.Wasm.Wax.Full.LexInt.StmtRun.Defs
public import Silmaril.Wasm.Wax.Full.LexInt.CallModule.Defs
public import Silmaril.Wasm.Wax.Full.LexInt.OpTree.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeModuleParse.Defs

@[expose] public section

/-! # Generated body statements for the lexer lane

`GStmt` mirrors the bound-body statements of the parser lane (`BStmtParse.BStmt`), with
generated names: locals `x_k` and callees `f_j`.

* `call c`: a flat generated call `f_j(x_k, …)`;
* `letTree k e`: `let x_k: T = e`;
* `setTree k e`: `x_k = e`;
* `retTree e`: `return e`;
* `retName k`: `return x_k`;
* `tree e`: the expression statement `e`.

`GStmt.lex T s` is the statement's printed text, without `;`, and its token kinds, as a
`LexStmt` at integer type `T`.
-/

namespace Silmaril.Wasm.Wax.Full.LexInt

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param

/-- A body statement with generated names. -/
inductive GStmt where
  | call (c : FlatCall)
  | letTree (k : Nat) (e : OpTree)
  | setTree (k : Nat) (e : OpTree)
  | retTree (e : OpTree)
  | retName (k : Nat)
  | tree (e : OpTree)

/-- The local name `x_k`, as characters. -/
abbrev lname (k : Nat) : List Char := (Decompile.Convert.localName k).toList

/-- A statement's text (without `;`) and token kinds at integer type `t`. -/
def GStmt.lex (t : Silmaril.Wasm.IntType) : GStmt → LexStmt
  | .call c => ⟨(flatCall c).text, (flatCall c).kinds⟩
  | .letTree k e => ⟨"let ".toList ++ lname k ++ ": ".toList ++ (tyName t).toList ++ " = ".toList ++
      opText 0 e, [.let_, .ident (Decompile.Convert.localName k), .colon, .ident (tyName t),
      .equal] ++ e.kinds 0⟩
  | .setTree k e => ⟨lname k ++ " = ".toList ++ opText 0 e,
      [.ident (Decompile.Convert.localName k), .equal] ++ e.kinds 0⟩
  | .retTree e => ⟨"return ".toList ++ opText 0 e, .return_ :: e.kinds 0⟩
  | .retName k => ⟨"return ".toList ++ lname k, [.return_, .ident (Decompile.Convert.localName k)]⟩
  | .tree e => ⟨opText 0 e, e.kinds 0⟩

end Silmaril.Wasm.Wax.Full.LexInt
