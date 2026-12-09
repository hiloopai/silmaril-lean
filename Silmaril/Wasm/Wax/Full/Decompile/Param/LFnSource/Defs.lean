module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LFn.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LTreeParse.Defs
public import Silmaril.Wasm.Wax.Full.LexInt.LTree.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BoundBodyParse.Defs

@[expose] public section

/-! # The `LFn` body as text and tokens

* `LStmt.text t s` is the printed statement without its `;`: `let x_k: T`, `x_k = a`
  (the tree printed at precedence 2), or the value `e` (printed at precedence 1, the
  statement level).
* `LStmt.kinds t s` is its token kinds without the `;`. A tree's kinds are taken at level 0. A
  tree printed at precedence at most 2 has the same kinds (`LFnSource.Thms`). -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.LexInt

/-- A statement's printed text, without its `;`. -/
def LStmt.text {n : Nat} (t : Silmaril.Wasm.IntType) : LStmt n → List Char
  | .decl k => "let ".toList ++ (Convert.localName k).toList ++ ": ".toList ++ (tyName t).toList
  | .set k a => (Convert.localName k).toList ++ " = ".toList ++ ltext 2 a
  | .value e => ltext 1 e

/-- A statement's token kinds, without its `;`. -/
def LStmt.kinds {n : Nat} (t : Silmaril.Wasm.IntType) : LStmt n → List Token
  | .decl k => [.let_, .ident (Convert.localName k), .colon, .ident (tyName t)]
  | .set k a => [.ident (Convert.localName k), .equal] ++ a.kinds 0
  | .value e => e.kinds 0

end Silmaril.Wasm.Wax.Full.Decompile.Param
