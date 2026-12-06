module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.BStmtParse.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CallModuleParse.Defs
public import Silmaril.Wasm.Wax.Full.LexInt.GenStmt.Defs

@[expose] public section

/-! # Generated body statements as parser-lane statements

`GStmt.toB` maps a generated statement (`LexInt.GStmt`) to the parser lane's `BStmt`
(`BStmtParse`): each local `x_k` becomes the name `Convert.localName k`, and each call its
`genSpec`.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.LexInt

/-- The parser-lane statement of a generated statement. -/
def GStmt.toB : GStmt → BStmt
  | .call c => .call (genSpec c)
  | .letTree k e => .letTree (Convert.localName k) e
  | .setTree k e => .setTree (Convert.localName k) e
  | .retTree e => .retTree e
  | .retName k => .retName (Convert.localName k)
  | .tree e => .tree e

end Silmaril.Wasm.Wax.Full.Decompile.Param
