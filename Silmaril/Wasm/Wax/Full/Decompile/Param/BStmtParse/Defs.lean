module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.BoundBodyParse.Defs

@[expose] public section

/-! # Supported statements of a bound function body, indexed by syntax

`BStmt` lists the statement forms that the parser theorems cover inside the two-parameter `run`
module (`BoundBodyParse`). `e` ranges over operator trees on the parameters `x_0` and `x_1`, and
`T` is the module's integer type `t`.

| constructor     | text                    |
|-----------------|-------------------------|
| `call c`        | `f(x, …);` (`CallSpec`) |
| `letTree x e`   | `let x: T = e;`         |
| `setTree x e`   | `x = e;`                |
| `retTree e`     | `return e;`             |
| `retName x`     | `return x;`             |
| `tree e`        | `e;`                    |

For a statement `s`:
* `s.kinds t` is its token shape, including the final `;`. This is the shape for lexer
  composition.
* `s.wax t` is its expected statement.
* `s.fuel` is the minimum statement fuel its cursor needs.

For a body `ss`, `bodyKinds t ss` concatenates the shapes, and `bodyFuel ss` is the maximum of
the fuels.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- A supported statement of a bound `run` body. -/
inductive BStmt where
  | call (c : CallSpec)
  | letTree (x : String) (e : OpTree)
  | setTree (x : String) (e : OpTree)
  | retTree (e : OpTree)
  | retName (x : String)
  | tree (e : OpTree)

/-- The token shape of a statement at integer type `t`, including its `;`. -/
def BStmt.kinds (t : Silmaril.Wasm.IntType) : BStmt → List Token
  | .call c => callStmtKinds [c]
  | .letTree x e => [.let_, .ident x, .colon, .ident (tyName t), .equal] ++ e.kinds 0 ++ [.semi]
  | .setTree x e => [.ident x, .equal] ++ e.kinds 0 ++ [.semi]
  | .retTree e => .return_ :: (e.kinds 0 ++ [.semi])
  | .retName x => [.return_, .ident x, .semi]
  | .tree e => e.kinds 0 ++ [.semi]

/-- The expected statement at integer type `t`. -/
def BStmt.wax (t : Silmaril.Wasm.IntType) : BStmt → Instr Loc
  | .call c => callWax c
  | .letTree x e => Convert.mk (.let_ [(some (Convert.ident x), some (Convert.numType (.int t)))]
      (some e.wax))
  | .setTree x e => Convert.mk (.set (Convert.ident x) none e.wax)
  | .retTree e => Convert.mk (.return_ (some e.wax))
  | .retName x => Convert.mk (.return_ (some (Convert.mk (.get (Convert.ident x)))))
  | .tree e => e.wax

/-- The minimum statement fuel of a statement's cursor. -/
def BStmt.fuel : BStmt → Nat
  | .call _ => 7
  | .letTree _ e => 16 * e.size + 17
  | .setTree _ e => 16 * e.size + 17
  | .retTree e => 16 * e.size + 17
  | .retName _ => 3
  | .tree e => 16 * e.size + 18

/-- The token shape of a body. -/
def bodyKinds (t : Silmaril.Wasm.IntType) (ss : List BStmt) : List Token :=
  ss.flatMap (BStmt.kinds t)

/-- The minimum statement fuel of a body: the largest of its statements'. -/
def bodyFuel (ss : List BStmt) : Nat :=
  ss.foldr (fun s m => max s.fuel m) 0

end Silmaril.Wasm.Wax.Full.Decompile.Param
