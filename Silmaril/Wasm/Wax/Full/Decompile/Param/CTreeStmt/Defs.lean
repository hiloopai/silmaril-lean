module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeExprParse.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeText.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.FnBodyRoundTrip.Defs
public import Silmaril.Wasm.Wax.Full.LexInt.CTree.Defs

/-! # Constant trees as function-body statements

A constant tree `c : CTree t` is built from the two parameters, integer literals of every
`t.width`-bit pattern and every integer binary operator, with rotations printed as
`a.rotl(b)` / `a.rotr(b)`. `ctStmt t c` is `c` as a `FnBodyRoundTrip.BodyStmt`:
* its text is `c.text 1` (`pStmt`), the existing `CTreeText` print;
* its kinds are `ctreeKinds 0 c`, the existing `LexInt.CTree` token kinds;
* its fuel is `16 * c.csize + 18`. This is the existing `CTreeExprParse` cursor fuel plus the two
  `statement` steps, and it is bounded by the token count (`CTree.csize ≤ #kinds`).
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeStmt

open Silmaril.Wasm.Wax.Full.Decompile.Param Silmaril.Wasm.Wax.Full.LexInt

/-- A constant tree as a function-body statement. -/
def ctStmt (t : Silmaril.Wasm.IntType) (c : CTree t) : FnBodyRoundTrip.BodyStmt :=
  ⟨c.wax, c.text 1, ctreeKinds 0 c, 16 * c.csize + 18⟩

end Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeStmt
