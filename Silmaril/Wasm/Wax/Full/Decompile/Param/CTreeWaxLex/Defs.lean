module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeWaxLex.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeSourceParse.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeWaxText.Defs

@[expose] public section

/-! # The identifier-form tree of Wax's rendering of a lowered constant tree

`ctreeWaxTree t c` is the S-expression document that the production WAT lexer reads from
`ctreeWaxText t c`. It has the operator-tree header (`waxTypeTree t`, `waxFuncHead t`) and, as the
function field's body, exactly the expression cursor's tokens `c.srcToks`:
* `local.get` and `$x_k` for a parameter;
* `t.const` and the signed decimal spelling, as a plain `sym` atom, for a constant;
* the operator keyword for a node.

Identifier form, not canonical Core WAT.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Formats.SExpEncoding

/-- The identifier-form document of Wax's rendering of a lowered constant tree. -/
def ctreeWaxTree (t : Silmaril.Wasm.IntType) (c : CTree t) : SExp :=
  doc [waxTypeTree t, listOf (waxFuncHead t ++ c.srcToks)]

end Silmaril.Wasm.Wax.Full.Decompile.Param
