module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTree.Defs
public import Silmaril.Wasm.Binaryen.Toolkit.WatSource

@[expose] public section

/-! # Identifier-form body tokens of an operator tree

`OpTree.srcToks t e` is the flat token list of the body of `treeLowered t e` in identifier
form: `local.get $x_k` for a leaf, and the integer operator's keyword for a node, in post-order.
The keyword is the production name `Text.Core.nullaryName (.intBinOp t o)` (`opKeyword`).

These are the tokens `Source.WithUses.exprFuel?` reads inside a function whose locals are the
two named parameters `$x_0` and `$x_1`. They are stated here at the token level only. Relating
them to Wax's rendered text is a separate step.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

/-- The production keyword of an integer binary operator. -/
def opKeyword (t : Silmaril.Wasm.IntType) (o : Silmaril.Wasm.IntBinOp) : String :=
  (Silmaril.Wasm.Text.Core.nullaryName (.intBinOp t o)).getD ""

/-- The identifier-form body tokens of a tree, in post-order. -/
def OpTree.srcToks (t : Silmaril.Wasm.IntType) : OpTree → List Silmaril.Wasm.Text.SExp
  | .param k => [.atom (.sym "local.get"), .atom (.id (Decompile.Convert.localName k.val))]
  | .bin o a b => a.srcToks t ++ b.srcToks t ++ [.atom (.sym (opKeyword t o))]

end Silmaril.Wasm.Wax.Full.Decompile.Param
