module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeSourceParse.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTrees.Defs

/-! # The identifier-form body tokens of a `KTree`

`KTree.srcToks` is a tree's body in post-order, as the production reader's atoms:
* `local.get $x_k`;
* `t.const` with its decimal spelling;
* the operator mnemonic;
* `call $f_j` for a call.

Without calls these are exactly the constant-tree tokens `CTree.srcToks`.
`kFuncNames n` is the function-name context of `n` functions: `$f_0 … $f_(n-1)` in order. It is
the name list that resolves `call $f_j` to function index `j`.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- The body tokens of a tree, in post-order. -/
def KTree.srcToks {t : Silmaril.Wasm.IntType} : KTree t → List Silmaril.Wasm.Text.SExp
  | .param k => [.atom (.sym "local.get"), .atom (.id (Convert.localName k.val))]
  | .lit b => [.atom (.sym (constKw t)), .atom (.sym (Literal.intSpelling b))]
  | .bin o a b => a.srcToks ++ b.srcToks ++ [.atom (.sym (opKeyword t o))]
  | .call j a b =>
    a.srcToks ++ b.srcToks ++ [.atom (.sym "call"), .atom (.id (Convert.funcName j))]

/-- The function names of `n` functions, in index order. -/
def kFuncNames (n : Nat) : List (Option String) :=
  (List.range n).map fun k => some (Convert.funcName k)

end Silmaril.Wasm.Wax.Full.Decompile.Param
