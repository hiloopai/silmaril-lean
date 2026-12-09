module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.ConstIntWat.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeWaxLex.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeSourceParse.Defs

@[expose] public section

/-! # The identifier-form tree of the integer-constant module's native text

`constWaxTree t b` is the S-expression the production reader returns for `constWatText t b`. It
is the zero-parameter type field `(type $t_0 (func (result T)))`, then the function field. The
function field is its head `func $f_0 (export "run") (type $t_0) (result T)`, followed by the
literal's body atoms `T.const <intSpelling b>`, the constant tree's `srcToks`.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Formats.SExpEncoding

/-- The type field's tree. -/
def constTypeTree (t : Silmaril.Wasm.IntType) : SExp :=
  listOf [.atom (.sym "type"), .atom (.id "t_0"),
    listOf [.atom (.sym "func"), listOf [.atom (.sym "result"), .atom (.sym (typeWord t))]]]

/-- The function field's items before its body. -/
def constFuncHead (t : Silmaril.Wasm.IntType) : List SExp :=
  [.atom (.sym "func"), .atom (.id "f_0"),
    listOf [.atom (.sym "export"), .atom (.str [114, 117, 110])],
    listOf [.atom (.sym "type"), .atom (.id "t_0")],
    listOf [.atom (.sym "result"), .atom (.sym (typeWord t))]]

/-- The identifier-form document of the module text. -/
def constWaxTree (t : Silmaril.Wasm.IntType) (b : BitVec t.width) : SExp :=
  doc [constTypeTree t, listOf (constFuncHead t ++ (CTree.lit b).srcToks)]

end Silmaril.Wasm.Wax.Full.Decompile.Param
