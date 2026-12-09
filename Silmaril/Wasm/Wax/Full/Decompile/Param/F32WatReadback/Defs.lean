module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.F32Wat.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeWaxLex.Defs

@[expose] public section

/-! # The identifier-form tree of the `f32` constant module's native text

`constF32WaxTree b` is the S-expression the production reader returns for
`F32Wat.constF32WatText b`. It is the type field `(type $t_0 (func (result f32)))`, then the
function field. The function field is its head `func $f_0 (export "run") (type $t_0)
(result f32)`, followed by the body atoms `f32.const <f32Text b>`. This is the `f32` analogue
of `ConstIntReadback.constWaxTree`.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.F32WatReadback

open Silmaril.Wasm.Wax.Full Silmaril.Formats.SExpEncoding Silmaril.Wasm.Wax.Full.Decompile.Param

/-- The type field's tree. -/
def constF32TypeTree : SExp :=
  listOf [.atom (.sym "type"), .atom (.id "t_0"),
    listOf [.atom (.sym "func"), listOf [.atom (.sym "result"), .atom (.sym "f32")]]]

/-- The function field's items before its body. -/
def constF32FuncHead : List SExp :=
  [.atom (.sym "func"), .atom (.id "f_0"),
    listOf [.atom (.sym "export"), .atom (.str [114, 117, 110])],
    listOf [.atom (.sym "type"), .atom (.id "t_0")],
    listOf [.atom (.sym "result"), .atom (.sym "f32")]]

/-- The body atoms: `f32.const` and the decompiler's text. -/
def constF32BodyToks (b : BitVec 32) : List SExp :=
  [.atom (.sym "f32.const"), .atom (.sym (F32ModuleLower.f32Text b))]

/-- The identifier-form document of the module text. -/
def constF32WaxTree (b : BitVec 32) : SExp :=
  doc [constF32TypeTree, listOf (constF32FuncHead ++ constF32BodyToks b)]

end Silmaril.Wasm.Wax.Full.Decompile.Param.F32WatReadback
