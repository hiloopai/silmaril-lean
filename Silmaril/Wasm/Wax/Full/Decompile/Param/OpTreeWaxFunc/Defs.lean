module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeWaxLex.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeSourceParse.Defs

@[expose] public section

/-! # The header of the function field of Wax's rendering

`funcHeader t body` is what the production `Source.header? "func"` splits the function field
`(func $f_0 (export "run") (type $t_0) (param $x_0 T) (param $x_1 T) (result T) <body>)` into:
its name, export, type use, two named parameters, result, no locals, and the body tokens.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Formats.SExpEncoding Silmaril.Wasm.Binaryen.Toolkit.Wat

/-- The header of the function field, with the given body tokens. -/
def funcHeader (t : Silmaril.Wasm.IntType) (body : List SExp) : Source.Header :=
  ⟨some "f_0", [listOf [.atom (.sym "export"), .atom (.str [114, 117, 110])]],
    some (listOf [.atom (.sym "type"), .atom (.id "t_0")]),
    [listOf [.atom (.sym "param"), .atom (.id "x_0"), .atom (.sym (typeWord t))],
      listOf [.atom (.sym "param"), .atom (.id "x_1"), .atom (.sym (typeWord t))]],
    [listOf [.atom (.sym "result"), .atom (.sym (typeWord t))]], [], body⟩

end Silmaril.Wasm.Wax.Full.Decompile.Param
