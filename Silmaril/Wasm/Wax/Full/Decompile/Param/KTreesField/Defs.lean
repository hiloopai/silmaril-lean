module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesSource.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesWatLex.Defs
public import Silmaril.Wasm.Binaryen.Toolkit.WatSource

/-! # The source header and declarations of one `KTree` function field

`kFuncHeader i f name body` is the `Source.Header` that production `header? "func"` splits
`kFnTree`'s field into:
* the name `f_i`;
* the export `(export "…")` with the name's exact UTF-8 bytes;
* the type use `(type $t_k)`;
* the two named parameters `$x_0`, `$x_1` and the result;
* no locals;
* the body.

`kFnDecls f name` is what `field?` declares for it: the function of type index
`tyIdx f.1` with no locals and code `f.2.code`, then its export.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Binaryen.Toolkit.Wat
open Silmaril.Formats.SExpEncoding

/-- The source header of function `i`'s field. -/
def kFuncHeader (i : Nat) (f : KFn) (name : String) (body : List SExp) : Source.Header :=
  ⟨some (Convert.funcName i),
    [listOf [.atom (.sym "export"), .atom (.str name.toUTF8.data.toList)]],
    some (listOf [.atom (.sym "type"), .atom (.id (Convert.typeName (tyNum f.1)))]),
    [listOf [.atom (.sym "param"), .atom (.id (Convert.localName 0)),
        .atom (.sym (typeWord f.1))],
      listOf [.atom (.sym "param"), .atom (.id (Convert.localName 1)),
        .atom (.sym (typeWord f.1))]],
    [listOf [.atom (.sym "result"), .atom (.sym (typeWord f.1))]], [], body⟩

/-- The declarations of function `i`'s field: the function, then its export. -/
def kFnDecls (f : KFn) (name : String) : List Text.Core.Decl :=
  .func ⟨tyIdx f.1, [], f.2.code⟩ :: Text.Core.selfExports [name]

end Silmaril.Wasm.Wax.Full.Decompile.Param
